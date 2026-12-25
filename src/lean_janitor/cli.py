"""lean-janitor: the door check and the troublemaker for Lean statements.

Door check: does the file compile?
Troublemaker: is a theorem false in a small case, or are its hypotheses contradictory?
Auto-bound names: did Lean turn an undefined name into a new variable?
It also notes subtractions in the naturals that truncate, and divisions by zero, in a small case
that satisfies every hypothesis.

Python standard library only. Nothing is edited and nothing is sent anywhere.
"""
from __future__ import annotations

import argparse
import json
import os
import queue
import re
import signal
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
MARK = "LEAN_JANITOR "
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SERIOUS = ("broken", "refuted", "vacuous")


class SetupError(Exception):
    """Lean could not start: nothing was examined."""


def imports_of(text: str) -> tuple[str, ...]:
    """The modules a file imports. Comments are removed first, nested ones included."""
    out, depth, i = [], 0, 0
    while i < len(text):
        two = text[i:i + 2]
        if two == "/-":
            depth, i = depth + 1, i + 2
        elif two == "-/" and depth:
            depth, i = depth - 1, i + 2
        elif depth:
            i += 1
        elif two == "--":
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    mods = re.findall(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)", "".join(out), re.M)
    return tuple(sorted(set(mods)))


def start_error(text: str) -> Exception:
    """Whose fault it is that Lean did not start. A missing file of a library that is there is
    the statement's fault. Anything else is ours or the project's, and must not be blamed on it."""
    text = text.strip() or "no message"
    # The reason comes first. After it Lean lists the whole search path.
    short = "\n".join([line for line in text.splitlines() if line.strip()][:4])
    prefix = re.search(r"unknown module prefix '(.+?)'", text)
    if prefix:
        return SetupError(f"The library `{prefix.group(1)}` is not built in this project, or does not "
                          f"exist. Try `lake exe cache get` and `lake build` there.\n{short}")
    if re.search(r"object file .* does not exist", text):
        return ImportError(short)
    return SetupError(short)


class Session:
    """One Lean process with the imports loaded. It is started again if a file kills it."""

    def __init__(self, imports: tuple[str, ...], args):
        self.args, self.proc = args, None
        self.cmd = ["lake", "env", "lean", "--run", str(HERE / "Driver.lean"),
                    str(HERE / "Probe.lean"), ",".join(imports), ",".join(args.option),
                    str(args.heartbeats), str(args.millis)]
        self.log = tempfile.TemporaryFile(mode="w+")

    def start(self) -> None:
        self.proc = subprocess.Popen(self.cmd, cwd=self.args.project, stdin=subprocess.PIPE,
                                     stdout=subprocess.PIPE, stderr=self.log, text=True,
                                     start_new_session=True)
        self.lines = queue.Queue()
        threading.Thread(target=self.read, args=(self.proc, self.lines), daemon=True).start()
        if self.reply(self.args.startup) is None:
            self.log.seek(0)
            raise start_error("\n".join(self.noise + self.log.read().splitlines()))

    @staticmethod
    def read(proc, lines) -> None:
        for line in proc.stdout:
            lines.put(line)
        lines.put(None)

    def reply(self, seconds: float) -> dict | None:
        end, self.noise = time.time() + seconds, []
        while True:
            try:
                line = self.lines.get(timeout=max(0.0, end - time.time()))
            except queue.Empty:
                self.stop()
                self.why = f"no answer from Lean in {seconds:.0f} s"
                return None
            if line is None:
                self.stop()
                self.why = f"Lean stopped with code {self.proc_code}"
                return None
            if line.startswith("{"):
                try:
                    return json.loads(line)
                except ValueError:
                    pass
            self.noise.append(line.rstrip())

    def ask(self, f: Path, cases: int) -> dict:
        try:
            if self.proc is None:
                self.start()
        except ImportError as e:
            return {"failed": str(e)}
        self.proc.stdin.write(f"{cases} {f}\n")
        self.proc.stdin.flush()
        return self.reply(self.args.per_file) or {"failed": self.why}

    def stop(self) -> None:
        if self.proc is not None:
            try:
                os.killpg(self.proc.pid, signal.SIGKILL)
            except (ProcessLookupError, PermissionError):
                pass
            self.proc_code = self.proc.wait()
            self.proc = None


def check_text(source: str, row: dict) -> tuple[str, list[tuple[str, dict]]]:
    """Plain Lean that proves what the search found, one theorem per finding."""
    parts, names = [source], []
    for i, t in enumerate(row["theorems"]):
        levels = ".{" + ", ".join("0" * t["levels"]) + "}" if t["levels"] else ""
        ref = f"@_root_.{t['theorem']}{levels}"
        if t["vacuous"]:
            name = f"leanJanitorVacuous{i}"
            parts.append(f"theorem _root_.{name} : type_of% ({ref}) := by\n"
                         f"  intros; exfalso; {t['vacuous']}\n#print axioms _root_.{name}")
            names.append((name, t))
        elif t["refuted"]:
            name = f"leanJanitorRefuted{i}"
            args = " ".join(t["refuted"]["args"])
            parts.append(f"theorem _root_.{name} : ¬ (type_of% ({ref})) := fun h =>\n"
                         f"  absurd (@h {args}) (by {t['refuted']['tactic']})\n"
                         f"#print axioms _root_.{name}")
            names.append((name, t))
    return "\n\n".join(parts) + "\n", names


def confirmed(name: str, row: dict) -> bool:
    for m in row.get("messages", []):
        found = re.match(rf"'{name}' (does not depend on any axioms|depends on axioms: \[(.*)\])",
                         m["text"], re.S)
        if found:
            used = set(re.split(r"[,\s]+", found.group(2))) - {""} if found.group(2) else set()
            return used <= STANDARD_AXIOMS
    return False


def case_text(binders: list[str], values: list[str]) -> str:
    shown = [f"{b} = {v[1:-1]}" for b, v in zip(binders, values)
             if v != "inferInstance" and not v.startswith("(by ")]
    return ", ".join(shown) or "no variables to choose"


def examine(files: list[Path], args) -> list[dict]:
    groups: dict[tuple[str, ...], list[Path]] = {}
    for f in files:
        groups.setdefault(imports_of(f.read_text(encoding="utf-8")), []).append(f)
    findings, args.summary = [], []
    for imports, members in groups.items():
        session = Session(imports, args)
        try:
            for f in members:
                findings += examine_file(session, f, args)
        finally:
            session.stop()
    order = {k: i for i, k in enumerate((*SERIOUS, "autobound", "not-examined", "note"))}
    return sorted(findings, key=lambda x: (order[x["kind"]], x["file"], x["line"]))


def examine_file(session: Session, f: Path, args) -> list[dict]:
    found = []

    def add(kind, line, detail, **more):
        found.append({"file": str(f), "kind": kind, "line": line, "detail": detail, **more})

    row = session.ask(f, args.cases)
    if "failed" in row:
        add("broken", 1, row["failed"])
        return found
    errors = [m for m in row["messages"] if m["severity"] == "error"]
    # Lines after the file's own come from the search, not from the file.
    own = [m for m in errors if m["line"] <= row["lines"]]
    if own:
        add("broken", own[0]["line"], own[0]["text"])
        return found
    if errors:
        add("not-examined", 1, errors[0]["text"])
    for m in row["strict"]:
        if m["severity"] == "error":
            name = re.search(r"Unknown identifier `(.+?)`", m["text"])
            add("autobound", m["line"], f"`{name.group(1)}` is not defined, so Lean made it a new "
                "variable" if name else "compiles only with autoImplicit: " + m["text"])
            break
    row["theorems"] = theorems = [json.loads(m["text"][len(MARK):]) for m in row["messages"]
                                  if m["text"].startswith(MARK)]
    source = f.read_text(encoding="utf-8")
    for t in theorems:
        for h in t["hits"]:
            what = "truncates to 0" if h["kind"] == "subtraction" else "divides by zero"
            add("note", line_of(source, t["theorem"]), f"`{h['term']}` in the {h['place']} {what} "
                f"when {case_text(t['binders'], h['args'])}", theorem=t["theorem"])
    text, names = check_text(source, row)
    if names:
        with tempfile.TemporaryDirectory(prefix="lean-janitor-") as tmp:
            path = Path(tmp) / "Check.lean"
            path.write_text(text, encoding="utf-8")
            again = session.ask(path, 0)
        for name, t in names:
            if t["vacuous"]:
                kind, detail = "vacuous", f"the hypotheses contradict each other (`{t['vacuous']}`)"
            else:
                kind = "refuted"
                detail = f"false when {case_text(t['binders'], t['refuted']['args'])}"
            if not confirmed(name, again):
                kind, detail = "note", f"unconfirmed: {detail}"
            proof = re.search(rf"theorem _root_\.{name} .*?(?=\n#print)", text, re.S)
            add(kind, line_of(source, t["theorem"]), detail, theorem=t["theorem"],
                lean=proof.group(0))
    args.summary.append({"stuck": [t["stuck"] for t in theorems if t["stuck"]], "file": str(f), "millis": row["millis"], "theorems": len(theorems),
                         "cases": sum(t["cases"] for t in theorems)})
    return found


def line_of(source: str, theorem: str) -> int:
    last = re.escape(theorem.split(".")[-1])
    for i, line in enumerate(source.splitlines(), 1):
        if re.search(rf"^\s*(@\[.*?\]\s*)?([a-z]+\s+)*(theorem|lemma)\s+(\S*\.)?{last}(?![\w'.])", line):
            return i
    return 1


def markdown(findings: list[dict], files: list[dict], n: int, seconds: float) -> str:
    serious = [f for f in findings if f["kind"] in SERIOUS]
    out = ["# lean-janitor", "", f"{n} file(s), {len(serious)} problem(s), "
           f"{len(findings) - len(serious)} note(s), {seconds:.0f} s.", ""]
    unreached = [(x["file"], s) for x in files for s in x["stuck"]]
    if unreached:
        out += [f"No small case could be built for {len(unreached)} of "
                f"{sum(x['theorems'] for x in files)} theorem(s), so silence says nothing about them:", ""]
        out += [f"- {f}: {' '.join(s.split())[:160]}" for f, s in unreached[:20]] + [""]
    for f in findings:
        where = f"{f['file']}:{f['line']}"
        out.append(f"- **{f['kind']}** `{f.get('theorem', '')}` {where}: ".replace("`` ", "")
                   + f["detail"].replace("\n", " "))
        if f.get("lean"):
            out += ["", "  ```lean", *("  " + x for x in f["lean"].splitlines()), "  ```", ""]
    out += ["", "Notes are hints for a person, not errors. No finding means only that the small cases "
            "found nothing: it does not mean that a statement is right."]
    return "\n".join(out) + "\n"


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(prog="lean-janitor", description=__doc__,
                                formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("files", nargs="+", type=Path, help="Lean files; `sorry` proofs are fine")
    p.add_argument("--project", type=Path, default=Path("."), help="a built Lake project (default: .)")
    p.add_argument("--fail-on", default=",".join(SERIOUS), help="kinds that give exit code 1")
    p.add_argument("--json", type=Path, help="write the findings here")
    p.add_argument("--markdown", type=Path, help="write the report here as well as to the screen")
    p.add_argument("--option", action="append", default=[], metavar="NAME=VALUE",
                   help="a Lean option, as in the project's lakefile; repeatable")
    p.add_argument("--cases", type=int, default=150, help="small cases per theorem (default 150)")
    p.add_argument("--millis", type=int, default=20000, help="search time per theorem (default 20000)")
    p.add_argument("--heartbeats", type=int, default=20000, help="limit for one tactic call")
    p.add_argument("--per-file", type=int, default=120, help="seconds allowed per file")
    p.add_argument("--startup", type=int, default=600, help="seconds allowed for loading the imports")
    args = p.parse_args(argv)
    args.project = args.project.resolve()
    files = [f.resolve() for f in args.files]
    missing = [str(f) for f in files if not f.is_file()]
    if missing:
        p.error("no such file: " + ", ".join(missing))
    t0 = time.time()
    try:
        findings = examine(files, args)
    except SetupError as e:
        print(f"lean-janitor: Lean could not start, nothing was examined.\n{e}", file=sys.stderr)
        return 2
    base = Path.cwd()
    for f in findings:
        path = Path(f["file"])
        f["file"] = str(path.relative_to(base)) if path.is_relative_to(base) else str(path)
    for x in args.summary:
        path = Path(x["file"])
        x["file"] = str(path.relative_to(base)) if path.is_relative_to(base) else str(path)
    text = markdown(findings, args.summary, len(files), time.time() - t0)
    print(text)
    if args.markdown:
        args.markdown.write_text(text, encoding="utf-8")
    if args.json:
        args.json.write_text(json.dumps({"findings": findings, "files": args.summary}, indent=1,
                                        ensure_ascii=False) + "\n", encoding="utf-8")
    fail = set(args.fail_on.split(",")) - {""}
    return 1 if any(f["kind"] in fail for f in findings) else 0


if __name__ == "__main__":
    sys.exit(main())
