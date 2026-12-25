import Lean
/-! `lean --run Driver.lean PROBE IMPORTS OPTIONS HEARTBEATS MILLIS`
Loads the imports once and elaborates the probe once. Then each line `CASES PATH` on standard input
names a file, which is taken on its own from that state, and gets one JSON line in reply.
With CASES = 0 the file is only compiled. -/
open Lean Elab

def runText (env : Environment) (text name : String) (opts : Options) :
    IO (Environment × Array Json) := do
  let ictx := Parser.mkInputContext text name
  let s ← IO.processCommands ictx {} (Command.mkState env {} opts)
  let msgs ← s.commandState.messages.toList.mapM fun m => do
    return Json.mkObj [("line", m.pos.line),
      ("severity", match m.severity with | .error => "error" | .warning => "warning" | _ => "info"),
      ("text", (← m.data.toString).trimAscii.toString)]
  return (s.commandState.env, msgs.toArray)

/-- Blank out the header, keeping the line numbers. -/
def body (src name : String) : IO String := do
  let (_, st, _) ← Parser.parseHeader (Parser.mkInputContext src name)
  let head := String.Pos.Raw.extract src 0 st.pos
  let rest := String.Pos.Raw.extract src st.pos src.rawEndPos
  return String.ofList (head.toList.map fun c => if c == '\n' then c else ' ') ++ rest

unsafe def main (args : List String) : IO UInt32 := do
  let [probe, imports, options, h, t] := args | return 2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let mods := (imports.splitOn ",").filter (· ≠ "")
  let env ← importModules ((`Lean :: mods.map String.toName).map ({ module := · })).toArray {}
    (trustLevel := 0) (loadExts := true)
  let mut opts : Options := {}
  for o in (options.splitOn ",").filter (· ≠ "") do
    let [k, v] := o.splitOn "=" | IO.eprintln s!"bad option {o}"; return 2
    opts := match v, v.toNat? with
      | "true", _ => opts.setBool k.toName true
      | "false", _ => opts.setBool k.toName false
      | _, some n => opts.set k.toName n
      | _, _ => opts.set k.toName v
  let (env, msgs) ← runText env (← IO.FS.readFile probe) "Probe" opts
  for m in msgs do
    if (m.getObjValAs? String "severity").toOption == some "error" then
      IO.eprintln s!"probe: {m.compress}"; return 3
  let out ← IO.getStdout
  let inp ← IO.getStdin
  out.putStrLn "{\"ready\": true}"; out.flush
  repeat
    let line := (← inp.getLine).trimAscii.toString
    let l :: rest := line.splitOn " " | break
    let f := " ".intercalate rest
    if f.isEmpty then break
    let t0 ← IO.monoMsNow
    let src ← body (← IO.FS.readFile f) f
    let lines := src.splitOn "\n" |>.length
    let (_, msgs) ← runText env (if l == "0" then src else src ++ s!"\n#lean_janitor {h} {l} {t}\n") f opts
    -- By default Lean turns an unknown one-letter name into a new variable. Compile again without that.
    let strict ← if l == "0" || autoImplicit.get opts == false then pure #[] else
      (·.2) <$> runText env src f (opts.set `autoImplicit false)
    out.putStrLn (Json.mkObj [("lines", lines), ("messages", Json.arr msgs),
      ("strict", Json.arr strict), ("millis", (← IO.monoMsNow) - t0)]).compress
    out.flush
  return 0
