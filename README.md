# lean-janitor

Checks Lean 4 **statements** before anybody works on them. A proof assistant checks proofs. It doesn't
say that the statement is the one you meant, and a false statement can sit on a list of open problems
for months.

Version 0.1 does two jobs.

**The door check**

- `broken`: the file doesn't compile, so no proof can ever be accepted.
- `autobound`: a name isn't defined and Lean silently made it a new variable. By default
  `theorem t : Real.sin π = 0` compiles without `open Real`, and then says that the sine of *every* number is 0.

**The troublemaker**

- `refuted`: the theorem is false in a small case, such as `n = 0` or the empty set.
- `vacuous`: the hypotheses contradict each other, so the theorem says nothing.
- `note`: in a small case that satisfies all the hypotheses, a subtraction in ℕ truncates to 0 or a
  division divides by zero. This is a hint, not an error.

Every `refuted` and `vacuous` is proved again as an ordinary Lean theorem, which may use only the standard
axioms, and the report prints that theorem. If this second check fails, the finding is reduced to an
"unconfirmed" note.

## Example

A paper has a hypothesis `m ≤ q ≤ 2m − 2`, which forces `m ≥ 2`. In Lean it became:

```lean
theorem truncated (n m q : ℕ) (hmn : m ≤ n) (hmq : m ≤ q) (hq : q ≤ 2 * m - 2) : 2 ≤ m := by sorry
```

```text
- refuted `truncated` Truncated.lean:3: false when n = 0, m = 0, q = 0
    theorem _root_.leanJanitorRefuted0 : ¬ (type_of% (@_root_.truncated)) := fun h =>
      absurd (@h (0) (0) (0) (by trivial) (by trivial) (by trivial)) (by norm_num)
- note `truncated` Truncated.lean:3: `(2 * m) - (2)` in the hypothesis truncates to 0 when n = 0, m = 0, q = 0
```

This is the shape of a [real case](https://prove2.me/theorems/4606d7a2-19ba-4a59-bc00-e915f4f80a8d) that had
passed review. Written as `q + 2 ≤ 2 * m`, the janitor finds nothing.

## Use

It needs Python 3.10 and a built Lake project whose Lean and Mathlib the files use. Nothing else is installed.

```bash
PYTHONPATH=src python3 -m lean_janitor.cli --project path/to/project Statement.lean
```

`--json` and `--markdown` write the report to files, `--option autoImplicit=false` passes an option that your
lakefile sets, and `--fail-on` chooses which findings give exit code 1. Exit code 2 means that Lean could not
start and nothing was examined.

As a GitHub workflow, from a repository with a Lake project:

```yaml
jobs:
  janitor:
    uses: carlok/lean-janitor/.github/workflows/janitor.yml@FULL_COMMIT
    with:
      janitor_ref: FULL_COMMIT
      files: "Statements/*.lean"
      directory: "."                # the folder of the Lake project
      options: autoImplicit=false   # as in the lakefile, if it sets any
```

On a pull request it looks only at the changed files. The report goes to the run's summary page. It never
comments, edits or pushes, and it asks only for permission to read.

**Compiling a Lean file runs code.** A Lean file can start programs while it is being checked. Run strangers'
files only in CI, without secrets, or in a sandbox. This tool has none of its own.

## What it catches

Measured on 25 December 2026, on statements from [Prove2Me](https://prove2.me) that import only Mathlib, with
Lean 4.33.1 and 12 seconds of search per theorem:

| Statements | Found false |
|---|---|
| 124 that are marked Disproved, not used while writing the search | 16 (13%) |
| The same 124, with Mathlib's `plausible` and its default settings | 9 (8 of them in common) |
| 45 that are proved | 0 |

Take the 13% as a rough figure:

- For 48 of the 124 no small case could be built at all, and the report says so for each one.
- Some of the 124 are close relatives of the 84 statements used for tuning, where it found 13.
- `plausible` could not set up a test for most of the 124.
- Many of these statements are false for a deep reason that no small case shows.

The search took about 8 seconds per statement, after about a minute to load Mathlib on a busy laptop.

## What it can't do

- Silence means only that the small cases found nothing. It doesn't mean that a statement is right.
- It tries a few fixed values (0, 1, 2, −1, the empty set and type, numbers that
  appear in the statement, a few types, constant functions) and simple tactics. A counterexample of any other kind is missed.
- It doesn't compare the statement with its source. `lean-proof-guard` checks that a statement hasn't changed since a
  person approved it, but the person still has to read it.
- Lean's own linters are a different thing. They look for style and unused variables.

## Related work

[Plausible](https://github.com/leanprover-community/plausible) looks for counterexamples by random testing and is
part of Mathlib's toolkit. The janitor is cruder about values, but it takes a whole file, handles hypotheses by proving
them, and gives a proof for each finding. [LeanFrontier](https://github.com/carlok/LeanFrontier) tries simple
tactics on a conjecture and its negation, and [lean-proof-guard](https://github.com/carlok/lean-proof-guard) checks the proofs.

Prove2Me's [guide for mission captains](https://github.com/prove2me/prove2me_workspace/blob/main/references/mission_captain.md)
asks people to evaluate each statement at the edge inputs. Two open pull requests there go further: a
[catalogue of 31 faithfulness traps](https://github.com/prove2me/prove2me_workspace/pull/9) and an
[integrity gate](https://github.com/prove2me/prove2me_workspace/pull/13) before each upload. Those are instructions for a
reader. The janitor runs a few of the same checks by machine.

## Next

- More notes from that catalogue: integrals of non-integrable functions, suprema of empty or unbounded sets,
  `Real.log` and `Real.sqrt` of negative numbers. All of them return 0 or another default without complaint.
- Run `plausible` as a third search. It found one statement that the janitor missed.
- Files that define their own objects: small cases for structures.

## Tests

```bash
python3 tests/test_text.py
JANITOR_PROJECT=path/to/project python3 tests/test_cases.py
```

Written by Claude agents under Carlo Perassi's direction. Apache 2.0.
