"""Runs the janitor on tests/cases. Needs a built project with Mathlib: JANITOR_PROJECT."""
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EXPECTED = {
    "Broken.lean": {"broken"},
    "Undefined.lean": {"autobound"},
    "Truncated.lean": {"refuted", "note"},
    "Repaired.lean": set(),
    "Vacuous.lean": {"vacuous"},
    "Division.lean": {"note"},
    "Quiet.lean": set(),
}


@unittest.skipUnless("JANITOR_PROJECT" in os.environ, "set JANITOR_PROJECT")
class Cases(unittest.TestCase):
    def test_cases(self):
        cases = sorted((ROOT / "tests/cases").glob("*.lean"))
        self.assertEqual({c.name for c in cases}, set(EXPECTED))
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "out.json"
            r = subprocess.run([sys.executable, "-m", "lean_janitor.cli", "--project",
                                os.environ["JANITOR_PROJECT"], "--json", str(out), *map(str, cases)],
                               env={**os.environ, "PYTHONPATH": str(ROOT / "src")})
            self.assertEqual(r.returncode, 1)
            got = {name: set() for name in EXPECTED}
            for f in json.loads(out.read_text())["findings"]:
                got[Path(f["file"]).name].add(f["kind"])
        self.assertEqual(got, EXPECTED)

    def test_setup_error_blames_nobody(self):
        r = subprocess.run([sys.executable, "-m", "lean_janitor.cli", "--project",
                            os.environ["JANITOR_PROJECT"], "--option", "nonsense",
                            str(ROOT / "tests/cases/Quiet.lean")],
                           env={**os.environ, "PYTHONPATH": str(ROOT / "src")}, capture_output=True, text=True)
        self.assertEqual(r.returncode, 2)
        self.assertNotIn("broken", r.stdout)


if __name__ == "__main__":
    unittest.main()
