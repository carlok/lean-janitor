"""Tests that need no Lean."""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from lean_janitor import cli  # noqa: E402


class Text(unittest.TestCase):
    def test_imports_ignore_comments(self):
        text = "/- import A /- import B -/ -/\nimport Mathlib\n-- import C\npublic import D.E\n"
        self.assertEqual(cli.imports_of(text), ("D.E", "Mathlib"))

    def test_axioms(self):
        def row(text):
            return {"messages": [{"text": text}]}
        self.assertTrue(cli.confirmed("a", row("'a' does not depend on any axioms")))
        self.assertTrue(cli.confirmed("a", row("'a' depends on axioms: [propext,\n Quot.sound]")))
        self.assertFalse(cli.confirmed("a", row("'a' depends on axioms: [propext, sorryAx]")))
        self.assertFalse(cli.confirmed("a", row("'b' does not depend on any axioms")))
        self.assertFalse(cli.confirmed("a", {"failed": "x"}))

    def test_start_error(self):
        paths = "\n".join(f"/a/{i}" for i in range(9))
        e = cli.start_error(f"uncaught exception: unknown module prefix 'Mathlib'\n\nNo directory\n{paths}")
        self.assertIsInstance(e, cli.SetupError)
        self.assertIn("`Mathlib` is not built", str(e))
        self.assertNotIn("/a/8", str(e))
        self.assertIsInstance(cli.start_error("object file 'x.olean' of module A.B does not exist"), ImportError)
        self.assertIsInstance(cli.start_error(""), cli.SetupError)

    def test_case_text(self):
        self.assertEqual(cli.case_text(["n", "i", "h"], ["(0)", "inferInstance", "(by simp)"]), "n = 0")

    def test_line_of(self):
        source = "-- theorem foo\n\ntheorem foo' : True\ntheorem A.foo : True\n"
        self.assertEqual(cli.line_of(source, "A.foo"), 4)


if __name__ == "__main__":
    unittest.main()
