module

public import Solution
public meta import Lean.Util.CollectAxioms

/-!
# Compile-Time Specification, Axiom, and Byte-Prefix Audit (`Audit.lean`)

Verifies at elaboration time that:
1. `OeisA251758.conjecture` depends solely on standard Lean axioms inside
   `{propext, Classical.choice, Quot.sound}` (with zero `sorryAx` and zero `Lean.ofReduceBool` /
   `native_decide` compiler-trust axioms).
2. `Challenge.lean` and `Solution.lean` share identical declaration signatures for
   `Nat.kthPrimorial`, `OeisA251758.a`, and `OeisA251758.conjecture` via a compile-time
   `startsWith` template prefix check.
-/

@[expose] public section

open Lean Elab Command

run_cmd do
  let axioms ← collectAxioms ``OeisA251758.conjecture
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for ax in axioms do
    if ax ∉ allowed then
      throwError m!"Disallowed axiom in OeisA251758.conjecture: {ax}"
  let thisFile : System.FilePath := ⟨← getFileName⟩
  let baseDir : System.FilePath := thisFile.parent.getD ⟨"."⟩
  let chalSrc ← IO.FS.readFile (baseDir / "Challenge.lean")
  let solSrc ← IO.FS.readFile (baseDir / "Solution.lean")
  let marker := "theorem conjecture :\n    IsLeast {x : ℕ | 2 ≤ x ∧ a x = 8}\n      (Nat.kthPrimorial 12 / Nat.kthPrimorial (Nat.primeCounting' 8)) := by"
  let chalTail := (chalSrc.splitOn "namespace Nat").drop 1
  let solTail := (solSrc.splitOn "namespace Nat").drop 1
  match chalTail, solTail with
  | [cBody], [sBody] =>
    match cBody.splitOn marker with
    | prefixPart :: _ =>
      if !(sBody.startsWith (prefixPart ++ marker)) then
        throwError "Solution.lean declaration block diverges from frozen Challenge.lean prefix!"
    | [] => throwError "Marker missing in Challenge.lean"
  | _, _ => throwError "Expected single `namespace Nat` block in Challenge.lean and Solution.lean"

#print Nat.kthPrimorial
#print OeisA251758.a
#check OeisA251758.conjecture
#print axioms OeisA251758.conjecture
