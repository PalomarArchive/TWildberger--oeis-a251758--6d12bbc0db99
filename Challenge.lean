module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Bounds.Basic

/-!
# OEIS A251758 Challenge Statement

Unconditional statement of Robert G. Wilson v's December 18, 2014 open problem on
[OEIS A251758](https://oeis.org/A251758), matching `FormalConjectures/OEIS/251758.lean`
in `google-deepmind/formal-conjectures` verbatim.

This challenge specification imports stock Mathlib exclusively. `Nat.kthPrimorial` is
copied verbatim from `FormalConjecturesForMathlib/Data/Nat/Prime/Nth.lean`, and both
`Nat.kthPrimorial` and `OeisA251758.a` are pinned in `comparator.json` under
`definition_names`.
-/

@[expose] public section

namespace Nat

/-- The $k$-th primorial $p_k\# = \prod_{i < k} p_{i+1}$, defined as the product of the first $k$
prime numbers (`FormalConjecturesForMathlib.Data.Nat.Prime.Nth`). -/
noncomputable def kthPrimorial (k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

end Nat

namespace OeisA251758

open Nat List

/-- $\lfloor n^2 / s \rfloor$, where $s$ is the sum of products of consecutive divisors of $n$ in
increasing order. -/
def a (n : ℕ) : ℕ :=
  let divisorsList : List ℕ := (List.range (n + 1)).filter (· ∣ n)
  let sList : List ℕ :=
    (divisorsList.zip divisorsList.tail).map (fun p : ℕ × ℕ => p.fst * p.snd)
  let s : ℕ := sList.sum
  if s = 0 then 0 else n ^ 2 / s

/-- Is $p\#_{12}/p\#_4 = 35336848261$ the least $x \ge 2$ such that $a(x) = 8$?
(_Robert G. Wilson v_, Dec 18 2014, OEIS A251758.) -/
theorem conjecture :
    IsLeast {x : ℕ | 2 ≤ x ∧ a x = 8}
      (Nat.kthPrimorial 12 / Nat.kthPrimorial (Nat.primeCounting' 8)) := by
  sorry

end OeisA251758
