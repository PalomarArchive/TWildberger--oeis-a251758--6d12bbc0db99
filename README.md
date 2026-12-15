# Formal Resolution of OEIS A251758 (`p#12 / p#4 = 35,336,848,261`)

An unconditional, `sorry`-free, custom-axiom-free, and `native_decide`-free **Lean 4** proof resolving Robert G. Wilson v's December 18, 2014 open problem on [OEIS A251758](https://oeis.org/A251758) (tracked as `@[category research open, question, AMS 11] theorem OeisA251758.conjecture` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/251758.lean)).

## Main Theorem

For $n \ge 2$ with sorted positive divisors $1 = d_1 < d_2 < \dots < d_k = n$, let
$$s(n) = \sum_{i=1}^{k-1} d_i d_{i+1}, \qquad a(n) = \left\lfloor \frac{n^2}{s(n)} \right\rfloor.$$
Let $p\#_k = \prod_{i=0}^{k-1} p_{i+1}$ denote the $k$-th primorial (`Nat.kthPrimorial k`). We prove:

```lean
theorem OeisA251758.conjecture :
    IsLeast {x : ℕ | 2 ≤ x ∧ a x = 8}
      (Nat.kthPrimorial 12 / Nat.kthPrimorial (Nat.primeCounting' 8))
```

establishing that
$$\frac{p\#_{12}}{p\#_4} = 11 \cdot 13 \cdot 17 \cdot 19 \cdot 23 \cdot 29 \cdot 31 \cdot 37 = 35{,}336{,}848{,}261$$
is the least integer $x \ge 2$ satisfying $a(x) = 8$.

## Proof Architecture

1. **Exact Primorial Evaluation & Sorted Divisor Witness (`a(35,336,848,261) = 8`):**
   Evaluating `List.range (B + 1)` directly over $3.53 \times 10^{10}$ integers is infeasible. Instead, we prove a general characterization of `(List.range (n + 1)).filter (· ∣ n)` as the unique strictly sorted list whose membership predicate coincides with `(· ∣ n)`, construct the $2^8 = 256$ divisors of $35{,}336{,}848{,}261$ iteratively over its eight prime factors, and verify $a(B) = 8$ in the Lean kernel (`decide +kernel`).
2. **Divisor-Reversal Identity & Sublist Monotonicity (`11`-Roughness Reduction):**
   Under the order-reversing bijection $d \mapsto n/d$, $s(n)/n^2 = \Phi(D(n))$ where $\Phi(u_1, \dots, u_k) = \sum_{i=1}^{k-1} \frac{1}{u_i u_{i+1}}$. We prove that $\Phi$ is monotone over strictly sorted lists sharing head $1$. Consequently, if a prime $p \in \{2, 3, 5, 7\}$ divides $x \ge 2$, then either $x = p$ (giving $a(p) = p < 8$) or $[1, p, x]$ is a divisor sublist of $D(x)$, giving
   $$\frac{s(x)}{x^2} = \Phi(D(x)) \ge \frac{1}{p} + \frac{1}{p x} > \frac{1}{7} > \frac{1}{8} \implies a(x) \le 7.$$
   Hence every solution $x \ge 2$ with $a(x) = 8$ is $11$-rough.
3. **Three-Bound Pure-Integer Branch-and-Bound Certificate (`3,256` Nodes over `21` Primes):**
   For $11$-rough $2 \le x = \mathrm{cur} \cdot m < B$ where every prime factor of $m > 1$ is $\ge p \ge 11$, we formalize three cross-multiplied $\mathbb{N}$-inequality pruning rules (odd-tail telescoping sublist bound, single-prime coprime insertion bound when $\mathrm{cur} \cdot p^2 \ge B$, and two-prime/square coprime insertion bound when $\mathrm{cur} \cdot p^3 \ge B$). Kernel reduction (`decide +kernel`, zero `native_decide`) certifies all $3{,}256$ tree nodes across the $21$ primes $11, 13, \dots, 97$, ruling out every $2 \le x < 35{,}336{,}848{,}261$.

## Specification Boundary & Six-Kernel Verification (`lake comparator --paranoid`)

- `Challenge.lean` imports stock `Mathlib` exclusively (`Mathlib.Algebra.BigOperators.Group.Finset.Basic`, `Mathlib.Data.Nat.Prime.Nth`, `Mathlib.NumberTheory.PrimeCounting`, `Mathlib.Order.Bounds.Basic`).
- `comparator.json` omits `definition_names` (so zero definition holes are permitted and `lake comparator` enforces full definitional equality across `Nat.kthPrimorial`, `OeisA251758.a`, and `OeisA251758.conjecture`) and restricts `permitted_axioms` to `["propext", "Quot.sound", "Classical.choice"]`.
- `Audit.lean` enforces a compile-time `collectAxioms` check and a compile-time byte-prefix template guard confirming `Solution.lean` matches `Challenge.lean` verbatim up to `:= by`.
- Verified across all six proof checkers bundled with `leanprover/lean4:v4.36.0` (`8,067` exported declarations, `0` `sorry`, `0` `Lean.ofReduceBool` / `native_decide`):
  1. `leanchecker --fresh Solution` (fresh C++ reference kernel replay)
  2. `leanchecker-paranoid` (`lake comparator --paranoid`)
  3. `lean4lean` (self-hosted Lean-in-Lean typechecker via `lake comparator --paranoid`)
  4. `nanoda_bin` (independent Rust kernel via `lake comparator --paranoid`)
  5. `con-leche` (independent verified fold checker via `lake comparator --paranoid`)
  6. `con-ron` (independent verified external kernel via `lake comparator --paranoid`)
- Additionally verified by drop-in compilation directly inside upstream `google-deepmind/formal-conjectures` (`FormalConjectures/OEIS/251758.lean`, `leanprover/lean4:v4.34.1`, `9,211` jobs, `0` warnings across all 11 upstream style/category linters).

## Reproducing the Build & Six-Kernel Audit

```bash
lake exe cache get
lake build
lake env leanchecker --fresh Solution
# Linux (with bubblewrap sandbox):
./scripts/verify-comparator.sh
lake comparator --paranoid
# macOS (local author audit without Linux bubblewrap):
lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox
```
