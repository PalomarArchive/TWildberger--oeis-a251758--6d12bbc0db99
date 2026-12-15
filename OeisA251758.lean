/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Bounds.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Floor of $n^2$ divided by the sum of products of consecutive divisors of $n$

Let $n \ge 2$ be a positive integer with divisors $1 = d_1 < d_2 < \dots < d_k = n$, and let
$s = d_1 d_2 + d_2 d_3 + \dots + d_{k-1} d_k$. The sequence $a(n)$ lists the values
$\lfloor n^2 / s \rfloor$.

*References:*
- [A251758](https://oeis.org/A251758)
-/

@[expose] public section

namespace OeisA251758Proof

open Nat List

noncomputable def kthPrimorial (k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

private lemma kthPrimorial_zero : kthPrimorial 0 = 1 := rfl

private lemma kthPrimorial_succ (k : ℕ) :
    kthPrimorial (k + 1) = kthPrimorial k * Nat.nth Nat.Prime k :=
  Finset.prod_range_succ _ k

/-- $\lfloor n^2 / s \rfloor$, where $s$ is the sum of products of consecutive divisors of $n$ in
increasing order. -/
def a (n : ℕ) : ℕ :=
  let divisorsList : List ℕ := (List.range (n + 1)).filter (· ∣ n)
  let sList : List ℕ :=
    (divisorsList.zip divisorsList.tail).map (fun p : ℕ × ℕ => p.fst * p.snd)
  let s : ℕ := sList.sum
  if s = 0 then 0 else n ^ 2 / s

theorem a_2 : a 2 = 2 := by decide

theorem a_3 : a 3 = 3 := by decide

theorem a_4 : a 4 = 1 := by decide

theorem a_5 : a 5 = 5 := by decide

theorem a_6 : a 6 = 1 := by decide

/-! ### Auxiliary sorted-divisor, reversal, and reciprocal-chain lemmas -/

private def B_val : ℕ := 35336848261

private def divsOf (n : ℕ) : List ℕ :=
  (List.range (n + 1)).filter (· ∣ n)

private def consecProdSum : List ℕ → ℕ
  | x :: y :: rest => x * y + consecProdSum (y :: rest)
  | _ => 0

private lemma consecProdSum_eq_zip_sum :
    ∀ L : List ℕ, ((L.zip L.tail).map (fun p : ℕ × ℕ => p.fst * p.snd)).sum = consecProdSum L
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
    have ih := consecProdSum_eq_zip_sum (y :: rest)
    simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons, consecProdSum]
    rw [← ih]
    rfl

private lemma a_eq (n : ℕ) :
    a n = if consecProdSum (divsOf n) = 0 then 0 else n ^ 2 / consecProdSum (divsOf n) := by
  unfold a divsOf
  dsimp only
  rw [consecProdSum_eq_zip_sum]

private lemma eq_of_pairwise_lt :
    ∀ {L₁ L₂ : List ℕ},
      L₁.Pairwise (· < ·) →
      L₂.Pairwise (· < ·) →
      (∀ x, x ∈ L₁ ↔ x ∈ L₂) →
      L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], b :: bs, _, _, hm => absurd ((hm b).mpr (.head bs)) not_mem_nil
  | c :: cs, [], _, _, hm => absurd ((hm c).mp (.head cs)) not_mem_nil
  | c :: cs, b :: bs, h₁, h₂, hm => by
    have hc_in : c ∈ b :: bs := (hm c).mp (.head cs)
    have hb_in : b ∈ c :: cs := (hm b).mpr (.head bs)
    have hcb : c = b := by
      rcases List.mem_cons.mp hc_in with rfl | hcs
      · rfl
      · have hbc : b < c := List.rel_of_pairwise_cons h₂ hcs
        rcases List.mem_cons.mp hb_in with hEq | hbs
        · exact hEq.symm
        · exact absurd (List.rel_of_pairwise_cons h₁ hbs) (by omega)
    subst hcb
    congr 1
    refine eq_of_pairwise_lt (List.Pairwise.of_cons h₁) (List.Pairwise.of_cons h₂) (fun x => ?_)
    constructor
    · intro hx
      have hne : x ≠ c := Nat.ne_of_gt (List.rel_of_pairwise_cons h₁ hx)
      exact (List.mem_cons.mp ((hm x).mp (List.mem_cons_of_mem c hx))).resolve_left hne
    · intro hx
      have hne : x ≠ c := Nat.ne_of_gt (List.rel_of_pairwise_cons h₂ hx)
      exact (List.mem_cons.mp ((hm x).mpr (List.mem_cons_of_mem c hx))).resolve_left hne

private lemma sublist_of_pairwise_lt_subset :
    ∀ {L₁ L₂ : List ℕ},
      L₁.Pairwise (· < ·) →
      L₂.Pairwise (· < ·) →
      (∀ x ∈ L₁, x ∈ L₂) →
      L₁.Sublist L₂
  | [], L₂, _, _, _ => List.nil_sublist L₂
  | c :: cs, [], _, _, hm => absurd (hm c (.head cs)) not_mem_nil
  | c :: cs, b :: bs, h₁, h₂, hm => by
    rcases List.mem_cons.mp (hm c (.head cs)) with rfl | hc_bs
    · refine List.Sublist.cons_cons c (sublist_of_pairwise_lt_subset
        (List.Pairwise.of_cons h₁) (List.Pairwise.of_cons h₂) ?_)
      intro x hx
      have hne : x ≠ c := Nat.ne_of_gt (List.rel_of_pairwise_cons h₁ hx)
      exact (List.mem_cons.mp (hm x (List.mem_cons_of_mem c hx))).resolve_left hne
    · refine List.Sublist.cons b (sublist_of_pairwise_lt_subset h₁ (List.Pairwise.of_cons h₂) ?_)
      have hbc : b < c := List.rel_of_pairwise_cons h₂ hc_bs
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx_cs
      · exact hc_bs
      · have hcx : c < x := List.rel_of_pairwise_cons h₁ hx_cs
        have hne : x ≠ b := by omega
        exact (List.mem_cons.mp (hm x hx)).resolve_left hne

private lemma divsOf_pairwise (n : ℕ) : (divsOf n).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

private lemma mem_divsOf {n d : ℕ} (hn : 0 < n) : d ∈ divsOf n ↔ d ∣ n := by
  simp only [divsOf, List.mem_filter, List.mem_range, decide_eq_true_iff]
  exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn h), h⟩⟩

private lemma divsOf_pos_of_mem {n d : ℕ} (hn : 0 < n) (hd : d ∈ divsOf n) : 0 < d :=
  Nat.pos_of_dvd_of_pos ((mem_divsOf hn).mp hd) hn

private lemma divsOf_eq_of_pairwise_mem {n : ℕ} {L : List ℕ}
    (hn : 0 < n) (hL : L.Pairwise (· < ·)) (hm : ∀ d, d ∈ L ↔ d ∣ n) :
    divsOf n = L :=
  eq_of_pairwise_lt (divsOf_pairwise n) hL (fun d => (mem_divsOf hn).trans (hm d).symm)

private lemma divsOf_one : divsOf 1 = [1] := by decide

private lemma divsOf_head_one {n : ℕ} (hn : 0 < n) :
    ∃ t : List ℕ, divsOf n = 1 :: t := by
  have h1 : 1 ∈ divsOf n := (mem_divsOf hn).mpr (one_dvd n)
  cases h : divsOf n with
  | nil => rw [h] at h1; cases h1
  | cons d t =>
    have hd_mem : d ∈ divsOf n := by rw [h]; exact .head t
    have hd_pos : 0 < d := divsOf_pos_of_mem hn hd_mem
    have hp : (d :: t).Pairwise (· < ·) := h ▸ divsOf_pairwise n
    rw [h] at h1
    rcases List.mem_cons.mp h1 with rfl | h1_t
    · exact ⟨t, rfl⟩
    · exact absurd (List.rel_of_pairwise_cons hp h1_t) (by omega)

private lemma consecProdSum_divsOf_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < consecProdSum (divsOf n) := by
  rcases divsOf_head_one (by omega : 0 < n) with ⟨t, ht⟩
  have hn_mem : n ∈ divsOf n := (mem_divsOf (by omega)).mpr (dvd_refl n)
  rw [ht] at hn_mem ⊢
  cases t with
  | nil =>
    rcases List.mem_cons.mp hn_mem with hEq | hnil
    · omega
    · cases hnil
  | cons d₂ rest =>
    have hp : (1 :: d₂ :: rest).Pairwise (· < ·) := ht ▸ divsOf_pairwise n
    have hd₂ : 1 < d₂ := List.rel_of_pairwise_cons hp (.head rest)
    simp only [consecProdSum]
    omega

/-! ### Pure-Bool list operations and `B_val` evaluation -/

private def listLen : List ℕ → ℕ
  | [] => 0
  | _ :: xs => (listLen xs).succ

private def scaleList (k : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => (x * k) :: scaleList k xs

private def mergeFuel : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    match Nat.ble x y with
    | true => x :: mergeFuel fuel xs (y :: ys)
    | false => y :: mergeFuel fuel (x :: xs) ys

private def mergeSorted (xs ys : List ℕ) : List ℕ :=
  mergeFuel (listLen xs + listLen ys) xs ys

private lemma listLen_eq (L : List ℕ) : listLen L = L.length := by
  induction L with
  | nil => rfl
  | cons _ xs ih => simp [listLen, ih]

private lemma mem_scaleList {k z : ℕ} {L : List ℕ} :
    z ∈ scaleList k L ↔ ∃ d ∈ L, d * k = z := by
  induction L with
  | nil => simp [scaleList]
  | cons x xs ih =>
    simp only [scaleList, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨d, hd, rfl⟩)
      · exact ⟨x, Or.inl rfl, rfl⟩
      · exact ⟨d, Or.inr hd, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      rcases hd with rfl | hd'
      · exact Or.inl rfl
      · exact Or.inr ⟨d, hd', rfl⟩

private lemma scaleList_pairwise {k : ℕ} (hk : 0 < k) {L : List ℕ}
    (hL : L.Pairwise (· < ·)) : (scaleList k L).Pairwise (· < ·) := by
  induction L with
  | nil => simp [scaleList]
  | cons x xs ih =>
    rw [scaleList, List.pairwise_cons]
    refine ⟨?_, ih (List.Pairwise.of_cons hL)⟩
    intro z hz
    rcases mem_scaleList.mp hz with ⟨d, hd, rfl⟩
    exact Nat.mul_lt_mul_of_pos_right (List.rel_of_pairwise_cons hL hd) hk

private lemma mem_mergeFuel :
    ∀ (fuel : ℕ) (xs ys : List ℕ) (z : ℕ),
      z ∈ mergeFuel fuel xs ys ↔ z ∈ xs ∨ z ∈ ys
  | 0, xs, ys, _ => List.mem_append
  | _ + 1, [], _, _ => by simp [mergeFuel]
  | _ + 1, _ :: _, [], _ => by simp [mergeFuel]
  | fuel + 1, x :: xs, y :: ys, z => by
    simp only [mergeFuel]
    cases hxy : Nat.ble x y
    · simp only [List.mem_cons, mem_mergeFuel fuel (x :: xs) ys z]
      tauto
    · simp only [List.mem_cons, mem_mergeFuel fuel xs (y :: ys) z]
      tauto

private lemma mergeFuel_pairwise :
    ∀ (fuel : ℕ) {xs ys : List ℕ},
      xs.length + ys.length ≤ fuel →
      xs.Pairwise (· < ·) →
      ys.Pairwise (· < ·) →
      (∀ u ∈ xs, u ∉ ys) →
      (mergeFuel fuel xs ys).Pairwise (· < ·)
  | 0, xs, ys, hlen, _, _, _ => by
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hy : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx; subst hy; simp [mergeFuel]
  | _ + 1, [], ys, _, _, hys, _ => by simpa [mergeFuel] using hys
  | _ + 1, x :: xs, [], _, hxs, _, _ => by simpa [mergeFuel] using hxs
  | fuel + 1, x :: xs, y :: ys, hlen, hxs, hys, hdisj => by
    simp only [mergeFuel]
    have hne_xy : x ≠ y := fun h => hdisj x (.head xs) (h ▸ .head ys)
    cases hble : Nat.ble x y
    · have hyx : y < x := by
        have : ¬ x ≤ y := fun h => by
          have htrue := Nat.ble_eq.mpr h
          rw [htrue] at hble
          cases hble
        omega
      rw [List.pairwise_cons]
      refine ⟨?_, mergeFuel_pairwise fuel (by simp at hlen ⊢; omega) hxs
        (List.Pairwise.of_cons hys) (fun u hu huy => hdisj u hu (.tail y huy))⟩
      intro z hz
      rcases (mem_mergeFuel fuel (x :: xs) ys z).mp hz with hzx | hzy
      · rcases List.mem_cons.mp hzx with rfl | hzxs
        · exact hyx
        · exact lt_trans hyx (List.rel_of_pairwise_cons hxs hzxs)
      · exact List.rel_of_pairwise_cons hys hzy
    · have hxy : x < y := by
        have : x ≤ y := Nat.ble_eq.mp hble
        omega
      rw [List.pairwise_cons]
      refine ⟨?_, mergeFuel_pairwise fuel (by simp at hlen ⊢; omega)
        (List.Pairwise.of_cons hxs) hys (fun u hu => hdisj u (.tail x hu))⟩
      intro z hz
      rcases (mem_mergeFuel fuel xs (y :: ys) z).mp hz with hzx | hzy
      · exact List.rel_of_pairwise_cons hxs hzx
      · rcases List.mem_cons.mp hzy with rfl | hzys
        · exact hxy
        · exact lt_trans hxy (List.rel_of_pairwise_cons hys hzys)

private lemma mem_mergeSorted {xs ys : List ℕ} {z : ℕ} :
    z ∈ mergeSorted xs ys ↔ z ∈ xs ∨ z ∈ ys :=
  mem_mergeFuel _ xs ys z

private lemma mergeSorted_pairwise {xs ys : List ℕ}
    (hxs : xs.Pairwise (· < ·)) (hys : ys.Pairwise (· < ·)) (hdisj : ∀ u ∈ xs, u ∉ ys) :
    (mergeSorted xs ys).Pairwise (· < ·) :=
  mergeFuel_pairwise _ (by simp [listLen_eq]) hxs hys hdisj

private lemma divsOf_mul_prime_pow_step {m p e : ℕ} {acc base : List ℕ}
    (hm : 0 < m) (hp : p.Prime) (hndvd : ¬ p ∣ m)
    (hbase : base = divsOf m) (hacc : acc = divsOf (m * p ^ e)) :
    mergeSorted acc (scaleList (p ^ (e + 1)) base) = divsOf (m * p ^ (e + 1)) := by
  have hp_pos : 0 < p := hp.pos
  have hpe_pos : 0 < p ^ e := pow_pos hp_pos e
  have hpe1_pos : 0 < p ^ (e + 1) := pow_pos hp_pos (e + 1)
  have hmpe_pos : 0 < m * p ^ e := Nat.mul_pos hm hpe_pos
  have hmpe1_pos : 0 < m * p ^ (e + 1) := Nat.mul_pos hm hpe1_pos
  have hacc_sort : acc.Pairwise (· < ·) := hacc ▸ divsOf_pairwise _
  have hbase_sort : base.Pairwise (· < ·) := hbase ▸ divsOf_pairwise _
  have hscale_sort : (scaleList (p ^ (e + 1)) base).Pairwise (· < ·) :=
    scaleList_pairwise hpe1_pos hbase_sort
  have hdisj : ∀ u ∈ acc, u ∉ scaleList (p ^ (e + 1)) base := by
    intro u hu hsc
    have hu_dvd : u ∣ m * p ^ e := (mem_divsOf hmpe_pos).mp (hacc ▸ hu)
    rcases mem_scaleList.mp hsc with ⟨d, _, rfl⟩
    have hpe1_dvd : p ^ (e + 1) ∣ m * p ^ e := dvd_trans (dvd_mul_left _ d) hu_dvd
    have hp_dvd_m : p ∣ m := by
      rcases hpe1_dvd with ⟨c, hc⟩
      have : m * p ^ e = (p * c) * p ^ e := by rw [hc]; ring
      exact ⟨c, Nat.mul_right_cancel hpe_pos this⟩
    exact hndvd hp_dvd_m
  symm
  refine divsOf_eq_of_pairwise_mem hmpe1_pos
    (mergeSorted_pairwise hacc_sort hscale_sort hdisj) ?_
  intro z
  rw [mem_mergeSorted, hacc, mem_divsOf hmpe_pos, mem_scaleList]
  constructor
  · rintro (hz | ⟨d, hd, rfl⟩)
    · exact dvd_trans hz ⟨p, by ring⟩
    · have hd_m : d ∣ m := (mem_divsOf hm).mp (hbase ▸ hd)
      exact mul_dvd_mul hd_m (dvd_refl _)
  · intro hz
    by_cases hpe1 : p ^ (e + 1) ∣ z
    · rcases hpe1 with ⟨d, rfl⟩
      have hd_m : d ∣ m := by
        rcases hz with ⟨c, hc⟩
        have : m * p ^ (e + 1) = (d * c) * p ^ (e + 1) := by rw [hc]; ring
        exact ⟨c, Nat.mul_right_cancel hpe1_pos this⟩
      exact Or.inr ⟨d, hbase ▸ (mem_divsOf hm).mpr hd_m, mul_comm _ _⟩
    · left
      rcases hz with ⟨k, hk⟩
      by_cases hpk : p ∣ k
      · rcases hpk with ⟨k', rfl⟩
        have : (m * p ^ e) * p = (z * k') * p := by
          calc (m * p ^ e) * p = m * p ^ (e + 1) := by ring
            _ = z * (p * k') := hk
            _ = (z * k') * p := by ring
        exact ⟨k', Nat.mul_right_cancel hp_pos this⟩
      · have hcop : Nat.Coprime (p ^ (e + 1)) k :=
          (hp.coprime_iff_not_dvd.mpr hpk).pow_left (e + 1)
        have hdvd_kz : p ^ (e + 1) ∣ k * z := ⟨m, by rw [mul_comm k z, ← hk, mul_comm]⟩
        exact absurd (hcop.dvd_of_dvd_mul_left hdvd_kz) hpe1

private lemma divsOf_mul_prime {m p : ℕ} {L : List ℕ}
    (hm : 0 < m) (hp : p.Prime) (hndvd : ¬ p ∣ m) (hL : L = divsOf m) :
    mergeSorted L (scaleList p L) = divsOf (m * p) := by
  simpa using divsOf_mul_prime_pow_step (e := 0) hm hp hndvd hL (by simpa using hL)

private def divsB : List ℕ :=
  let L0 : List ℕ := [1]
  let L1 := mergeSorted L0 (scaleList 11 L0)
  let L2 := mergeSorted L1 (scaleList 13 L1)
  let L3 := mergeSorted L2 (scaleList 17 L2)
  let L4 := mergeSorted L3 (scaleList 19 L3)
  let L5 := mergeSorted L4 (scaleList 23 L4)
  let L6 := mergeSorted L5 (scaleList 29 L5)
  let L7 := mergeSorted L6 (scaleList 31 L6)
  mergeSorted L7 (scaleList 37 L7)

private lemma divsOf_B_eq : divsOf B_val = divsB := by
  have h0 : ([1] : List ℕ) = divsOf 1 := divsOf_one.symm
  have h1 := divsOf_mul_prime (m := 1) (p := 11) (by decide) (by decide) (by decide) h0
  have h2 := divsOf_mul_prime (m := 1 * 11) (p := 13) (by decide) (by decide) (by decide) h1
  have h3 := divsOf_mul_prime (m := 1 * 11 * 13) (p := 17) (by decide) (by decide) (by decide) h2
  have h4 := divsOf_mul_prime (m := 1 * 11 * 13 * 17) (p := 19) (by decide) (by decide) (by decide) h3
  have h5 := divsOf_mul_prime (m := 1 * 11 * 13 * 17 * 19) (p := 23) (by decide) (by decide) (by decide) h4
  have h6 := divsOf_mul_prime (m := 1 * 11 * 13 * 17 * 19 * 23) (p := 29) (by decide) (by decide) (by decide) h5
  have h7 := divsOf_mul_prime (m := 1 * 11 * 13 * 17 * 19 * 23 * 29) (p := 31) (by decide) (by decide) (by decide) h6
  have h8 := divsOf_mul_prime (m := 1 * 11 * 13 * 17 * 19 * 23 * 29 * 31) (p := 37) (by decide) (by decide) (by decide) h7
  exact h8.symm

private lemma primorial_ratio_eq :
    kthPrimorial 12 / kthPrimorial (Nat.primeCounting' 8) = B_val := by
  have hc : Nat.primeCounting' 8 = 4 := by decide
  have h0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_count (show Nat.Prime 2 by decide)
  have h1 : Nat.nth Nat.Prime 1 = 3 := Nat.nth_count (show Nat.Prime 3 by decide)
  have h2 : Nat.nth Nat.Prime 2 = 5 := Nat.nth_count (show Nat.Prime 5 by decide)
  have h3 : Nat.nth Nat.Prime 3 = 7 := Nat.nth_count (show Nat.Prime 7 by decide)
  have h4 : Nat.nth Nat.Prime 4 = 11 := Nat.nth_count (show Nat.Prime 11 by decide)
  have h5 : Nat.nth Nat.Prime 5 = 13 := Nat.nth_count (show Nat.Prime 13 by decide)
  have h6 : Nat.nth Nat.Prime 6 = 17 := Nat.nth_count (show Nat.Prime 17 by decide)
  have h7 : Nat.nth Nat.Prime 7 = 19 := Nat.nth_count (show Nat.Prime 19 by decide)
  have h8 : Nat.nth Nat.Prime 8 = 23 := Nat.nth_count (show Nat.Prime 23 by decide)
  have h9 : Nat.nth Nat.Prime 9 = 29 := Nat.nth_count (show Nat.Prime 29 by decide)
  have h10 : Nat.nth Nat.Prime 10 = 31 := Nat.nth_count (show Nat.Prime 31 by decide)
  have h11 : Nat.nth Nat.Prime 11 = 37 := Nat.nth_count (show Nat.Prime 37 by decide)
  rw [hc]
  simp only [kthPrimorial_succ, kthPrimorial_zero, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  rfl

private lemma a_B_val : a B_val = 8 := by
  rw [a_eq, divsOf_B_eq]
  decide +kernel

/-! ### Reciprocal consecutive-pair functional `phi`, reversal, and sublist monotonicity -/

private def phi : List ℕ → ℚ
  | x :: y :: rest => (1 : ℚ) / ((x : ℚ) * (y : ℚ)) + phi (y :: rest)
  | _ => 0

private lemma phi_nonneg : ∀ L : List ℕ, 0 ≤ phi L
  | [] => le_rfl
  | [_] => le_rfl
  | _ :: y :: rest => add_nonneg (by positivity) (phi_nonneg (y :: rest))

private lemma phi_append_two :
    ∀ (xs : List ℕ) (u v : ℕ),
      phi (xs ++ [u, v]) = phi (xs ++ [u]) + (1 : ℚ) / ((u : ℚ) * (v : ℚ))
  | [], u, v => by simp [phi]
  | [x], u, v => by simp [phi]
  | x :: y :: rest, u, v => by
    have ih := phi_append_two (y :: rest) u v
    simp only [List.cons_append] at ih
    simp only [List.cons_append, phi, ih]
    ring

private lemma phi_reverse : ∀ L : List ℕ, phi L.reverse = phi L
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
    have hrev : (x :: y :: rest).reverse = rest.reverse ++ [y, x] := by simp [List.reverse_cons]
    have hrev' : (y :: rest).reverse = rest.reverse ++ [y] := by simp [List.reverse_cons]
    rw [hrev, phi_append_two, ← hrev', phi_reverse (y :: rest), phi]
    ring

private lemma mul_sq_phi_map_div {n : ℕ} (hn : 0 < n) :
    ∀ {L : List ℕ}, (∀ d ∈ L, d ∣ n) →
      ((n : ℚ) ^ 2) * phi (L.map (n / ·)) = (consecProdSum L : ℚ)
  | [], _ => by simp [phi, consecProdSum]
  | [_], _ => by simp [phi, consecProdSum]
  | d₁ :: d₂ :: rest, hdvd => by
    have hd₁ : d₁ ∣ n := hdvd d₁ (.head _)
    have hd₂ : d₂ ∣ n := hdvd d₂ (.tail d₁ (.head _))
    have hq₁_mul : (n / d₁) * d₁ = n := Nat.div_mul_cancel hd₁
    have hq₂_mul : (n / d₂) * d₂ = n := Nat.div_mul_cancel hd₂
    have hq₁_ne : ((n / d₁ : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (show n / d₁ ≠ 0 from fun h => by rw [h, zero_mul] at hq₁_mul; omega)
    have hq₂_ne : ((n / d₂ : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (show n / d₂ ≠ 0 from fun h => by rw [h, zero_mul] at hq₂_mul; omega)
    have hq₁_q : ((n / d₁ : ℕ) : ℚ) * (d₁ : ℚ) = (n : ℚ) := by exact_mod_cast hq₁_mul
    have hq₂_q : ((n / d₂ : ℕ) : ℚ) * (d₂ : ℚ) = (n : ℚ) := by exact_mod_cast hq₂_mul
    have hterm : ((n : ℚ) ^ 2) * ((1 : ℚ) / (((n / d₁ : ℕ) : ℚ) * ((n / d₂ : ℕ) : ℚ))) =
        (d₁ : ℚ) * (d₂ : ℚ) := by
      have hn_sq : (n : ℚ) ^ 2 =
          (((n / d₁ : ℕ) : ℚ) * (d₁ : ℚ)) * (((n / d₂ : ℕ) : ℚ) * (d₂ : ℚ)) := by
        rw [hq₁_q, hq₂_q, sq]
      rw [hn_sq]
      field_simp [hq₁_ne, hq₂_ne]
    have ih := mul_sq_phi_map_div hn (L := d₂ :: rest) (fun d hd => hdvd d (.tail d₁ hd))
    simp only [List.map_cons] at ih
    simp only [List.map_cons, phi, mul_add, hterm, ih, consecProdSum, Nat.cast_add, Nat.cast_mul]

private lemma divsOf_map_div_reverse {n : ℕ} (hn : 0 < n) :
    ((divsOf n).map (n / ·)).reverse = divsOf n := by
  have hgt : ((divsOf n).map (n / ·)).Pairwise (· > ·) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (divsOf_pairwise n)
    intro d₁ d₂ hd₁ hd₂ hlt
    have hd₁_dvd : d₁ ∣ n := (mem_divsOf hn).mp hd₁
    have hd₂_dvd : d₂ ∣ n := (mem_divsOf hn).mp hd₂
    have h1 : (n / d₁) * d₁ = n := Nat.div_mul_cancel hd₁_dvd
    have h2 : (n / d₂) * d₂ = n := Nat.div_mul_cancel hd₂_dvd
    have hq₂_ne : n / d₂ ≠ 0 := fun h0 => by rw [h0, zero_mul] at h2; omega
    have hq₂_pos : 0 < n / d₂ := Nat.pos_of_ne_zero hq₂_ne
    have : (n / d₂) * d₁ < (n / d₁) * d₁ := by
      calc (n / d₂) * d₁ < (n / d₂) * d₂ := Nat.mul_lt_mul_of_pos_left hlt hq₂_pos
        _ = (n / d₁) * d₁ := by rw [h2, h1]
    exact (Nat.mul_lt_mul_right (Nat.pos_of_dvd_of_pos hd₁_dvd hn)).mp this
  have hlt_rev : (((divsOf n).map (n / ·)).reverse).Pairwise (· < ·) := by
    rw [List.pairwise_reverse]
    exact List.Pairwise.imp (fun h => h) hgt
  symm
  refine divsOf_eq_of_pairwise_mem hn hlt_rev ?_
  intro d
  simp only [List.mem_reverse, List.mem_map, mem_divsOf hn]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact Nat.div_dvd_of_dvd hu
  · intro hd
    refine ⟨n / d, Nat.div_dvd_of_dvd hd, Nat.div_div_self hd (by omega)⟩

private lemma consecProdSum_divsOf_eq {n : ℕ} (hn : 0 < n) :
    (consecProdSum (divsOf n) : ℚ) = ((n : ℚ) ^ 2) * phi (divsOf n) := by
  have h1 := mul_sq_phi_map_div hn (L := divsOf n) (fun d hd => (mem_divsOf hn).mp hd)
  have h2 : phi ((divsOf n).map (n / ·)) = phi (divsOf n) := by
    rw [← phi_reverse ((divsOf n).map (n / ·)), divsOf_map_div_reverse hn]
  rw [h2] at h1
  exact h1.symm

private lemma phi_cons_le_of_sublist :
    ∀ {t₁ t₂ : List ℕ} {u : ℕ},
      t₁.Sublist t₂ →
      (u :: t₂).Pairwise (· < ·) →
      0 < u →
      phi (u :: t₁) ≤ phi (u :: t₂)
  | _, _, _, .slnil, _, _ => le_rfl
  | t₁, _, u, .cons y hsub, hsort, hu => by
    have huy : u < y := List.rel_of_pairwise_cons hsort (.head _)
    have hy_pos : 0 < y := lt_trans hu huy
    have hsort_y : (y :: _).Pairwise (· < ·) := List.Pairwise.of_cons hsort
    cases t₁ with
    | nil =>
      simp only [phi]
      exact add_nonneg (by positivity) (phi_nonneg _)
    | cons z zs =>
      have hz_mem : z ∈ _ := List.Sublist.subset hsub (.head zs)
      have hyz : y < z := List.rel_of_pairwise_cons hsort_y hz_mem
      have ih := phi_cons_le_of_sublist hsub hsort_y hy_pos
      simp only [phi] at ih ⊢
      have hrec_le : (1 : ℚ) / ((u : ℚ) * (z : ℚ)) ≤ (1 : ℚ) / ((u : ℚ) * (y : ℚ)) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast le_of_lt hyz) (by positivity)
      have hnonneg : (0 : ℚ) ≤ (1 : ℚ) / ((y : ℚ) * (z : ℚ)) := by positivity
      linarith
  | _, _, u, .cons_cons y hsub, hsort, hu => by
    have huy : u < y := List.rel_of_pairwise_cons hsort (.head _)
    have hy_pos : 0 < y := lt_trans hu huy
    have ih := phi_cons_le_of_sublist hsub (List.Pairwise.of_cons hsort) hy_pos
    simp only [phi]
    linarith

private lemma a_eq_eight_bounds {x : ℕ} (hx : 2 ≤ x) (ha : a x = 8) :
    8 * consecProdSum (divsOf x) ≤ x ^ 2 ∧ x ^ 2 < 9 * consecProdSum (divsOf x) := by
  have hs_pos : 0 < consecProdSum (divsOf x) := consecProdSum_divsOf_pos hx
  have hne : consecProdSum (divsOf x) ≠ 0 := by omega
  rw [a_eq, ite_eq_right_iff.mpr (fun h => absurd h hne)] at ha
  have hmod := Nat.div_add_mod (x ^ 2) (consecProdSum (divsOf x))
  have hlt := Nat.mod_lt (x ^ 2) hs_pos
  rw [ha] at hmod
  omega

private lemma ne_eight_of_phi_le_ninth {x : ℕ} (hx : 2 ≤ x)
    (hphi : phi (divsOf x) ≤ (1 : ℚ) / 9) : a x ≠ 8 := by
  intro ha
  have hbounds := a_eq_eight_bounds hx ha
  have hs_eq := consecProdSum_divsOf_eq (n := x) (by omega)
  have hx2_pos : (0 : ℚ) < (x : ℚ) ^ 2 := by positivity
  have hlt : (x : ℚ) ^ 2 < 9 * (consecProdSum (divsOf x) : ℚ) := by exact_mod_cast hbounds.2
  rw [hs_eq] at hlt
  nlinarith

private lemma not_dvd_of_prime_le_seven {x p : ℕ}
    (hx : 2 ≤ x) (ha : a x = 8) (hp : p.Prime) (hp7 : p ≤ 7) :
    ¬ p ∣ x := by
  intro hdvd
  have hbounds := a_eq_eight_bounds hx ha
  have hp2 : 2 ≤ p := hp.two_le
  rcases eq_or_ne x p with rfl | hxp
  · have hsort2 : ([1, x] : List ℕ).Pairwise (· < ·) := by simp [hp.one_lt]
    have hdivs : divsOf x = [1, x] := by
      refine divsOf_eq_of_pairwise_mem (by omega) hsort2 ?_
      intro d
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact (Nat.dvd_prime hp).symm
    rw [hdivs] at hbounds
    simp only [consecProdSum, one_mul, add_zero] at hbounds
    nlinarith
  · have hpx : p < x := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) (Ne.symm hxp)
    rcases divsOf_head_one (by omega : 0 < x) with ⟨t, ht⟩
    have hsort3 : ([1, p, x] : List ℕ).Pairwise (· < ·) := by
      simp [hp.one_lt, hpx, show 1 < x by omega]
    have hsub_full : [1, p, x].Sublist (1 :: t) := by
      rw [← ht]
      refine sublist_of_pairwise_lt_subset hsort3 (divsOf_pairwise x) ?_
      intro d hd
      rw [mem_divsOf (by omega)]
      rcases List.mem_cons.mp hd with h1 | hd1
      · rw [h1]; exact one_dvd x
      · rcases List.mem_cons.mp hd1 with h2 | hd2
        · rw [h2]; exact hdvd
        · have h3 : d = x := List.mem_singleton.mp hd2
          exact h3 ▸ dvd_refl x
    have hsub : [p, x].Sublist t := by
      cases hsub_full with
      | cons _ h' =>
        have h1_in : 1 ∈ t := List.Sublist.subset h' (.head _)
        have hsort1 : (1 :: t).Pairwise (· < ·) := ht ▸ divsOf_pairwise x
        exact absurd (List.rel_of_pairwise_cons hsort1 h1_in) (by omega)
      | cons_cons _ h' => exact h'
    have hphi_le : phi [1, p, x] ≤ phi (divsOf x) := by
      rw [ht]
      exact phi_cons_le_of_sublist hsub (ht ▸ divsOf_pairwise x) (by decide)
    have hphi_gt : (1 : ℚ) / 8 < phi [1, p, x] := by
      simp only [phi, Nat.cast_one, one_mul, add_zero]
      have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
      have hp_le8 : (p : ℚ) < 8 := by exact_mod_cast (by omega : p < 8)
      have h1 : (1 : ℚ) / 8 < (1 : ℚ) / (p : ℚ) :=
        one_div_lt_one_div_of_lt hp_pos hp_le8
      have h2 : (0 : ℚ) < (1 : ℚ) / ((p : ℚ) * (x : ℚ)) := by positivity
      linarith
    have hs_eq := consecProdSum_divsOf_eq (n := x) (by omega)
    have hx2_pos : (0 : ℚ) < (x : ℚ) ^ 2 := by positivity
    have h8s : (8 : ℚ) * (consecProdSum (divsOf x) : ℚ) ≤ (x : ℚ) ^ 2 := by
      exact_mod_cast hbounds.1
    rw [hs_eq] at h8s
    have hphi_ub : phi (divsOf x) ≤ (1 : ℚ) / 8 := by nlinarith [hx2_pos]
    linarith

private lemma prime_ge_eleven_of_a_eq_eight {x q : ℕ}
    (hx : 2 ≤ x) (ha : a x = 8) (hq : q.Prime) (hdvd : q ∣ x) : 11 ≤ q := by
  by_contra hlt
  have hle10 : q ≤ 10 := by omega
  have hq7 : q ≤ 7 := by
    by_contra hgt7
    have : q = 8 ∨ q = 9 ∨ q = 10 := by omega
    rcases this with rfl | rfl | rfl
    · exact absurd hq (by decide)
    · exact absurd hq (by decide)
    · exact absurd hq (by decide)
  exact not_dvd_of_prime_le_seven hx ha hq hq7 hdvd

/-! ### Bounds A, B, and C for 11-rough branch-and-bound pruning -/

private def lastBelow (p : ℕ) : List ℕ → ℕ → ℕ
  | [], last => last
  | d :: ds, last =>
    match Nat.ble (d + 1) p with
    | true => lastBelow p ds d
    | false => last

private lemma lastBelow_spec (p : ℕ) :
    ∀ (L : List ℕ) (last : ℕ),
      last < p →
      (lastBelow p L last = last ∨ lastBelow p L last ∈ L) ∧ lastBelow p L last < p
  | [], last, hlt => ⟨Or.inl rfl, hlt⟩
  | d :: ds, last, hlt => by
    simp only [lastBelow]
    cases hble : Nat.ble (d + 1) p
    · exact ⟨Or.inl rfl, hlt⟩
    · have hdp : d < p := by
        have := Nat.ble_eq.mp hble
        omega
      rcases lastBelow_spec p ds d hdp with ⟨hmem, hlt'⟩
      refine ⟨?_, hlt'⟩
      rcases hmem with hEq | hIn
      · rw [hEq]; exact Or.inr (.head ds)
      · exact Or.inr (.tail d hIn)

private lemma lastBelow_divsOf_mem_lt {cur p : ℕ} (hcur : 0 < cur) (hp : 1 < p) :
    lastBelow p (divsOf cur) 1 ∈ divsOf cur ∧
      lastBelow p (divsOf cur) 1 < p ∧
      0 < lastBelow p (divsOf cur) 1 := by
  rcases lastBelow_spec p (divsOf cur) 1 hp with ⟨hmem, hlt⟩
  have h_in : lastBelow p (divsOf cur) 1 ∈ divsOf cur := by
    rcases hmem with hEq | hIn
    · rw [hEq]; exact (mem_divsOf hcur).mpr (one_dvd cur)
    · exact hIn
  exact ⟨h_in, hlt, divsOf_pos_of_mem hcur h_in⟩

private lemma filter_lt_eq_nil_of_ge {p : ℕ} :
    ∀ {L : List ℕ}, L.Pairwise (· < ·) → (∀ x ∈ L, p ≤ x) → L.filter (· < p) = []
  | [], _, _ => rfl
  | c :: cs, hsort, hge => by
    have hcp : ¬ c < p := by have := hge c (.head cs); omega
    rw [List.filter_cons_of_neg (by simpa using hcp)]
    exact filter_lt_eq_nil_of_ge (List.Pairwise.of_cons hsort) (fun x hx => hge x (.tail c hx))

private lemma phi_filter_lt_append (p : ℕ) (tail : List ℕ) :
    ∀ (c : ℕ) (cs : List ℕ),
      (c :: cs).Pairwise (· < ·) →
      c < p →
      phi (((c :: cs).filter (· < p)) ++ (p :: tail)) =
        phi ((c :: cs).filter (· < p)) +
          (1 : ℚ) / ((lastBelow p cs c : ℚ) * (p : ℚ)) + phi (p :: tail)
  | c, [], _, hcp => by
    rw [List.filter_cons_of_pos (by simpa using hcp), List.filter_nil]
    simp [lastBelow, phi]
  | c, b :: bs, hsort, hcp => by
    rw [List.filter_cons_of_pos (by simpa using hcp)]
    simp only [lastBelow]
    cases hble : Nat.ble (b + 1) p
    · have hbp : p ≤ b := by
        have : ¬ b + 1 ≤ p := fun h => by
          have htrue := Nat.ble_eq.mpr h
          rw [htrue] at hble
          cases hble
        omega
      have hnil : (b :: bs).filter (· < p) = [] := by
        refine filter_lt_eq_nil_of_ge (List.Pairwise.of_cons hsort) ?_
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxbs
        · exact hbp
        · have hbx : b < x := List.rel_of_pairwise_cons (List.Pairwise.of_cons hsort) hxbs
          omega
      rw [hnil]
      simp [phi]
    · have hbp : b < p := by
        have := Nat.ble_eq.mp hble
        omega
      have ih := phi_filter_lt_append p tail b bs (List.Pairwise.of_cons hsort) hbp
      have htf : (b :: bs).filter (· < p) = b :: bs.filter (· < p) :=
        List.filter_cons_of_pos (decide_eq_true hbp)
      rw [htf] at ih ⊢
      simp only [List.cons_append] at ih
      simp only [List.cons_append, phi]
      linarith

private def oddChain (p : ℕ) : ℕ → List ℕ
  | 0 => [p]
  | N + 1 => p :: oddChain (p + 2) N

private lemma oddChain_head (p N : ℕ) : ∃ t, oddChain p N = p :: t := by
  cases N <;> exact ⟨_, rfl⟩

private lemma mem_oddChain :
    ∀ (N p u : ℕ), u ∈ oddChain p N ↔ p ≤ u ∧ u ≤ p + 2 * N ∧ u % 2 = p % 2
  | 0, p, u => by
    simp only [oddChain, List.mem_singleton]
    omega
  | N + 1, p, u => by
    simp only [oddChain, List.mem_cons, mem_oddChain N (p + 2) u]
    omega

private lemma oddChain_pairwise :
    ∀ (N p : ℕ), (oddChain p N).Pairwise (· < ·)
  | 0, p => by simp [oddChain]
  | N + 1, p => by
    rw [oddChain, List.pairwise_cons]
    refine ⟨?_, oddChain_pairwise N (p + 2)⟩
    intro u hu
    have := (mem_oddChain N (p + 2) u).mp hu
    omega

private lemma two_mul_phi_oddChain :
    ∀ (N p : ℕ), 0 < p →
      2 * phi (oddChain p N) = (1 : ℚ) / (p : ℚ) - (1 : ℚ) / ((p + 2 * N : ℕ) : ℚ)
  | 0, p, _ => by simp [oddChain, phi]
  | N + 1, p, _ => by
    have ih := two_mul_phi_oddChain N (p + 2) (by omega)
    rcases oddChain_head (p + 2) N with ⟨t, ht⟩
    have hstep : phi (oddChain p (N + 1)) =
        (1 : ℚ) / ((p : ℚ) * ((p + 2 : ℕ) : ℚ)) + phi (oddChain (p + 2) N) := by
      rw [oddChain, ht, phi]
    rw [hstep, mul_add, ih]
    have hp_ne : (p : ℚ) ≠ 0 := by positivity
    have hp2_ne : ((p + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    have heq_end : ((p + 2 + 2 * N : ℕ) : ℚ) = ((p + 2 * (N + 1) : ℕ) : ℚ) := by
      exact_mod_cast (by omega : p + 2 + 2 * N = p + 2 * (N + 1))
    rw [heq_end]
    push_cast
    field_simp
    ring

private lemma boundA_sound {cur m p : ℕ}
    (hcur : 0 < cur) (hm : 2 ≤ m) (hcur_odd : ¬ 2 ∣ cur)
    (hp : p.Prime) (hp11 : 11 ≤ p)
    (hm_rough : ∀ q, q.Prime → q ∣ m → p ≤ q)
    (hble : Nat.ble
      (18 * p * lastBelow p (divsOf cur) 1 * consecProdSum (divsOf cur) +
        9 * (cur * cur) * (2 + lastBelow p (divsOf cur) 1))
      (2 * p * lastBelow p (divsOf cur) 1 * (cur * cur)) = true) :
    a (cur * m) ≠ 8 := by
  let x := cur * m
  have hx2 : 2 ≤ x := by dsimp only [x]; nlinarith
  have hm_odd : ¬ 2 ∣ m := fun h2 => by
    have := hm_rough 2 Nat.prime_two h2
    omega
  have hx_odd : ¬ 2 ∣ x := fun h2 => by
    rcases Nat.prime_two.dvd_mul.mp h2 with hc | hm2
    · exact hcur_odd hc
    · exact hm_odd hm2
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  rcases divsOf_head_one hcur with ⟨tA, htA⟩
  rcases divsOf_head_one (by omega : 0 < x) with ⟨tX, htX⟩
  rcases oddChain_head p x with ⟨tOdd, htOdd⟩
  have h1p : 1 < p := by omega
  let low := (divsOf cur).filter (· < p)
  have hlow_head : low = 1 :: tA.filter (· < p) := by
    dsimp only [low]
    rw [htA]
    exact List.filter_cons_of_pos (decide_eq_true h1p)
  let U := low ++ oddChain p x
  have hU_head : U = 1 :: (tA.filter (· < p) ++ oddChain p x) := by
    simp [U, hlow_head]
  have hU_sort : U.Pairwise (· < ·) := by
    rw [List.pairwise_append]
    refine ⟨List.Pairwise.filter _ (divsOf_pairwise cur), oddChain_pairwise x p, ?_⟩
    intro u hu v hv
    have hu_lt : u < p := by simpa [low] using (List.mem_filter.mp hu).2
    have hv_ge : p ≤ v := ((mem_oddChain x p v).mp hv).1
    omega
  have hsub_full : (divsOf x).Sublist U := by
    refine sublist_of_pairwise_lt_subset (divsOf_pairwise x) hU_sort ?_
    intro d hd
    have hd_dvd : d ∣ x := (mem_divsOf (by omega)).mp hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    rw [List.mem_append]
    by_cases hdp : d < p
    · left
      have hcop : Nat.Coprime d m := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne1
        have hq_prime : (Nat.gcd d m).minFac.Prime := Nat.minFac_prime hne1
        have hq_d : (Nat.gcd d m).minFac ∣ d :=
          dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left d m)
        have hq_m : (Nat.gcd d m).minFac ∣ m :=
          dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right d m)
        have hle1 : (Nat.gcd d m).minFac ≤ d := Nat.le_of_dvd hd_pos hq_d
        have hge1 : p ≤ (Nat.gcd d m).minFac := hm_rough _ hq_prime hq_m
        omega
      have hd_cur : d ∣ cur := hcop.dvd_of_dvd_mul_right (by simpa [x, mul_comm] using hd_dvd)
      simp only [low, List.mem_filter, mem_divsOf hcur, decide_eq_true_iff]
      exact ⟨hd_cur, hdp⟩
    · right
      rw [mem_oddChain]
      have hd_le : d ≤ x := Nat.le_of_dvd (by omega) hd_dvd
      have hd_odd : d % 2 = 1 := by
        by_contra heven
        have : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
        exact hx_odd (dvd_trans this hd_dvd)
      omega
  have hsub_tail : tX.Sublist (tA.filter (· < p) ++ oddChain p x) := by
    rw [htX, hU_head] at hsub_full
    cases hsub_full with
    | cons _ h' =>
      have h1_in : 1 ∈ tA.filter (· < p) ++ oddChain p x := List.Sublist.subset h' (.head _)
      have hsort1 : (1 :: (tA.filter (· < p) ++ oddChain p x)).Pairwise (· < ·) :=
        hU_head ▸ hU_sort
      exact absurd (List.rel_of_pairwise_cons hsort1 h1_in) (by omega)
    | cons_cons _ h' => exact h'
  have hphi_x_le : phi (divsOf x) ≤ phi U := by
    rw [htX, hU_head]
    exact phi_cons_le_of_sublist hsub_tail (hU_head ▸ hU_sort) (by decide)
  have hlast_eq : lastBelow p (1 :: tA) 1 = lastBelow p tA 1 := by
    rw [lastBelow]
    have hb1 : Nat.ble 2 p = true := Nat.ble_eq.mpr (by omega)
    simp [hb1]
  have hphi_U : phi U = phi low +
      (1 : ℚ) / ((lastBelow p (divsOf cur) 1 : ℚ) * (p : ℚ)) + phi (oddChain p x) := by
    have h1 := phi_filter_lt_append p tOdd 1 tA (htA ▸ divsOf_pairwise cur) h1p
    dsimp only [U, low]
    rw [htA, htOdd, hlast_eq]
    linarith
  have hlow_sub : (tA.filter (· < p)).Sublist tA := List.filter_sublist
  have hphi_low_le : phi low ≤ phi (divsOf cur) := by
    rw [hlow_head, htA]
    exact phi_cons_le_of_sublist hlow_sub (htA ▸ divsOf_pairwise cur) (by decide)
  have hphi_odd_le : phi (oddChain p x) ≤ (1 : ℚ) / (2 * (p : ℚ)) := by
    have h2 := two_mul_phi_oddChain x p (by omega)
    have hpos_end : (0 : ℚ) ≤ (1 : ℚ) / ((p + 2 * x : ℕ) : ℚ) := by positivity
    have : (1 : ℚ) / (2 * (p : ℚ)) = ((1 : ℚ) / (p : ℚ)) / 2 := by ring
    linarith
  have hphi_comb : phi (divsOf x) ≤ phi (divsOf cur) +
      (1 : ℚ) / ((lastBelow p (divsOf cur) 1 : ℚ) * (p : ℚ)) +
      (1 : ℚ) / (2 * (p : ℚ)) := by
    linarith
  rcases lastBelow_divsOf_mem_lt hcur h1p with ⟨_, _, hlast_pos⟩
  have hnat_ineq :
      18 * p * lastBelow p (divsOf cur) 1 * consecProdSum (divsOf cur) +
        9 * (cur * cur) * (2 + lastBelow p (divsOf cur) 1) ≤
      2 * p * lastBelow p (divsOf cur) 1 * (cur * cur) :=
    Nat.ble_eq.mp hble
  have hq_ineq :
      (18 : ℚ) * (p : ℚ) * (lastBelow p (divsOf cur) 1 : ℚ) *
          (consecProdSum (divsOf cur) : ℚ) +
        9 * ((cur : ℚ) ^ 2) * (2 + (lastBelow p (divsOf cur) 1 : ℚ)) ≤
      2 * (p : ℚ) * (lastBelow p (divsOf cur) 1 : ℚ) * ((cur : ℚ) ^ 2) := by
    have hcast :
        ((18 * p * lastBelow p (divsOf cur) 1 * consecProdSum (divsOf cur) +
          9 * (cur * cur) * (2 + lastBelow p (divsOf cur) 1) : ℕ) : ℚ) ≤
        ((2 * p * lastBelow p (divsOf cur) 1 * (cur * cur) : ℕ) : ℚ) := by
      exact_mod_cast hnat_ineq
    push_cast at hcast
    linarith
  have hs_cur := consecProdSum_divsOf_eq hcur
  rw [hs_cur] at hq_ineq
  have hp_q : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
  have hlast_q : (0 : ℚ) < (lastBelow p (divsOf cur) 1 : ℚ) := by exact_mod_cast hlast_pos
  have hcur2_q : (0 : ℚ) < (cur : ℚ) ^ 2 := by positivity
  have hdenom_pos : (0 : ℚ) < 18 * (p : ℚ) * (lastBelow p (divsOf cur) 1 : ℚ) * ((cur : ℚ) ^ 2) := by
    positivity
  have hmul_ub :
      (18 * (p : ℚ) * (lastBelow p (divsOf cur) 1 : ℚ) * ((cur : ℚ) ^ 2)) *
        (phi (divsOf cur) +
          (1 : ℚ) / ((lastBelow p (divsOf cur) 1 : ℚ) * (p : ℚ)) +
          (1 : ℚ) / (2 * (p : ℚ))) =
      18 * (p : ℚ) * (lastBelow p (divsOf cur) 1 : ℚ) * (((cur : ℚ) ^ 2) * phi (divsOf cur)) +
        9 * ((cur : ℚ) ^ 2) * (2 + (lastBelow p (divsOf cur) 1 : ℚ)) := by
    field_simp
    ring
  have hphi_ninth : phi (divsOf x) ≤ (1 : ℚ) / 9 := by
    have h1 :
        (18 * (p : ℚ) * (lastBelow p (divsOf cur) 1 : ℚ) * ((cur : ℚ) ^ 2)) * phi (divsOf x) ≤
        2 * (p : ℚ) * (lastBelow p (divsOf cur) 1 : ℚ) * ((cur : ℚ) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hphi_comb (le_of_lt hdenom_pos)
      linarith
    have h2 :
        2 * (p : ℚ) * (lastBelow p (divsOf cur) 1 : ℚ) * ((cur : ℚ) ^ 2) =
        (18 * (p : ℚ) * (lastBelow p (divsOf cur) 1 : ℚ) * ((cur : ℚ) ^ 2)) * ((1 : ℚ) / 9) := by
      ring
    rw [h2] at h1
    exact le_of_mul_le_mul_left h1 hdenom_pos
  exact ne_eight_of_phi_le_ninth hx2 hphi_ninth

/-! ### Insertion upper bound for Bounds B and C -/

private def insertSorted (z : ℕ) : List ℕ → List ℕ
  | [] => [z]
  | y :: ys => if z ≤ y then z :: y :: ys else y :: insertSorted z ys

private def insertList (zs L : List ℕ) : List ℕ :=
  zs.foldl (fun acc z => insertSorted z acc) L

private lemma mem_insertSorted {z w : ℕ} :
    ∀ {L : List ℕ}, w ∈ insertSorted z L ↔ w = z ∨ w ∈ L
  | [] => by simp [insertSorted]
  | y :: ys => by
    simp only [insertSorted]
    split_ifs <;> simp [mem_insertSorted, _root_.or_left_comm]

private lemma insertSorted_pairwise {z : ℕ} :
    ∀ {L : List ℕ}, L.Pairwise (· < ·) → z ∉ L → (insertSorted z L).Pairwise (· < ·)
  | [], _, _ => List.pairwise_singleton _ _
  | y :: ys, hsort, hz => by
    have hne : z ≠ y := fun h => hz (h ▸ .head ys)
    have hzys : z ∉ ys := fun h => hz (.tail y h)
    simp only [insertSorted]
    split_ifs with hzy
    · have hlt : z < y := by omega
      rw [List.pairwise_cons]
      refine ⟨?_, hsort⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hwys
      · exact hlt
      · exact lt_trans hlt (List.rel_of_pairwise_cons hsort hwys)
    · have hgt : y < z := by omega
      rw [List.pairwise_cons]
      refine ⟨?_, insertSorted_pairwise (List.Pairwise.of_cons hsort) hzys⟩
      intro w hw
      rcases mem_insertSorted.mp hw with rfl | hwys
      · exact hgt
      · exact List.rel_of_pairwise_cons hsort hwys

private lemma phi_insertSorted_le :
    ∀ {L : List ℕ} {u₀ z : ℕ},
      L.Pairwise (· < ·) →
      (∀ x ∈ L, 0 < x) →
      z ∉ L →
      u₀ ∈ L →
      u₀ < z →
      phi (insertSorted z L) ≤ phi L + (1 : ℚ) / ((u₀ : ℚ) * (z : ℚ))
  | [], _, _, _, _, _, hu₀, _ => nomatch hu₀
  | [c], u₀, z, _, _, _, hu₀, hlt => by
    rcases List.mem_singleton.mp hu₀ with rfl
    have hnot : ¬ z ≤ u₀ := by omega
    simp [insertSorted, hnot, phi]
  | c :: b :: rest, u₀, z, hsort, hpos, hz, hu₀, hlt => by
    have hc_pos : 0 < c := hpos c (.head _)
    have hb_pos : 0 < b := hpos b (.tail c (.head _))
    have hc_le_u₀ : c ≤ u₀ := by
      rcases List.mem_cons.mp hu₀ with rfl | htail
      · exact le_rfl
      · exact le_of_lt (List.rel_of_pairwise_cons hsort htail)
    have hnot_zc : ¬ z ≤ c := by omega
    rw [insertSorted, ite_eq_right_iff.mpr (fun h => absurd h hnot_zc)]
    have hc_q : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc_pos
    have hb_q : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb_pos
    have hz_q : (0 : ℚ) < (z : ℚ) := by exact_mod_cast (by omega : 0 < z)
    by_cases hzb : z ≤ b
    · have hzb_lt : z < b := lt_of_le_of_ne hzb (fun h => hz (h ▸ .tail c (.head _)))
      have hu₀_eq : u₀ = c := by
        rcases List.mem_cons.mp hu₀ with rfl | htail
        · rfl
        · rcases List.mem_cons.mp htail with rfl | hrest
          · omega
          · have hbu : b < u₀ :=
              List.rel_of_pairwise_cons (List.Pairwise.of_cons hsort) hrest
            omega
      subst hu₀_eq
      have hhead : insertSorted z (b :: rest) = z :: b :: rest := by
        simp [insertSorted, hzb]
      rw [hhead]
      simp only [phi]
      have hrec : (1 : ℚ) / ((z : ℚ) * (b : ℚ)) ≤ (1 : ℚ) / ((u₀ : ℚ) * (b : ℚ)) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_lt hlt) (by positivity)
      linarith
    · have hbz : b < z := by omega
      have hhead : insertSorted z (b :: rest) = b :: insertSorted z rest := by
        simp [insertSorted, hzb]
      have hsort_b : (b :: rest).Pairwise (· < ·) := List.Pairwise.of_cons hsort
      have hpos_b : ∀ x ∈ b :: rest, 0 < x := fun x hx => hpos x (.tail c hx)
      have hz_b : z ∉ b :: rest := fun h => hz (.tail c h)
      have hphi_head : phi (c :: insertSorted z (b :: rest)) =
          (1 : ℚ) / ((c : ℚ) * (b : ℚ)) + phi (insertSorted z (b :: rest)) := by
        rw [hhead, phi, ← hhead]
      rw [hphi_head]
      rcases List.mem_cons.mp hu₀ with rfl | hu₀_b
      · have ih := phi_insertSorted_le hsort_b hpos_b hz_b (.head rest) hbz
        have hcb : u₀ < b := List.rel_of_pairwise_cons hsort (.head rest)
        have hrec : (1 : ℚ) / ((b : ℚ) * (z : ℚ)) ≤ (1 : ℚ) / ((u₀ : ℚ) * (z : ℚ)) := by
          apply one_div_le_one_div_of_le (by positivity)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_lt hcb) (by positivity)
        simp only [phi]
        linarith
      · have ih := phi_insertSorted_le hsort_b hpos_b hz_b hu₀_b hlt
        simp only [phi]
        linarith

private lemma insertList_tail_spec {k : ℕ} (hk : 0 < k) :
    ∀ (tA : List ℕ) (d₀ : ℕ) (L : List ℕ),
      (d₀ :: tA).Pairwise (· < ·) →
      0 < d₀ →
      L.Pairwise (· < ·) →
      (∀ x ∈ L, 0 < x) →
      d₀ * k ∈ L →
      (∀ d ∈ tA, d * k ∉ L) →
      let L' := insertList (tA.map (· * k)) L
      L'.Pairwise (· < ·) ∧
        (∀ x ∈ L', 0 < x) ∧
        (∀ w, w ∈ L' ↔ w ∈ L ∨ ∃ d ∈ tA, d * k = w) ∧
        phi L' ≤ phi L + ((1 : ℚ) / ((k : ℚ) ^ 2)) * phi (d₀ :: tA)
  | [], d₀, L, _, _, hL, hpos, _, _ => by
    refine ⟨hL, hpos, ?_, ?_⟩
    · intro w; simp [insertList]
    · simp [insertList, phi]
  | d₁ :: rest, d₀, L, hA, hd₀, hL, hpos, hd₀_in, hdisj => by
    have hd₀₁ : d₀ < d₁ := List.rel_of_pairwise_cons hA (.head rest)
    have hd₁_pos : 0 < d₁ := lt_trans hd₀ hd₀₁
    have hd₁k_not : d₁ * k ∉ L := hdisj d₁ (.head rest)
    have hlt_k : d₀ * k < d₁ * k := Nat.mul_lt_mul_of_pos_right hd₀₁ hk
    let L₁ := insertSorted (d₁ * k) L
    have hL₁_sort : L₁.Pairwise (· < ·) := insertSorted_pairwise hL hd₁k_not
    have hL₁_pos : ∀ x ∈ L₁, 0 < x := by
      intro x hx
      rcases mem_insertSorted.mp hx with rfl | hxL
      · exact Nat.mul_pos hd₁_pos hk
      · exact hpos x hxL
    have hd₁k_in : d₁ * k ∈ L₁ := mem_insertSorted.mpr (Or.inl rfl)
    have hdisj₁ : ∀ d ∈ rest, d * k ∉ L₁ := by
      intro d hd hmem
      rcases mem_insertSorted.mp hmem with hEq | hmemL
      · have hd₁d : d₁ < d :=
          List.rel_of_pairwise_cons (List.Pairwise.of_cons hA) hd
        have : d₁ * k < d * k := Nat.mul_lt_mul_of_pos_right hd₁d hk
        omega
      · exact hdisj d (.tail d₁ hd) hmemL
    have hphi₁ : phi L₁ ≤ phi L + (1 : ℚ) / (((d₀ * k : ℕ) : ℚ) * ((d₁ * k : ℕ) : ℚ)) :=
      phi_insertSorted_le hL hpos hd₁k_not hd₀_in hlt_k
    rcases insertList_tail_spec hk rest d₁ L₁ (List.Pairwise.of_cons hA) hd₁_pos
        hL₁_sort hL₁_pos hd₁k_in hdisj₁ with ⟨hsort', hpos', hmem', hphi'⟩
    have hfold_step : insertList ((d₁ :: rest).map (· * k)) L = insertList (rest.map (· * k)) L₁ :=
      rfl
    dsimp only
    rw [hfold_step]
    refine ⟨hsort', hpos', ?_, ?_⟩
    · intro w
      rw [hmem', mem_insertSorted]
      constructor
      · rintro ((rfl | hwL) | ⟨d, hd, rfl⟩)
        · exact Or.inr ⟨d₁, .head rest, rfl⟩
        · exact Or.inl hwL
        · exact Or.inr ⟨d, .tail d₁ hd, rfl⟩
      · rintro (hwL | ⟨d, hd, rfl⟩)
        · exact Or.inl (Or.inr hwL)
        · rcases List.mem_cons.mp hd with rfl | hd'
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨d, hd', rfl⟩
    · have hterm_eq :
          (1 : ℚ) / (((d₀ * k : ℕ) : ℚ) * ((d₁ * k : ℕ) : ℚ)) =
          ((1 : ℚ) / ((k : ℚ) ^ 2)) * ((1 : ℚ) / ((d₀ : ℚ) * (d₁ : ℚ))) := by
        push_cast
        ring
      rw [hterm_eq] at hphi₁
      simp only [phi]
      linarith

private lemma insertScale_spec {k u₀ : ℕ} {tA L : List ℕ}
    (hk : 0 < k) (hA : (1 :: tA).Pairwise (· < ·))
    (hL : L.Pairwise (· < ·)) (hpos : ∀ x ∈ L, 0 < x)
    (hu₀ : u₀ ∈ L) (hlt : u₀ < k)
    (hdisj : ∀ d ∈ (1 :: tA : List ℕ), d * k ∉ L) :
    let L' := insertList ((1 :: tA).map (· * k)) L
    L'.Pairwise (· < ·) ∧
      (∀ x ∈ L', 0 < x) ∧
      k ∈ L' ∧
      (∀ w, w ∈ L' ↔ w ∈ L ∨ ∃ d ∈ (1 :: tA : List ℕ), d * k = w) ∧
      phi L' ≤ phi L + (1 : ℚ) / ((u₀ : ℚ) * (k : ℚ)) +
        ((1 : ℚ) / ((k : ℚ) ^ 2)) * phi (1 :: tA) := by
  have hk_not : k ∉ L := by simpa using hdisj 1 (.head tA)
  let L₁ := insertSorted k L
  have hL₁_sort : L₁.Pairwise (· < ·) := insertSorted_pairwise hL hk_not
  have hL₁_pos : ∀ x ∈ L₁, 0 < x := by
    intro x hx
    rcases mem_insertSorted.mp hx with rfl | hxL
    · exact hk
    · exact hpos x hxL
  have h1k_in : 1 * k ∈ L₁ := by simpa [L₁] using mem_insertSorted.mpr (Or.inl rfl)
  have hdisj₁ : ∀ d ∈ tA, d * k ∉ L₁ := by
    intro d hd hmem
    rcases mem_insertSorted.mp hmem with hEq | hmemL
    · have h1d : 1 < d := List.rel_of_pairwise_cons hA hd
      have : 1 * k < d * k := Nat.mul_lt_mul_of_pos_right h1d hk
      omega
    · exact hdisj d (.tail 1 hd) hmemL
  have hphi₁ : phi L₁ ≤ phi L + (1 : ℚ) / ((u₀ : ℚ) * (k : ℚ)) :=
    phi_insertSorted_le hL hpos hk_not hu₀ hlt
  rcases insertList_tail_spec hk tA 1 L₁ hA (by decide) hL₁_sort hL₁_pos h1k_in hdisj₁ with
    ⟨hsort', hpos', hmem', hphi'⟩
  have hfold_eq : insertList ((1 :: tA).map (· * k)) L = insertList (tA.map (· * k)) L₁ := by
    simp [insertList, L₁]
  dsimp only
  rw [hfold_eq]
  refine ⟨hsort', hpos', ?_, ?_, ?_⟩
  · rw [hmem']
    exact Or.inl (mem_insertSorted.mpr (Or.inl rfl))
  · intro w
    rw [hmem', mem_insertSorted]
    constructor
    · rintro ((hwEq | hwL) | ⟨d, hd, rfl⟩)
      · rw [hwEq]; exact Or.inr ⟨1, .head tA, one_mul k⟩
      · exact Or.inl hwL
      · exact Or.inr ⟨d, .tail 1 hd, rfl⟩
    · rintro (hwL | ⟨d, hd, rfl⟩)
      · exact Or.inl (Or.inr hwL)
      · rcases List.mem_cons.mp hd with rfl | hd'
        · simp
        · exact Or.inr ⟨d, hd', rfl⟩
  · linarith

private lemma eq_of_mul_eq_of_coprime {cur m d₁ d₂ y₁ y₂ : ℕ}
    (hcop : Nat.Coprime cur m)
    (hd₁ : d₁ ∣ cur) (hd₂ : d₂ ∣ cur) (hy₁ : y₁ ∣ m) (hy₂ : y₂ ∣ m)
    (heq : d₁ * y₁ = d₂ * y₂) : y₁ = y₂ := by
  have h1 : y₁ ∣ y₂ := by
    have hc1 : Nat.Coprime y₁ d₂ := (hcop.coprime_dvd_left hd₂).symm.coprime_dvd_left hy₁
    exact hc1.dvd_of_dvd_mul_left ⟨d₁, by rw [mul_comm y₁ d₁, heq]⟩
  have h2 : y₂ ∣ y₁ := by
    have hc2 : Nat.Coprime y₂ d₁ := (hcop.coprime_dvd_left hd₁).symm.coprime_dvd_left hy₂
    exact hc2.dvd_of_dvd_mul_left ⟨d₂, by rw [mul_comm y₂ d₂, ← heq]⟩
  exact Nat.dvd_antisymm h1 h2

private lemma phi_divsOf_mul_prime_le {cur p q : ℕ}
    (hcur : 0 < cur) (hp11 : 11 ≤ p) (hq : q.Prime) (hpq : p ≤ q)
    (hcop : Nat.Coprime cur q) :
    phi (divsOf (cur * q)) ≤
      (1 + (1 : ℚ) / ((p : ℚ) ^ 2)) * phi (divsOf cur) +
        (1 : ℚ) / ((lastBelow p (divsOf cur) 1 : ℚ) * (p : ℚ)) := by
  rcases divsOf_head_one hcur with ⟨tA, htA⟩
  rcases lastBelow_divsOf_mem_lt hcur (by omega : 1 < p) with ⟨hlast_in, hlast_lt, hlast_pos⟩
  have hdisj : ∀ d ∈ (1 :: tA : List ℕ), d * q ∉ divsOf cur := by
    intro d hd hmem
    have hd_cur : d ∣ cur := (mem_divsOf hcur).mp (htA ▸ hd)
    have hdq_cur : d * q ∣ cur := (mem_divsOf hcur).mp hmem
    have := eq_of_mul_eq_of_coprime hcop hd_cur hdq_cur (dvd_refl q) (one_dvd q) (by ring)
    have hq2 := hq.two_le
    omega
  have hspec := insertScale_spec (k := q) (u₀ := lastBelow p (divsOf cur) 1)
    (tA := tA) (L := divsOf cur) hq.pos (htA ▸ divsOf_pairwise cur)
    (divsOf_pairwise cur) (fun x hx => divsOf_pos_of_mem hcur hx)
    hlast_in (lt_of_lt_of_le hlast_lt hpq) hdisj
  rcases hspec with ⟨hsort', _, _, hmem', hphi'⟩
  have hdivs_eq : divsOf (cur * q) = insertList ((1 :: tA).map (· * q)) (divsOf cur) := by
    refine divsOf_eq_of_pairwise_mem (Nat.mul_pos hcur hq.pos) hsort' ?_
    intro w
    rw [hmem', ← htA, mem_divsOf hcur]
    constructor
    · rintro (hw | ⟨d, hd, rfl⟩)
      · exact dvd_mul_of_dvd_left hw q
      · exact mul_dvd_mul ((mem_divsOf hcur).mp hd) (dvd_refl q)
    · intro hw
      rcases Nat.dvd_mul.mp hw with ⟨d₁, d₂, hd₁, hd₂, rfl⟩
      rcases (Nat.dvd_prime hq).mp hd₂ with rfl | rfl
      · simpa using Or.inl hd₁
      · exact Or.inr ⟨d₁, (mem_divsOf hcur).mpr hd₁, rfl⟩
  have hphiA : phi (1 :: tA) = phi (divsOf cur) := by rw [htA]
  rw [hdivs_eq]
  rw [hphiA] at hphi'
  have hp_q : (0 : ℚ) < (p : ℚ) := by positivity
  have hpq_q : (p : ℚ) ≤ (q : ℚ) := by exact_mod_cast hpq
  have hlast_q : (0 : ℚ) < (lastBelow p (divsOf cur) 1 : ℚ) := by exact_mod_cast hlast_pos
  have h1 : (1 : ℚ) / ((lastBelow p (divsOf cur) 1 : ℚ) * (q : ℚ)) ≤
      (1 : ℚ) / ((lastBelow p (divsOf cur) 1 : ℚ) * (p : ℚ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left hpq_q (le_of_lt hlast_q)
  have h2 : (1 : ℚ) / ((q : ℚ) ^ 2) ≤ (1 : ℚ) / ((p : ℚ) ^ 2) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hphi_nn : 0 ≤ phi (divsOf cur) := phi_nonneg _
  have h2_mul : ((1 : ℚ) / ((q : ℚ) ^ 2)) * phi (divsOf cur) ≤
      ((1 : ℚ) / ((p : ℚ) ^ 2)) * phi (divsOf cur) :=
    mul_le_mul_of_nonneg_right h2 hphi_nn
  linarith

private lemma boundB_sound {cur m p : ℕ}
    (hcur : 0 < cur) (hm : 2 ≤ m) (hxm : cur * m < B_val)
    (hcur_below : ∀ r, r.Prime → r ∣ cur → r < p)
    (hp11 : 11 ≤ p)
    (hm_rough : ∀ q, q.Prime → q ∣ m → p ≤ q)
    (hB_p2 : Nat.ble B_val (cur * (p * p)) = true)
    (hble : Nat.ble
      (9 * (p * p + 1) * lastBelow p (divsOf cur) 1 * consecProdSum (divsOf cur) +
        9 * p * (cur * cur))
      ((p * p) * lastBelow p (divsOf cur) 1 * (cur * cur)) = true) :
    a (cur * m) ≠ 8 := by
  have hp2_ge : B_val ≤ cur * (p * p) := Nat.ble_eq.mp hB_p2
  have hm_lt_p2 : m < p * p := by
    by_contra hge
    have : cur * (p * p) ≤ cur * m := Nat.mul_le_mul_left cur (by omega)
    omega
  let q := m.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ m := Nat.minFac_dvd m
  have hpq : p ≤ q := hm_rough q hq_prime hq_dvd
  have hm_eq_q : m = q := by
    rcases hq_dvd with ⟨r, hr⟩
    by_cases hr1 : r = 1
    · rw [hr, hr1, mul_one]
    · have hr0 : r ≠ 0 := fun h0 => by rw [h0, mul_zero] at hr; omega
      have hr_prime : r.minFac.Prime := Nat.minFac_prime hr1
      have hr_dvd_m : r.minFac ∣ m := dvd_trans (Nat.minFac_dvd r) ⟨q, by rw [hr, mul_comm]⟩
      have hpr : p ≤ r.minFac := hm_rough _ hr_prime hr_dvd_m
      have hle_r : r.minFac ≤ r := Nat.le_of_dvd (by omega) (Nat.minFac_dvd r)
      have : p * p ≤ q * r := Nat.mul_le_mul hpq (le_trans hpr hle_r)
      omega
  rw [hm_eq_q]
  have hcop : Nat.Coprime cur q := by
    refine (hq_prime.coprime_iff_not_dvd.mpr ?_).symm
    intro hq_cur
    have := hcur_below q hq_prime hq_cur
    omega
  have hphi_ub := phi_divsOf_mul_prime_le hcur hp11 hq_prime hpq hcop
  rcases lastBelow_divsOf_mem_lt hcur (by omega : 1 < p) with ⟨_, _, hlast_pos⟩
  have hnat_ineq :
      9 * (p * p + 1) * lastBelow p (divsOf cur) 1 * consecProdSum (divsOf cur) +
        9 * p * (cur * cur) ≤
      (p * p) * lastBelow p (divsOf cur) 1 * (cur * cur) :=
    Nat.ble_eq.mp hble
  have hq_ineq :
      9 * ((p : ℚ) ^ 2 + 1) * (lastBelow p (divsOf cur) 1 : ℚ) *
          (consecProdSum (divsOf cur) : ℚ) +
        9 * (p : ℚ) * ((cur : ℚ) ^ 2) ≤
      ((p : ℚ) ^ 2) * (lastBelow p (divsOf cur) 1 : ℚ) * ((cur : ℚ) ^ 2) := by
    have hcast :
        ((9 * (p * p + 1) * lastBelow p (divsOf cur) 1 * consecProdSum (divsOf cur) +
          9 * p * (cur * cur) : ℕ) : ℚ) ≤
        (((p * p) * lastBelow p (divsOf cur) 1 * (cur * cur) : ℕ) : ℚ) := by
      exact_mod_cast hnat_ineq
    push_cast at hcast
    linarith
  rw [consecProdSum_divsOf_eq hcur] at hq_ineq
  have hp_q : (0 : ℚ) < (p : ℚ) := by positivity
  have hlast_q : (0 : ℚ) < (lastBelow p (divsOf cur) 1 : ℚ) := by exact_mod_cast hlast_pos
  have hcur2_q : (0 : ℚ) < (cur : ℚ) ^ 2 := by positivity
  have hdenom_pos :
      (0 : ℚ) < 9 * ((p : ℚ) ^ 2) * (lastBelow p (divsOf cur) 1 : ℚ) * ((cur : ℚ) ^ 2) := by
    positivity
  have hmul_ub :
      (9 * ((p : ℚ) ^ 2) * (lastBelow p (divsOf cur) 1 : ℚ) * ((cur : ℚ) ^ 2)) *
        ((1 + (1 : ℚ) / ((p : ℚ) ^ 2)) * phi (divsOf cur) +
          (1 : ℚ) / ((lastBelow p (divsOf cur) 1 : ℚ) * (p : ℚ))) =
      9 * ((p : ℚ) ^ 2 + 1) * (lastBelow p (divsOf cur) 1 : ℚ) *
          (((cur : ℚ) ^ 2) * phi (divsOf cur)) +
        9 * (p : ℚ) * ((cur : ℚ) ^ 2) := by
    field_simp
  have hphi_ninth : phi (divsOf (cur * q)) ≤ (1 : ℚ) / 9 := by
    have h1 :
        (9 * ((p : ℚ) ^ 2) * (lastBelow p (divsOf cur) 1 : ℚ) * ((cur : ℚ) ^ 2)) *
          phi (divsOf (cur * q)) ≤
        ((p : ℚ) ^ 2) * (lastBelow p (divsOf cur) 1 : ℚ) * ((cur : ℚ) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hphi_ub (le_of_lt hdenom_pos)
      linarith
    have h2 :
        ((p : ℚ) ^ 2) * (lastBelow p (divsOf cur) 1 : ℚ) * ((cur : ℚ) ^ 2) =
        (9 * ((p : ℚ) ^ 2) * (lastBelow p (divsOf cur) 1 : ℚ) * ((cur : ℚ) ^ 2)) *
          ((1 : ℚ) / 9) := by
      ring
    rw [h2] at h1
    exact le_of_mul_le_mul_left h1 hdenom_pos
  exact ne_eight_of_phi_le_ninth (by nlinarith) hphi_ninth

private lemma inv_add_two_sq_add_inv_pow_four_le {p : ℕ} (hp11 : 11 ≤ p) :
    (1 : ℚ) / (((p : ℚ) + 2) ^ 2) + (1 : ℚ) / ((p : ℚ) ^ 4) ≤
      (1 : ℚ) / ((p : ℚ) ^ 2) := by
  have hp_q : (11 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp11
  have hpoly :
      ((p : ℚ) ^ 2) * (((p : ℚ) + 2) ^ 2) - (((p : ℚ) ^ 4) + (((p : ℚ) + 2) ^ 2)) =
      4 * ((p : ℚ) - 11) ^ 3 + 135 * ((p : ℚ) - 11) ^ 2 + 1514 * ((p : ℚ) - 11) + 5639 := by
    ring
  have hsub_nn : (0 : ℚ) ≤ (p : ℚ) - 11 := by linarith
  have hpoly_nn : (0 : ℚ) ≤
      4 * ((p : ℚ) - 11) ^ 3 + 135 * ((p : ℚ) - 11) ^ 2 + 1514 * ((p : ℚ) - 11) + 5639 := by
    positivity
  have hnum_le : ((p : ℚ) ^ 4) + (((p : ℚ) + 2) ^ 2) ≤
      ((p : ℚ) ^ 2) * (((p : ℚ) + 2) ^ 2) := by linarith
  have hden_pos : (0 : ℚ) < (((p : ℚ) + 2) ^ 2) * ((p : ℚ) ^ 4) := by positivity
  have hstep1 :
      (1 : ℚ) / (((p : ℚ) + 2) ^ 2) + (1 : ℚ) / ((p : ℚ) ^ 4) =
      (((p : ℚ) ^ 4) + (((p : ℚ) + 2) ^ 2)) / ((((p : ℚ) + 2) ^ 2) * ((p : ℚ) ^ 4)) := by
    field_simp
  have hstep2 :
      (((p : ℚ) ^ 2) * (((p : ℚ) + 2) ^ 2)) / ((((p : ℚ) + 2) ^ 2) * ((p : ℚ) ^ 4)) =
      (1 : ℚ) / ((p : ℚ) ^ 2) := by
    field_simp
  rw [hstep1, ← hstep2]
  exact div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos)

private lemma phi_divsOf_mul_BelowCube_le {cur m p : ℕ}
    (hcur : 0 < cur) (hm : 2 ≤ m) (hm_lt_p3 : m < p * p * p)
    (hcur_below : ∀ r, r.Prime → r ∣ cur → r < p)
    (hp11 : 11 ≤ p)
    (hm_rough : ∀ q, q.Prime → q ∣ m → p ≤ q) :
    phi (divsOf (cur * m)) ≤
      (1 + (2 : ℚ) / ((p : ℚ) ^ 2)) * phi (divsOf cur) +
        (1 : ℚ) / ((lastBelow p (divsOf cur) 1 : ℚ) * (p : ℚ)) +
        (2 : ℚ) / ((p : ℚ) ^ 2) := by
  have hcop_m : Nat.Coprime cur m := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    have hq_p : (Nat.gcd cur m).minFac.Prime := Nat.minFac_prime hne1
    have hlt := hcur_below _ hq_p (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _))
    have hge := hm_rough _ hq_p (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _))
    omega
  let q₁ := m.minFac
  have hq₁_p : q₁.Prime := Nat.minFac_prime (by omega)
  have hq₁_dvd : q₁ ∣ m := Nat.minFac_dvd m
  have hpq₁ : p ≤ q₁ := hm_rough q₁ hq₁_p hq₁_dvd
  rcases hq₁_dvd with ⟨m₂, hm₂_eq⟩
  have hm₂_pos : 0 < m₂ := by
    by_contra h0
    have hz0 : m₂ = 0 := by omega
    rw [hz0, mul_zero] at hm₂_eq
    omega
  by_cases hm₂_one : m₂ = 1
  · have hm_eq : m = q₁ := by rw [hm₂_eq, hm₂_one, mul_one]
    have hcop_q₁ : Nat.Coprime cur q₁ := hm_eq ▸ hcop_m
    rw [hm_eq]
    have hB := phi_divsOf_mul_prime_le hcur hp11 hq₁_p hpq₁ hcop_q₁
    have h1 : (0 : ℚ) ≤ ((1 : ℚ) / ((p : ℚ) ^ 2)) * phi (divsOf cur) :=
      mul_nonneg (by positivity) (phi_nonneg _)
    have h2 : (0 : ℚ) ≤ (2 : ℚ) / ((p : ℚ) ^ 2) := by positivity
    have hexp_b :
        (1 + (1 : ℚ) / ((p : ℚ) ^ 2)) * phi (divsOf cur) +
          ((1 : ℚ) / ((p : ℚ) ^ 2)) * phi (divsOf cur) =
        (1 + (2 : ℚ) / ((p : ℚ) ^ 2)) * phi (divsOf cur) := by
      ring
    linarith
  · let q₂ := m₂.minFac
    have hq₂_p : q₂.Prime := Nat.minFac_prime hm₂_one
    have hq₂_m₂ : q₂ ∣ m₂ := Nat.minFac_dvd m₂
    have hq₂_m : q₂ ∣ m := dvd_trans hq₂_m₂ ⟨q₁, by rw [hm₂_eq, mul_comm]⟩
    have hq₁₂ : q₁ ≤ q₂ := Nat.minFac_le_of_dvd hq₂_p.two_le hq₂_m
    have hm₂_eq_q₂ : m₂ = q₂ := by
      rcases hq₂_m₂ with ⟨m₃, hm₃_eq⟩
      by_cases hm₃_one : m₃ = 1
      · rw [hm₃_eq, hm₃_one, mul_one]
      · have hm₃0 : m₃ ≠ 0 := fun h0 => by rw [h0, mul_zero] at hm₃_eq; omega
        have hq₃_p : m₃.minFac.Prime := Nat.minFac_prime hm₃_one
        have hq₃_m : m₃.minFac ∣ m :=
          dvd_trans (Nat.minFac_dvd m₃) ⟨q₁ * q₂, by rw [hm₂_eq, hm₃_eq]; ring⟩
        have hpq₃ : p ≤ m₃.minFac := hm_rough _ hq₃_p hq₃_m
        have hle₃ : m₃.minFac ≤ m₃ := Nat.le_of_dvd (by omega) (Nat.minFac_dvd m₃)
        have hge_p3 : p * p * p ≤ m := by
          rw [hm₂_eq, hm₃_eq]
          calc p * p * p = p * (p * p) := by ring
            _ ≤ q₁ * (q₂ * m₃) :=
              Nat.mul_le_mul hpq₁ (Nat.mul_le_mul (le_trans hpq₁ hq₁₂) (le_trans hpq₃ hle₃))
        omega
    have hm_prod : m = q₁ * q₂ := by rw [hm₂_eq, hm₂_eq_q₂]
    rcases divsOf_head_one hcur with ⟨tA, htA⟩
    rcases lastBelow_divsOf_mem_lt hcur (by omega : 1 < p) with ⟨hlast_in, hlast_lt, hlast_pos⟩
    have hdisj₁ : ∀ d ∈ (1 :: tA : List ℕ), d * q₁ ∉ divsOf cur := by
      intro d hd hmem
      have hd_cur : d ∣ cur := (mem_divsOf hcur).mp (htA ▸ hd)
      have hdq_cur : d * q₁ ∣ cur := (mem_divsOf hcur).mp hmem
      have := eq_of_mul_eq_of_coprime hcop_m hd_cur hdq_cur ⟨q₂, hm_prod⟩ (one_dvd m) (by ring)
      have := hq₁_p.two_le
      omega
    rcases insertScale_spec (k := q₁) (u₀ := lastBelow p (divsOf cur) 1)
        (tA := tA) (L := divsOf cur) hq₁_p.pos (htA ▸ divsOf_pairwise cur)
        (divsOf_pairwise cur) (fun x hx => divsOf_pos_of_mem hcur hx)
        hlast_in (lt_of_lt_of_le hlast_lt hpq₁) hdisj₁ with
      ⟨hsort₁, hpos₁, hq₁_in₁, hmem₁, hphi₁⟩
    let L₁ := insertList ((1 :: tA).map (· * q₁)) (divsOf cur)
    by_cases heq12 : q₁ = q₂
    · -- Case m = q₁ ^ 2
      have hm_sq : m = q₁ * q₁ := by rw [hm_prod, ← heq12]
      have hsq_dvd_m : q₁ * q₁ ∣ m := ⟨1, by rw [hm_sq, mul_one]⟩
      have hdisj₂ : ∀ d ∈ (1 :: tA : List ℕ), d * (q₁ * q₁) ∉ L₁ := by
        intro d hd hmem
        have hd_cur : d ∣ cur := (mem_divsOf hcur).mp (htA ▸ hd)
        rcases (hmem₁ _).mp hmem with h_in0 | ⟨d', hd', hEq⟩
        · have hd'_cur : d * (q₁ * q₁) ∣ cur := (mem_divsOf hcur).mp h_in0
          have := eq_of_mul_eq_of_coprime hcop_m hd_cur hd'_cur hsq_dvd_m
            (one_dvd m) (by ring)
          nlinarith [hq₁_p.two_le]
        · have hd'_cur : d' ∣ cur := (mem_divsOf hcur).mp (htA ▸ hd')
          have := eq_of_mul_eq_of_coprime hcop_m hd_cur hd'_cur hsq_dvd_m
            ⟨q₁, hm_sq⟩ hEq.symm
          nlinarith [hq₁_p.two_le]
      have hq₁_lt_sq : q₁ < q₁ * q₁ := by nlinarith [hq₁_p.two_le]
      rcases insertScale_spec (k := q₁ * q₁) (u₀ := q₁) (tA := tA) (L := L₁)
          (Nat.mul_pos hq₁_p.pos hq₁_p.pos) (htA ▸ divsOf_pairwise cur)
          hsort₁ hpos₁ hq₁_in₁ hq₁_lt_sq hdisj₂ with
        ⟨hsort₂, _, _, hmem₂, hphi₂⟩
      let L₂ := insertList ((1 :: tA).map (· * (q₁ * q₁))) L₁
      have hdivs_eq : divsOf (cur * m) = L₂ := by
        refine divsOf_eq_of_pairwise_mem (by nlinarith) hsort₂ ?_
        intro w
        rw [hmem₂, hmem₁, ← htA, mem_divsOf hcur]
        constructor
        · rintro ((hw | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩)
          · exact dvd_mul_of_dvd_left hw m
          · exact hm_sq ▸ mul_dvd_mul ((mem_divsOf hcur).mp hd) ⟨q₁, rfl⟩
          · exact hm_sq ▸ mul_dvd_mul ((mem_divsOf hcur).mp hd) (dvd_refl _)
        · intro hw
          rw [hm_sq] at hw
          rcases Nat.dvd_mul.mp hw with ⟨d₁, d₂, hd₁, hd₂, rfl⟩
          have hd₂_pow : d₂ ∣ q₁ ^ 2 := by simpa [sq] using hd₂
          rcases (Nat.dvd_prime_pow hq₁_p).mp hd₂_pow with ⟨j, hj, rfl⟩
          have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
          rcases this with rfl | rfl | rfl
          · rw [pow_zero, mul_one]; exact Or.inl (Or.inl hd₁)
          · rw [pow_one]; exact Or.inl (Or.inr ⟨d₁, (mem_divsOf hcur).mpr hd₁, rfl⟩)
          · rw [sq]; exact Or.inr ⟨d₁, (mem_divsOf hcur).mpr hd₁, rfl⟩
      have hphiA : phi (1 :: tA) = phi (divsOf cur) := by rw [htA]
      rw [hdivs_eq]
      rw [hphiA] at hphi₁ hphi₂
      have hpq₁_q : (p : ℚ) ≤ (q₁ : ℚ) := by exact_mod_cast hpq₁
      have hp_q : (11 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp11
      have hq₁_q11 : (11 : ℚ) ≤ (q₁ : ℚ) := le_trans hp_q hpq₁_q
      have hlast_q : (0 : ℚ) < (lastBelow p (divsOf cur) 1 : ℚ) := by exact_mod_cast hlast_pos
      have h_last_term : (1 : ℚ) / ((lastBelow p (divsOf cur) 1 : ℚ) * (q₁ : ℚ)) ≤
          (1 : ℚ) / ((lastBelow p (divsOf cur) 1 : ℚ) * (p : ℚ)) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact mul_le_mul_of_nonneg_left hpq₁_q (le_of_lt hlast_q)
      have h_head2 : (1 : ℚ) / ((q₁ : ℚ) * ((q₁ * q₁ : ℕ) : ℚ)) ≤ (2 : ℚ) / ((p : ℚ) ^ 2) := by
        have hle1 : (1 : ℚ) / ((q₁ : ℚ) * ((q₁ * q₁ : ℕ) : ℚ)) ≤ (1 : ℚ) / ((p : ℚ) ^ 2) := by
          apply one_div_le_one_div_of_le (by positivity)
          push_cast
          have hq₁_sq_ge : (p : ℚ) ^ 2 ≤ (q₁ : ℚ) ^ 2 := by nlinarith
          nlinarith
        have hp2_nn : (0 : ℚ) ≤ (1 : ℚ) / ((p : ℚ) ^ 2) := by positivity
        have htwo : (1 : ℚ) / ((p : ℚ) ^ 2) + (1 : ℚ) / ((p : ℚ) ^ 2) = (2 : ℚ) / ((p : ℚ) ^ 2) := by
          ring
        linarith
      have h_mult1 : (1 : ℚ) / ((q₁ : ℚ) ^ 2) ≤ (1 : ℚ) / ((p : ℚ) ^ 2) := by
        apply one_div_le_one_div_of_le (by positivity); nlinarith
      have h_mult2 : (1 : ℚ) / (((q₁ * q₁ : ℕ) : ℚ) ^ 2) ≤ (1 : ℚ) / ((p : ℚ) ^ 2) := by
        apply one_div_le_one_div_of_le (by positivity)
        push_cast
        have hpow4 : ((q₁ : ℚ) * (q₁ : ℚ)) ^ 2 = ((q₁ : ℚ) ^ 2) * ((q₁ : ℚ) ^ 2) := by ring
        rw [hpow4]
        have hq₁_sq_ge : (p : ℚ) ^ 2 ≤ (q₁ : ℚ) ^ 2 := by nlinarith
        have hp_sq1 : (1 : ℚ) ≤ (p : ℚ) ^ 2 := by nlinarith
        nlinarith
      have hphi_nn : 0 ≤ phi (divsOf cur) := phi_nonneg _
      have hm1 := mul_le_mul_of_nonneg_right h_mult1 hphi_nn
      have hm2 := mul_le_mul_of_nonneg_right h_mult2 hphi_nn
      have hfold_L₁ : phi (insertList ((1 :: tA).map (· * q₁)) (divsOf cur)) = phi L₁ := rfl
      have hfold_L₂ : phi (insertList ((1 :: tA).map (· * (q₁ * q₁))) L₁) = phi L₂ := rfl
      rw [hfold_L₁] at hphi₁
      rw [hfold_L₂] at hphi₂
      have hexp_sq :
          (1 + (2 : ℚ) / ((p : ℚ) ^ 2)) * phi (divsOf cur) =
          phi (divsOf cur) + ((1 : ℚ) / ((p : ℚ) ^ 2)) * phi (divsOf cur) +
            ((1 : ℚ) / ((p : ℚ) ^ 2)) * phi (divsOf cur) := by
        ring
      linarith
    · -- Case m = q₁ * q₂ with p ≤ q₁ < q₂ (both odd primes, so q₁ + 2 ≤ q₂)
      have hq₁_lt_q₂ : q₁ < q₂ := lt_of_le_of_ne hq₁₂ heq12
      have hq₁_odd : q₁ % 2 = 1 := by
        rcases hq₁_p.eq_two_or_odd with h2 | hodd
        · omega
        · exact hodd
      have hq₂_odd : q₂ % 2 = 1 := by
        rcases hq₂_p.eq_two_or_odd with h2 | hodd
        · omega
        · exact hodd
      have hq₂_gap : q₁ + 2 ≤ q₂ := by omega
      have hdisj₂ : ∀ d ∈ (1 :: tA : List ℕ), d * q₂ ∉ L₁ := by
        intro d hd hmem
        have hd_cur : d ∣ cur := (mem_divsOf hcur).mp (htA ▸ hd)
        rcases (hmem₁ _).mp hmem with h_in0 | ⟨d', hd', hEq⟩
        · have hd'_cur : d * q₂ ∣ cur := (mem_divsOf hcur).mp h_in0
          have := eq_of_mul_eq_of_coprime hcop_m hd_cur hd'_cur ⟨q₁, by rw [hm_prod, mul_comm]⟩
            (one_dvd m) (by ring)
          omega
        · have hd'_cur : d' ∣ cur := (mem_divsOf hcur).mp (htA ▸ hd')
          have := eq_of_mul_eq_of_coprime hcop_m hd_cur hd'_cur ⟨q₁, by rw [hm_prod, mul_comm]⟩
            ⟨q₂, hm_prod⟩ hEq.symm
          omega
      rcases insertScale_spec (k := q₂) (u₀ := q₁) (tA := tA) (L := L₁)
          hq₂_p.pos (htA ▸ divsOf_pairwise cur) hsort₁ hpos₁ hq₁_in₁ hq₁_lt_q₂ hdisj₂ with
        ⟨hsort₂, hpos₂, hq₂_in₂, hmem₂, hphi₂⟩
      let L₂ := insertList ((1 :: tA).map (· * q₂)) L₁
      have hprod_dvd_m : q₁ * q₂ ∣ m := ⟨1, by rw [hm_prod, mul_one]⟩
      have hdisj₃ : ∀ d ∈ (1 :: tA : List ℕ), d * (q₁ * q₂) ∉ L₂ := by
        intro d hd hmem
        have hd_cur : d ∣ cur := (mem_divsOf hcur).mp (htA ▸ hd)
        have hq1_ge2 : 2 ≤ q₁ := hq₁_p.two_le
        have hq2_ge2 : 2 ≤ q₂ := hq₂_p.two_le
        rcases (hmem₂ _).mp hmem with h_in1 | ⟨d', hd', hEq⟩
        · rcases (hmem₁ _).mp h_in1 with h_in0 | ⟨d', hd', hEq⟩
          · have hd'_cur : d * (q₁ * q₂) ∣ cur := (mem_divsOf hcur).mp h_in0
            have hcontra := eq_of_mul_eq_of_coprime hcop_m hd_cur hd'_cur hprod_dvd_m
              (one_dvd m) (by ring)
            nlinarith only [hcontra, hq1_ge2, hq2_ge2]
          · have hd'_cur : d' ∣ cur := (mem_divsOf hcur).mp (htA ▸ hd')
            have hcontra := eq_of_mul_eq_of_coprime hcop_m hd_cur hd'_cur hprod_dvd_m
              ⟨q₂, hm_prod⟩ hEq.symm
            nlinarith only [hcontra, hq1_ge2, hq2_ge2]
        · have hd'_cur : d' ∣ cur := (mem_divsOf hcur).mp (htA ▸ hd')
          have hcontra := eq_of_mul_eq_of_coprime hcop_m hd_cur hd'_cur hprod_dvd_m
            ⟨q₁, by rw [hm_prod, mul_comm]⟩ hEq.symm
          nlinarith only [hcontra, hq1_ge2, hq2_ge2]
      have hq₂_lt_prod : q₂ < q₁ * q₂ := by
        have hq1_ge2 : 2 ≤ q₁ := hq₁_p.two_le
        have hq2_ge2 : 2 ≤ q₂ := hq₂_p.two_le
        nlinarith only [hq1_ge2, hq2_ge2]
      rcases insertScale_spec (k := q₁ * q₂) (u₀ := q₂) (tA := tA) (L := L₂)
          (Nat.mul_pos hq₁_p.pos hq₂_p.pos) (htA ▸ divsOf_pairwise cur)
          hsort₂ hpos₂ hq₂_in₂ hq₂_lt_prod hdisj₃ with
        ⟨hsort₃, _, _, hmem₃, hphi₃⟩
      let L₃ := insertList ((1 :: tA).map (· * (q₁ * q₂))) L₂
      have hdivs_eq : divsOf (cur * m) = L₃ := by
        refine divsOf_eq_of_pairwise_mem (by nlinarith) hsort₃ ?_
        intro w
        rw [hmem₃, hmem₂, hmem₁, ← htA, mem_divsOf hcur]
        constructor
        · rintro (((hw | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩)
          · exact dvd_mul_of_dvd_left hw m
          · exact hm_prod ▸ mul_dvd_mul ((mem_divsOf hcur).mp hd) ⟨q₂, rfl⟩
          · exact hm_prod ▸ mul_dvd_mul ((mem_divsOf hcur).mp hd) ⟨q₁, mul_comm _ _⟩
          · exact hm_prod ▸ mul_dvd_mul ((mem_divsOf hcur).mp hd) (dvd_refl _)
        · intro hw
          rw [hm_prod] at hw
          rcases Nat.dvd_mul.mp hw with ⟨d₁, d₂, hd₁, hd₂, rfl⟩
          rcases Nat.dvd_mul.mp hd₂ with ⟨y₁, y₂, hy₁, hy₂, rfl⟩
          rcases (Nat.dvd_prime hq₁_p).mp hy₁ with rfl | rfl <;>
            rcases (Nat.dvd_prime hq₂_p).mp hy₂ with rfl | rfl
          · rw [one_mul, mul_one]; exact Or.inl (Or.inl (Or.inl hd₁))
          · rw [one_mul]; exact Or.inl (Or.inr ⟨d₁, (mem_divsOf hcur).mpr hd₁, rfl⟩)
          · rw [mul_one]; exact Or.inl (Or.inl (Or.inr ⟨d₁, (mem_divsOf hcur).mpr hd₁, rfl⟩))
          · exact Or.inr ⟨d₁, (mem_divsOf hcur).mpr hd₁, rfl⟩
      have hphiA : phi (1 :: tA) = phi (divsOf cur) := by rw [htA]
      rw [hdivs_eq]
      rw [hphiA] at hphi₁ hphi₂ hphi₃
      have hpq₁_q : (p : ℚ) ≤ (q₁ : ℚ) := by exact_mod_cast hpq₁
      have hq₂_ge_p2 : (p : ℚ) + 2 ≤ (q₂ : ℚ) := by
        have : p + 2 ≤ q₂ := by omega
        exact_mod_cast this
      have hp_q : (11 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp11
      have hlast_q : (0 : ℚ) < (lastBelow p (divsOf cur) 1 : ℚ) := by exact_mod_cast hlast_pos
      have h_last_term : (1 : ℚ) / ((lastBelow p (divsOf cur) 1 : ℚ) * (q₁ : ℚ)) ≤
          (1 : ℚ) / ((lastBelow p (divsOf cur) 1 : ℚ) * (p : ℚ)) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact mul_le_mul_of_nonneg_left hpq₁_q (le_of_lt hlast_q)
      have h_h1 : (1 : ℚ) / ((q₁ : ℚ) * (q₂ : ℚ)) ≤ (1 : ℚ) / ((p : ℚ) ^ 2) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith only [hp_q, hpq₁_q, hq₂_ge_p2]
      have h_h2 : (1 : ℚ) / ((q₂ : ℚ) * ((q₁ * q₂ : ℕ) : ℚ)) ≤ (1 : ℚ) / ((p : ℚ) ^ 2) := by
        apply one_div_le_one_div_of_le (by positivity)
        push_cast
        have hq₁₂_ge : (p : ℚ) ^ 2 ≤ (q₁ : ℚ) * (q₂ : ℚ) := by
          nlinarith only [hp_q, hpq₁_q, hq₂_ge_p2]
        nlinarith only [hp_q, hq₂_ge_p2, hq₁₂_ge]
      have h_m1 : (1 : ℚ) / ((q₁ : ℚ) ^ 2) ≤ (1 : ℚ) / ((p : ℚ) ^ 2) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith only [hp_q, hpq₁_q]
      have h_m2 : (1 : ℚ) / ((q₂ : ℚ) ^ 2) ≤ (1 : ℚ) / (((p : ℚ) + 2) ^ 2) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith only [hp_q, hq₂_ge_p2]
      have h_m3 : (1 : ℚ) / (((q₁ * q₂ : ℕ) : ℚ) ^ 2) ≤ (1 : ℚ) / ((p : ℚ) ^ 4) := by
        apply one_div_le_one_div_of_le (by positivity)
        push_cast
        have hpow4 : ((q₁ : ℚ) * (q₂ : ℚ)) ^ 2 = ((q₁ : ℚ) * (q₂ : ℚ)) * ((q₁ : ℚ) * (q₂ : ℚ)) := by
          ring
        have hp4_eq : (p : ℚ) ^ 4 = ((p : ℚ) ^ 2) * ((p : ℚ) ^ 2) := by ring
        rw [hpow4, hp4_eq]
        have hprod_ge : (p : ℚ) ^ 2 ≤ (q₁ : ℚ) * (q₂ : ℚ) := by
          nlinarith only [hp_q, hpq₁_q, hq₂_ge_p2]
        have hp2_nn : (0 : ℚ) ≤ (p : ℚ) ^ 2 := by positivity
        nlinarith only [hprod_ge, hp2_nn]
      have h_sum_p : (1 : ℚ) / (((p : ℚ) + 2) ^ 2) + (1 : ℚ) / ((p : ℚ) ^ 4) ≤
          (1 : ℚ) / ((p : ℚ) ^ 2) :=
        inv_add_two_sq_add_inv_pow_four_le hp11
      have h_mult_tot :
          (1 : ℚ) / ((q₁ : ℚ) ^ 2) + (1 : ℚ) / ((q₂ : ℚ) ^ 2) +
            (1 : ℚ) / (((q₁ * q₂ : ℕ) : ℚ) ^ 2) ≤ (2 : ℚ) / ((p : ℚ) ^ 2) := by
        have : (1 : ℚ) / ((p : ℚ) ^ 2) + (1 : ℚ) / ((p : ℚ) ^ 2) = (2 : ℚ) / ((p : ℚ) ^ 2) := by
          ring
        linarith
      have hphi_nn : 0 ≤ phi (divsOf cur) := phi_nonneg _
      have h_mult_phi := mul_le_mul_of_nonneg_right h_mult_tot hphi_nn
      have hfold_L₁ : phi (insertList ((1 :: tA).map (· * q₁)) (divsOf cur)) = phi L₁ := rfl
      have hfold_L₂ : phi (insertList ((1 :: tA).map (· * q₂)) L₁) = phi L₂ := rfl
      have hfold_L₃ : phi (insertList ((1 :: tA).map (· * (q₁ * q₂))) L₂) = phi L₃ := rfl
      rw [hfold_L₁] at hphi₁
      rw [hfold_L₂] at hphi₂
      rw [hfold_L₃] at hphi₃
      have hexp1 :
          (1 + (2 : ℚ) / ((p : ℚ) ^ 2)) * phi (divsOf cur) =
          phi (divsOf cur) + ((2 : ℚ) / ((p : ℚ) ^ 2)) * phi (divsOf cur) := by
        ring
      have hexp2 :
          ((1 : ℚ) / ((q₁ : ℚ) ^ 2) + (1 : ℚ) / ((q₂ : ℚ) ^ 2) +
            (1 : ℚ) / (((q₁ * q₂ : ℕ) : ℚ) ^ 2)) * phi (divsOf cur) =
          ((1 : ℚ) / ((q₁ : ℚ) ^ 2)) * phi (divsOf cur) +
            ((1 : ℚ) / ((q₂ : ℚ) ^ 2)) * phi (divsOf cur) +
            ((1 : ℚ) / (((q₁ * q₂ : ℕ) : ℚ) ^ 2)) * phi (divsOf cur) := by
        ring
      have hexp_h :
          (1 : ℚ) / ((p : ℚ) ^ 2) + (1 : ℚ) / ((p : ℚ) ^ 2) = (2 : ℚ) / ((p : ℚ) ^ 2) := by
        ring
      linarith

private lemma boundC_sound {cur m p : ℕ}
    (hcur : 0 < cur) (hm : 2 ≤ m) (hxm : cur * m < B_val)
    (hcur_below : ∀ r, r.Prime → r ∣ cur → r < p)
    (hp11 : 11 ≤ p)
    (hm_rough : ∀ q, q.Prime → q ∣ m → p ≤ q)
    (hB_p3 : Nat.ble B_val (cur * (p * p) * p) = true)
    (hble : Nat.ble
      (9 * (p * p + 2) * lastBelow p (divsOf cur) 1 * consecProdSum (divsOf cur) +
        9 * (p + 2 * lastBelow p (divsOf cur) 1) * (cur * cur))
      ((p * p) * lastBelow p (divsOf cur) 1 * (cur * cur)) = true) :
    a (cur * m) ≠ 8 := by
  have hp3_ge : B_val ≤ cur * (p * p) * p := Nat.ble_eq.mp hB_p3
  have hm_lt_p3 : m < p * p * p := by
    by_contra hge
    have : cur * (p * p) * p ≤ cur * m := by
      calc cur * (p * p) * p = cur * (p * p * p) := by ring
        _ ≤ cur * m := Nat.mul_le_mul_left cur (by omega)
    omega
  have hphi_ub := phi_divsOf_mul_BelowCube_le hcur hm hm_lt_p3 hcur_below hp11 hm_rough
  rcases lastBelow_divsOf_mem_lt hcur (by omega : 1 < p) with ⟨_, _, hlast_pos⟩
  have hnat_ineq :
      9 * (p * p + 2) * lastBelow p (divsOf cur) 1 * consecProdSum (divsOf cur) +
        9 * (p + 2 * lastBelow p (divsOf cur) 1) * (cur * cur) ≤
      (p * p) * lastBelow p (divsOf cur) 1 * (cur * cur) :=
    Nat.ble_eq.mp hble
  have hq_ineq :
      9 * ((p : ℚ) ^ 2 + 2) * (lastBelow p (divsOf cur) 1 : ℚ) *
          (consecProdSum (divsOf cur) : ℚ) +
        9 * ((p : ℚ) + 2 * (lastBelow p (divsOf cur) 1 : ℚ)) * ((cur : ℚ) ^ 2) ≤
      ((p : ℚ) ^ 2) * (lastBelow p (divsOf cur) 1 : ℚ) * ((cur : ℚ) ^ 2) := by
    have hcast :
        ((9 * (p * p + 2) * lastBelow p (divsOf cur) 1 * consecProdSum (divsOf cur) +
          9 * (p + 2 * lastBelow p (divsOf cur) 1) * (cur * cur) : ℕ) : ℚ) ≤
        (((p * p) * lastBelow p (divsOf cur) 1 * (cur * cur) : ℕ) : ℚ) := by
      exact_mod_cast hnat_ineq
    push_cast at hcast
    linarith
  rw [consecProdSum_divsOf_eq hcur] at hq_ineq
  have hp_q : (0 : ℚ) < (p : ℚ) := by positivity
  have hlast_q : (0 : ℚ) < (lastBelow p (divsOf cur) 1 : ℚ) := by exact_mod_cast hlast_pos
  have hcur2_q : (0 : ℚ) < (cur : ℚ) ^ 2 := by positivity
  have hdenom_pos :
      (0 : ℚ) < 9 * ((p : ℚ) ^ 2) * (lastBelow p (divsOf cur) 1 : ℚ) * ((cur : ℚ) ^ 2) := by
    positivity
  have hmul_ub :
      (9 * ((p : ℚ) ^ 2) * (lastBelow p (divsOf cur) 1 : ℚ) * ((cur : ℚ) ^ 2)) *
        ((1 + (2 : ℚ) / ((p : ℚ) ^ 2)) * phi (divsOf cur) +
          (1 : ℚ) / ((lastBelow p (divsOf cur) 1 : ℚ) * (p : ℚ)) +
          (2 : ℚ) / ((p : ℚ) ^ 2)) =
      9 * ((p : ℚ) ^ 2 + 2) * (lastBelow p (divsOf cur) 1 : ℚ) *
          (((cur : ℚ) ^ 2) * phi (divsOf cur)) +
        9 * ((p : ℚ) + 2 * (lastBelow p (divsOf cur) 1 : ℚ)) * ((cur : ℚ) ^ 2) := by
    field_simp
    ring
  have hphi_ninth : phi (divsOf (cur * m)) ≤ (1 : ℚ) / 9 := by
    have h1 :
        (9 * ((p : ℚ) ^ 2) * (lastBelow p (divsOf cur) 1 : ℚ) * ((cur : ℚ) ^ 2)) *
          phi (divsOf (cur * m)) ≤
        ((p : ℚ) ^ 2) * (lastBelow p (divsOf cur) 1 : ℚ) * ((cur : ℚ) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hphi_ub (le_of_lt hdenom_pos)
      linarith
    have h2 :
        ((p : ℚ) ^ 2) * (lastBelow p (divsOf cur) 1 : ℚ) * ((cur : ℚ) ^ 2) =
        (9 * ((p : ℚ) ^ 2) * (lastBelow p (divsOf cur) 1 : ℚ) * ((cur : ℚ) ^ 2)) *
          ((1 : ℚ) / 9) := by
      ring
    rw [h2] at h1
    exact le_of_mul_le_mul_left h1 hdenom_pos
  exact ne_eight_of_phi_le_ninth (by nlinarith) hphi_ninth

/-! ### Pure-Bool branch-and-bound reflection certificate over `primes21` -/

private def primes21 : List ℕ :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private def prunedABC (cur c2 p sCur : ℕ) (divs : List ℕ) : Bool :=
  let last := lastBelow p divs 1
  let p2 := p * p
  Nat.ble (18 * p * last * sCur + 9 * c2 * (2 + last)) (2 * p * last * c2) ||
  (Nat.ble B_val (cur * p2) &&
   Nat.ble (9 * (p2 + 1) * last * sCur + 9 * p * c2) (p2 * last * c2)) ||
  (Nat.ble B_val (cur * p2 * p) &&
   Nat.ble (9 * (p2 + 2) * last * sCur + 9 * (p + 2 * last) * c2) (p2 * last * c2))

private def branchPowers (onNode : ℕ → List ℕ → Bool) (p : ℕ) (baseDivs : List ℕ) :
    ℕ → ℕ → List ℕ → ℕ → Bool
  | _, _, _, 0 => false
  | pk, curE, accDivs, pfuel' + 1 =>
    match Nat.ble B_val curE with
    | true => true
    | false =>
      let nd := mergeSorted accDivs (scaleList pk baseDivs)
      onNode curE nd && branchPowers onNode p baseDivs (pk * p) (curE * p) nd pfuel'

private def checkLoopABC : List ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | [], _, _, _, _ => false
  | p :: rest, cur, c2, sCur, divs =>
    match Nat.ble B_val (cur * p) with
    | true => true
    | false =>
      match prunedABC cur c2 p sCur divs with
      | true => true
      | false =>
        let onChild (curE : ℕ) (nd : List ℕ) : Bool :=
          let sE := consecProdSum nd
          let c2E := curE * curE
          Bool.not (Nat.ble (8 * sE) c2E && Nat.ble (c2E + 1) (9 * sE)) &&
            checkLoopABC rest curE c2E sE nd
        branchPowers onChild p divs p (cur * p) divs 12 && checkLoopABC rest cur c2 sCur divs

private def IsPrimeChain : List ℕ → Prop
  | [] => True
  | [p] => 11 ≤ p ∧ p.Prime
  | p :: q :: rest =>
    11 ≤ p ∧ p.Prime ∧ p < q ∧ (∀ k ∈ List.range q, p < k → ¬ k.Prime) ∧
      IsPrimeChain (q :: rest)

private def isPrimeChainBool : List ℕ → Bool
  | [] => true
  | [p] => decide (11 ≤ p ∧ p.Prime)
  | p :: q :: rest =>
    decide (11 ≤ p ∧ p.Prime ∧ p < q ∧ (∀ k ∈ List.range q, p < k → ¬ k.Prime)) &&
      isPrimeChainBool (q :: rest)

private lemma isPrimeChainBool_sound :
    ∀ L : List ℕ, isPrimeChainBool L = true → IsPrimeChain L
  | [], _ => trivial
  | [p], h => by
    dsimp only [IsPrimeChain]
    exact of_decide_eq_true h
  | p :: q :: rest, h => by
    simp only [isPrimeChainBool, Bool.and_eq_true] at h
    rcases of_decide_eq_true h.1 with ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, h4, isPrimeChainBool_sound (q :: rest) h.2⟩

private lemma primes21_chain : IsPrimeChain primes21 :=
  isPrimeChainBool_sound primes21 (by decide +kernel)

private lemma extract_prime_pow {p : ℕ} (hp : p.Prime) :
    ∀ (m : ℕ), 0 < m → p ∣ m → ∃ e m', 1 ≤ e ∧ 0 < m' ∧ m = p ^ e * m' ∧ ¬ p ∣ m' := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hpm
    rcases hpm with ⟨m₁, rfl⟩
    have hm₁_pos : 0 < m₁ := by
      by_contra h0
      have hz0 : m₁ = 0 := by omega
      rw [hz0, mul_zero] at hm
      omega
    have hm₁_lt : m₁ < p * m₁ := by
      have := hp.two_le; nlinarith
    by_cases hpm₁ : p ∣ m₁
    · rcases ih m₁ hm₁_lt hm₁_pos hpm₁ with ⟨e₁, m', he₁, hm'_pos, rfl, hndvd⟩
      exact ⟨e₁ + 1, m', by omega, hm'_pos, by ring, hndvd⟩
    · exact ⟨1, m₁, le_rfl, hm₁_pos, by ring, hpm₁⟩

private lemma branchPowers_sound {onNode : ℕ → List ℕ → Bool} {cur p : ℕ}
    (hcur : 0 < cur) (hp : p.Prime) (hndvd : ¬ p ∣ cur) :
    ∀ (pfuel j k : ℕ),
      k < pfuel →
      cur * p ^ (j + 1 + k) < B_val →
      branchPowers onNode p (divsOf cur) (p ^ (j + 1)) (cur * p ^ (j + 1))
        (divsOf (cur * p ^ j)) pfuel = true →
      onNode (cur * p ^ (j + 1 + k)) (divsOf (cur * p ^ (j + 1 + k))) = true
  | 0, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | pfuel' + 1, j, k, hk, hltB, hbp => by
    have hle_pow : cur * p ^ (j + 1) ≤ cur * p ^ (j + 1 + k) :=
      Nat.mul_le_mul_left cur (Nat.pow_le_pow_right hp.pos (by omega))
    have hble_false : Nat.ble B_val (cur * p ^ (j + 1)) = false :=
      Bool.eq_false_iff.mpr (fun h => absurd (Nat.ble_eq.mp h) (by omega))
    rw [branchPowers, hble_false] at hbp
    simp only [Bool.and_eq_true] at hbp
    have hnd : mergeSorted (divsOf (cur * p ^ j)) (scaleList (p ^ (j + 1)) (divsOf cur)) =
        divsOf (cur * p ^ (j + 1)) :=
      divsOf_mul_prime_pow_step hcur hp hndvd rfl rfl
    rw [hnd] at hbp
    cases k with
    | zero => simpa using hbp.1
    | succ k' =>
      have hpk_eq : p ^ (j + 1) * p = p ^ (j + 2) := by ring
      have hcurE_eq : cur * p ^ (j + 1) * p = cur * p ^ (j + 2) := by ring
      rw [hpk_eq, hcurE_eq] at hbp
      have heq_idx : j + 1 + (k' + 1) = (j + 1) + 1 + k' := by omega
      rw [heq_idx] at hltB ⊢
      exact branchPowers_sound hcur hp hndvd pfuel' (j + 1) k' (by omega) hltB hbp.2

private lemma checkLoopABC_sound :
    ∀ (ps : List ℕ) (cur : ℕ),
      IsPrimeChain ps →
      0 < cur →
      ¬ 2 ∣ cur →
      (∀ p₀, ps.head? = some p₀ → ∀ r, r.Prime → r ∣ cur → r < p₀) →
      checkLoopABC ps cur (cur * cur) (consecProdSum (divsOf cur)) (divsOf cur) = true →
      ∀ (m : ℕ),
        2 ≤ m →
        cur * m < B_val →
        (∀ p₀, ps.head? = some p₀ → ∀ q, q.Prime → q ∣ m → p₀ ≤ q) →
        a (cur * m) ≠ 8
  | [], _, _, _, _, _, hchk, _, _, _, _ => by simp [checkLoopABC] at hchk
  | p :: rest, cur, hchain, hcur, hcur_odd, hcur_below_h, hchk, m, hm, hxm, hm_rough_h => by
    have hp_info : 11 ≤ p ∧ p.Prime := by
      cases rest with
      | nil => exact hchain
      | cons q rs => exact ⟨hchain.1, hchain.2.1⟩
    have hp11 : 11 ≤ p := hp_info.1
    have hp : p.Prime := hp_info.2
    have hcur_below : ∀ r, r.Prime → r ∣ cur → r < p := hcur_below_h p rfl
    have hm_rough : ∀ q, q.Prime → q ∣ m → p ≤ q := hm_rough_h p rfl
    have hq_min : p ≤ m.minFac := hm_rough m.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd m)
    have hp_le_m : p ≤ m := le_trans hq_min (Nat.le_of_dvd (by omega) (Nat.minFac_dvd m))
    rw [checkLoopABC] at hchk
    cases hble_B : Nat.ble B_val (cur * p)
    · rw [hble_B] at hchk
      cases hpr : prunedABC cur (cur * cur) p (consecProdSum (divsOf cur)) (divsOf cur)
      · rw [hpr] at hchk
        simp only [Bool.and_eq_true] at hchk
        rcases hchk with ⟨hbp, hrest_chk⟩
        have hrest_nonempty : ∃ q rs, rest = q :: rs := by
          cases rest with
          | nil => simp [checkLoopABC] at hrest_chk
          | cons q rs => exact ⟨q, rs, rfl⟩
        rcases hrest_nonempty with ⟨q_next, rs, hrest_eq⟩
        rw [hrest_eq] at hchain hbp hrest_chk
        rcases hchain with ⟨_, _, hpq_lt, hgap, hchain_rest⟩
        have hnext_prime : ∀ r, r.Prime → p < r → q_next ≤ r := by
          intro r hr hpr_lt
          by_contra hlt_q
          exact hgap r (List.mem_range.mpr (by omega)) hpr_lt hr
        by_cases hpm : p ∣ m
        · rcases extract_prime_pow hp m (by omega) hpm with ⟨e, m', he1, hm'_pos, rfl, hp_ndvd_m'⟩
          have he_le10 : e ≤ 10 := by
            by_contra hgt10
            have h11 : 11 ^ 11 ≤ p ^ e := by
              calc 11 ^ 11 ≤ p ^ 11 := Nat.pow_le_pow_left hp11 11
                _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos (by omega)
            have hB_lt : B_val < 11 ^ 11 := by decide
            have hle_xm : p ^ e ≤ cur * (p ^ e * m') := by
              calc p ^ e = 1 * (p ^ e * 1) := by ring
                _ ≤ cur * (p ^ e * m') :=
                  Nat.mul_le_mul hcur (Nat.mul_le_mul_left (p ^ e) hm'_pos)
            omega
          have hp_ndvd_cur : ¬ p ∣ cur := fun hpc => Nat.lt_irrefl p (hcur_below p hp hpc)
          have hbp_norm : branchPowers
              (fun curE nd =>
                let sE := consecProdSum nd
                let c2E := curE * curE
                Bool.not (Nat.ble (8 * sE) c2E && Nat.ble (c2E + 1) (9 * sE)) &&
                  checkLoopABC (q_next :: rs) curE c2E sE nd)
              p (divsOf cur) (p ^ (0 + 1)) (cur * p ^ (0 + 1))
              (divsOf (cur * p ^ 0)) 12 = true := by
            simpa [pow_zero, pow_one, mul_one] using hbp
          have hon := branchPowers_sound
            hcur hp hp_ndvd_cur 12 0 (e - 1) (by omega)
            (by
              have heq_e : 0 + 1 + (e - 1) = e := by omega
              rw [heq_e]
              exact lt_of_le_of_lt
                (Nat.mul_le_mul_left cur (Nat.le_mul_of_pos_right _ hm'_pos)) hxm)
            hbp_norm
          have heq_e : 0 + 1 + (e - 1) = e := by omega
          rw [heq_e] at hon
          simp only [Bool.and_eq_true] at hon
          rcases hon with ⟨hok_here, hchild_chk⟩
          by_cases hm'_one : m' = 1
          · subst hm'_one
            rw [mul_one]
            intro ha8
            have hpe_ge2 : 2 ≤ cur * p ^ e := by
              have : 11 ≤ p ^ e := by
                calc 11 ≤ p ^ 1 := by simpa using hp11
                  _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he1
              nlinarith
            have hb8 := a_eq_eight_bounds hpe_ge2 ha8
            have hb1 : Nat.ble (8 * consecProdSum (divsOf (cur * p ^ e)))
                ((cur * p ^ e) * (cur * p ^ e)) = true :=
              Nat.ble_eq.mpr (by simpa [sq] using hb8.1)
            have hb2 : Nat.ble ((cur * p ^ e) * (cur * p ^ e) + 1)
                (9 * consecProdSum (divsOf (cur * p ^ e))) = true :=
              Nat.ble_eq.mpr (by simpa [sq] using hb8.2)
            rw [hb1, hb2] at hok_here
            cases hok_here
          · have hm'_ge2 : 2 ≤ m' := by omega
            have hcurE_pos : 0 < cur * p ^ e := Nat.mul_pos hcur (pow_pos hp.pos e)
            have hcurE_odd : ¬ 2 ∣ cur * p ^ e := fun h2 => by
              rcases Nat.prime_two.dvd_mul.mp h2 with hc | hpe2
              · exact hcur_odd hc
              · have : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow hpe2
                rcases (Nat.dvd_prime hp).mp this with h1 | h2p <;> omega
            have hcurE_below : ∀ p₀, (q_next :: rs).head? = some p₀ →
                ∀ r, r.Prime → r ∣ cur * p ^ e → r < p₀ := by
              intro p₀ hp₀ r hr hrdvd
              injection hp₀ with hp₀_eq
              subst hp₀_eq
              rcases hr.dvd_mul.mp hrdvd with hrcur | hrpe
              · exact lt_trans (hcur_below r hr hrcur) hpq_lt
              · have hrp : r ∣ p := hr.dvd_of_dvd_pow hrpe
                rcases (Nat.dvd_prime hp).mp hrp with hr1 | hr_eq
                · exact absurd hr1 hr.ne_one
                · rw [hr_eq]; exact hpq_lt
            have hm'_rough : ∀ p₀, (q_next :: rs).head? = some p₀ →
                ∀ q, q.Prime → q ∣ m' → p₀ ≤ q := by
              intro p₀ hp₀ q hq hqm'
              injection hp₀ with hp₀_eq
              subst hp₀_eq
              have hpq : p ≤ q := hm_rough q hq (dvd_mul_of_dvd_right hqm' _)
              have hneq : p ≠ q := fun hEq => hp_ndvd_m' (hEq ▸ hqm')
              exact hnext_prime q hq (lt_of_le_of_ne hpq hneq)
            have hmul_assoc : cur * (p ^ e * m') = (cur * p ^ e) * m' := by ring
            rw [hmul_assoc] at hxm ⊢
            exact checkLoopABC_sound (q_next :: rs) (cur * p ^ e) hchain_rest
              hcurE_pos hcurE_odd hcurE_below hchild_chk m' hm'_ge2 hxm hm'_rough
        · -- Case ¬ p ∣ m
          have hcur_below' : ∀ p₀, (q_next :: rs).head? = some p₀ →
              ∀ r, r.Prime → r ∣ cur → r < p₀ := by
            intro p₀ hp₀ r hr hrcur
            injection hp₀ with hp₀_eq
            subst hp₀_eq
            exact lt_trans (hcur_below r hr hrcur) hpq_lt
          have hm_rough' : ∀ p₀, (q_next :: rs).head? = some p₀ →
              ∀ q, q.Prime → q ∣ m → p₀ ≤ q := by
            intro p₀ hp₀ q hq hqm
            injection hp₀ with hp₀_eq
            subst hp₀_eq
            have hpq : p ≤ q := hm_rough q hq hqm
            have hneq : p ≠ q := fun hEq => hpm (hEq ▸ hqm)
            exact hnext_prime q hq (lt_of_le_of_ne hpq hneq)
          exact checkLoopABC_sound (q_next :: rs) cur hchain_rest hcur hcur_odd
            hcur_below' hrest_chk m hm hxm hm_rough'
      · -- prunedABC = true: dispatch to Bound A, Bound B, or Bound C
        unfold prunedABC at hpr
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hpr
        rcases hpr with (hA | ⟨hBp2, hB⟩) | ⟨hBp3, hC⟩
        · exact boundA_sound hcur hm hcur_odd hp hp11 hm_rough hA
        · exact boundB_sound hcur hm hxm hcur_below hp11 hm_rough hBp2 hB
        · exact boundC_sound hcur hm hxm hcur_below hp11 hm_rough hBp3 hC
    · -- B_val ≤ cur * p contradicts cur * m < B_val since p ≤ m
      have hB_le : B_val ≤ cur * p := Nat.ble_eq.mp hble_B
      have : cur * p ≤ cur * m := Nat.mul_le_mul_left cur hp_le_m
      omega

private lemma checkLoopABC_cert :
    checkLoopABC primes21 1 1 0 [1] = true := by
  decide +kernel

/--
Let $p\#_i$ denote the $i$-th primorial (`Nat.kthPrimorial i`). For $n = 8$, the primorial ratios
$x = p\#_{12}/p\#_4, p\#_{13}/p\#_4, p\#_{14}/p\#_4, p\#_{15}/p\#_4, p\#_{16}/p\#_4, \dots$
satisfy $a(x) = 8$. Is $p\#_{12}/p\#_4 = 35336848261$ the least $x \ge 2$ such that $a(x) = 8$?

"For $n=8$, $x = p\#12/p\#4, p\#13/p\#4, p\#14/p\#4, p\#15/p\#4, p\#16/p\#4$, etc.
But is $p\#12/p\#4$ the least such $x$?"
- _Robert G. Wilson v_, Dec 18 2014

The answer is yes: $p\#_{12}/p\#_4 = 35336848261$ is the least $x \ge 2$ with $a(x) = 8$.
By divisor reversal ($d \mapsto x/d$) and sublist monotonicity of
$\Phi(L) = \sum_{i=1}^{|L|-1} 1/(u_i u_{i+1})$, any $x \ge 2$ divisible by $p \in \{2,3,5,7\}$
either equals $p$ (so $a(p) = p < 8$) or has $[1, p, x]$ as a divisor sublist, yielding
$s(x)/x^2 \ge 1/p + 1/(px) > 1/8$ and $a(x) \le 7$. The remaining $11$-rough integers
$2 \le x < 35336848261$ are ruled out by a $3256$-node pure-integer branch-and-bound certificate.
-/
theorem conjecture :
    IsLeast {x : ℕ | 2 ≤ x ∧ a x = 8}
      (kthPrimorial 12 / kthPrimorial (Nat.primeCounting' 8)) := by
  rw [primorial_ratio_eq]
  refine ⟨⟨by decide, a_B_val⟩, ?_⟩
  rintro x ⟨hx2, ha8⟩
  by_contra hlt_not
  have hlt : x < B_val := by omega
  have hcert : checkLoopABC primes21 1 (1 * 1) (consecProdSum (divsOf 1)) (divsOf 1) = true := by
    rw [divsOf_one]
    exact checkLoopABC_cert
  have hne := checkLoopABC_sound primes21 1 primes21_chain (by decide) (by decide)
    (fun _ _ r hr hr1 => absurd ((Nat.dvd_one.mp hr1) ▸ hr) Nat.not_prime_one)
    hcert x hx2 (by simpa using hlt)
    (fun p₀ hp₀ q hq hqx => by
      injection hp₀ with hp₀_eq
      subst hp₀_eq
      exact prime_ge_eleven_of_a_eq_eight hx2 ha8 hq hqx)
  exact hne (by simpa using ha8)

end OeisA251758Proof
