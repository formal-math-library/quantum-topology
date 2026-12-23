/-
Tests for the content sum of a Young diagram.
-/
import Canon.Combinatorics.Young.ContentSum
import Canon.Lemmas.Hecke.Seminormal.TorusBundle
import Canon.Lemmas.QuantumInvariant.TorusKnot.TypeAFormula
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Tests for the content sum

* small diagrams: cells to the right of the diagonal count positively, cells below it negatively;
* rows of every length, and the change of sign under transposition;
* every hook `(a | b)`, with the source's value `m (a - b) / 2`, `m = a + b + 1`;
* the source's formula `n_λ = ∑ λ_i ^ 2 + |λ| - 2 ∑ i λ_i` for twice the sum, in the row lengths,
  and its two diagrams with six cells and the same sum;
* the agreement with the content sum used for the full twist in the Hecke algebra.
-/

namespace YoungDiagram.ContentSumSanity

open Finset

/-- The content sums of small diagrams. -/
theorem contentSum_values :
    (⊥ : YoungDiagram).contentSum = 0 ∧ (ofRowLens [1] (by decide)).contentSum = 0 ∧
      (ofRowLens [3] (by decide)).contentSum = 3 ∧
      (ofRowLens [1, 1, 1] (by decide)).contentSum = -3 ∧
      (ofRowLens [2, 1] (by decide)).contentSum = 0 ∧
      (ofRowLens [3, 1] (by decide)).contentSum = 2 ∧
      (ofRowLens [2, 2, 1] (by decide)).contentSum = -2 := by
  decide

/-- Transposition changes the sign. -/
theorem contentSum_transpose (μ : YoungDiagram) : μ.transpose.contentSum = -μ.contentSum := by
  simp only [contentSum, ← sum_neg_distrib, neg_sub]
  exact sum_nbij' Prod.swap Prod.swap (fun c hc => mem_transpose.1 hc)
    (fun c hc => mem_transpose.2 (by simpa using hc)) (by simp) (by simp) (by simp)

/-- A row of `n` cells has twice the content sum `n (n - 1)`. -/
theorem two_mul_contentSum_row (n : ℕ) :
    2 * (ofRowLens [n] (List.Pairwise.sortedGE (List.pairwise_singleton _ _))).contentSum =
      (n : ℤ) * (n - 1) := by
  have hc : (ofRowLens [n] (List.Pairwise.sortedGE (List.pairwise_singleton _ _))).cells =
      ({0} : Finset ℕ) ×ˢ range n := by
    ext ⟨i, j⟩
    rcases i with _ | i <;> simp [mem_ofRowLens]
  rw [contentSum, hc, sum_product]
  simp only [sum_singleton, Nat.cast_zero, sub_zero]
  clear hc
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- The hooks `(3 | 1)` and `(1 | 3)` with five cells have `5` and `-5`, as `m (a - b) / 2` says,
and the square of four cells has `0`. -/
theorem contentSum_hooks :
    (ofRowLens [4, 1] (by decide)).contentSum = 5 ∧
      (ofRowLens [2, 1, 1, 1] (by decide)).contentSum = -5 ∧
      (ofRowLens [2, 2] (by decide)).contentSum = 0 := by
  decide

/-- The same function as the one used for the scalar of the full twist. -/
theorem contentSum_eq_contentRep (μ : YoungDiagram) :
    μ.contentSum = HeckeAlgebraB.ContentRep.contentSum μ := rfl

/-- Twice the sum in the row lengths, the rows numbered from `0`: `∑ λ_i (λ_i - 1 - 2 i)`, which
is `∑ λ_i ^ 2 + |λ| - 2 ∑ i λ_i` for rows numbered from `1`. -/
theorem two_mul_contentSum_eq_sum_rowLen (μ : YoungDiagram) {N : ℕ} (hN : μ.colLen 0 ≤ N) :
    2 * μ.contentSum =
      ∑ i : Fin N, (μ.rowLen i : ℤ) * ((μ.rowLen i : ℤ) - 1 - 2 * (i : ℕ)) := by
  rw [contentSum_eq_contentRep]
  exact YoungDiagram.two_mul_contentSum μ hN

/-- The diagrams `(4, 1, 1)` and `(3, 3)` have the same sum `3`. -/
theorem contentSum_six :
    (ofRowLens [4, 1, 1] (by decide)).contentSum = 3 ∧
      (ofRowLens [3, 3] (by decide)).contentSum = 3 := by
  decide

/-- The hook `(a | b)`, with `m = a + b + 1` cells, has twice the sum `m (a - b)`. -/
theorem two_mul_contentSum_hook (a b : ℕ) :
    2 * (ofRowLens ((a + 1) :: List.replicate b 1) (List.Pairwise.sortedGE (List.pairwise_cons.2
        ⟨fun x hx => by rw [List.eq_of_mem_replicate hx]; omega,
          List.pairwise_replicate.2 (Or.inr le_rfl)⟩))).contentSum =
      ((a : ℤ) + b + 1) * (a - b) := by
  set μ := ofRowLens ((a + 1) :: List.replicate b 1) _
  have h0 : μ.rowLen 0 = a + 1 :=
    eq_of_forall_lt_iff fun j => by rw [← mem_iff_lt_rowLen]; simp [μ, mem_ofRowLens]
  have h1 : ∀ i < b, μ.rowLen (i + 1) = 1 := fun i hi =>
    eq_of_forall_lt_iff fun j => by rw [← mem_iff_lt_rowLen]; simp [μ, mem_ofRowLens, hi]
  have hN : μ.colLen 0 ≤ b + 1 := not_lt.1 fun h => by
    have := mem_iff_lt_colLen.2 h
    simp [μ, mem_ofRowLens] at this
  rw [two_mul_contentSum_eq_sum_rowLen μ hN, Fin.sum_univ_eq_sum_range (fun i =>
    (μ.rowLen i : ℤ) * ((μ.rowLen i : ℤ) - 1 - 2 * (i : ℕ))), sum_range_succ', h0,
    sum_congr rfl fun i hi => by rw [h1 i (mem_range.1 hi)]]
  have hs : ∀ n : ℕ, ∑ i ∈ range n, (((1 : ℕ) : ℤ) * (((1 : ℕ) : ℤ) - 1 - 2 * ((i + 1 : ℕ) : ℤ))) =
      -((n : ℤ) * (n + 1)) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [hs]
  push_cast
  ring

end YoungDiagram.ContentSumSanity
