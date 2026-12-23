/-
The extended Dynkin diagram of `E₈` as a principal graph in index four.
-/
import Canon.PrincipalGraph.Dynkin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The place of the base vertex in the extended diagram of `E₈`

The extended diagrams are the principal graphs of index exactly `4`, each with a base vertex whose
place can be worked out.  The dimensions of the vertices of a principal graph form a positive
eigenvector, whose eigenvalue is the square root of the index, and the base vertex has the smallest
one.  For the diagram of `E₈` every positive eigenvector has the eigenvalue `2`, so the index is
`4`, and it is smallest at one vertex alone, which is the base vertex of the definition.

## Main results

* `Checks.AffineDynkinE8.eigenvalue_eq_two`: the index is `4`.
* `Checks.AffineDynkinE8.minimal_iff`: the place of the base vertex.
-/

namespace Checks.AffineDynkinE8

open PointedGraph

/-- The conditions on an eigenvector, vertex by vertex. -/
theorem eigenvector_iff (f : Fin 9 → ℝ) (δ : ℝ) :
    (∀ v, ∑ w, (affineDynkinE8.adj v w : ℝ) * f w = δ * f v) ↔
      f 1 = δ * f 0 ∧ f 0 + f 2 = δ * f 1 ∧ f 1 + f 3 = δ * f 2 ∧ f 2 + f 4 = δ * f 3 ∧
        f 3 + f 5 = δ * f 4 ∧ f 4 + f 6 + f 8 = δ * f 5 ∧ f 5 + f 7 = δ * f 6 ∧ f 6 = δ * f 7 ∧
          f 5 = δ * f 8 := by
  have h : ∀ v w : Fin 9, affineDynkinE8.adj v w =
      if (v.val, w.val) ∈ [(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3), (4, 5),
          (5, 4), (5, 6), (6, 5), (6, 7), (7, 6), (5, 8), (8, 5)] then 1 else 0 := by decide
  simp only [h, Fin.forall_fin_succ, Fin.sum_univ_succ]
  simp [add_assoc]

variable {f : Fin 9 → ℝ} {δ : ℝ}

/-- **The index is four**: the eigenvalue of a positive eigenvector is `2`, and the vector is a
multiple of the marks `1, 2, 3, 4, 5, 6, 4, 2, 3`. -/
theorem eigenvalue_eq_two (hf : ∀ v, 0 < f v)
    (h : ∀ v, ∑ w, (affineDynkinE8.adj v w : ℝ) * f w = δ * f v) :
    δ = 2 ∧ ∀ v, f v = ![1, 2, 3, 4, 5, 6, 4, 2, 3] v * f 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := (eigenvector_iff f δ).1 h
  have hδ : δ = 2 := by
    have hs : 0 < f 0 + 2 * f 1 + 3 * f 2 + 4 * f 3 + 5 * f 4 + 6 * f 5 + 4 * f 6 + 2 * f 7 +
        3 * f 8 := by
      linarith [hf 0, hf 1, hf 2, hf 3, hf 4, hf 5, hf 6, hf 7, hf 8]
    refine mul_right_cancel₀ hs.ne' ?_
    linear_combination -h0 - 2 * h1 - 3 * h2 - 4 * h3 - 5 * h4 - 6 * h5 - 4 * h6 - 2 * h7 - 3 * h8
  subst hδ
  refine ⟨rfl, fun v => ?_⟩
  fin_cases v <;> simp <;> linarith

/-- **The place of the base vertex**: a positive eigenvector is smallest there and nowhere else. -/
theorem minimal_iff (hf : ∀ v, 0 < f v)
    (h : ∀ v, ∑ w, (affineDynkinE8.adj v w : ℝ) * f w = δ * f v) (b : Fin 9) :
    (∀ v, f b ≤ f v) ↔ b = affineDynkinE8.base := by
  have hv := (eigenvalue_eq_two hf h).2
  have h0 := hf 0
  have hbase : affineDynkinE8.base = 0 := by decide
  rw [hbase]
  constructor
  · intro hb
    have h1 := hb 0
    rw [hv b] at h1
    fin_cases b <;> simp at h1 ⊢ <;> linarith
  · rintro rfl v
    rw [hv v]
    fin_cases v <;> simp <;> linarith

end Checks.AffineDynkinE8
