/-
The extended Dynkin diagram of `E₆` as a principal graph in index four.
-/
import Canon.PrincipalGraph.Dynkin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The place of the base vertex in the extended diagram of `E₆`

In the source the extended diagrams are the possible principal graphs of index exactly `4`, and
the place of the base vertex in each of them is determined up to symmetry.  In the principal graph
of a subfactor the dimensions of the vertices form a positive eigenvector, whose eigenvalue is the
square root of the index, and the base vertex has the smallest dimension.  Both claims are proved
here for the diagram of `E₆`: every positive eigenvector has the eigenvalue `2`, and a vertex
where it is smallest is the base vertex up to an automorphism of the graph.

## Main results

* `Checks.AffineDynkinE6.eigenvalue_eq_two`: the index is `4`.
* `Checks.AffineDynkinE6.isomorphic_of_minimal`: the base vertex is determined up to symmetry.
-/

namespace Checks.AffineDynkinE6

open PointedGraph

/-- The conditions on an eigenvector, vertex by vertex. -/
theorem eigenvector_iff (f : Fin 7 → ℝ) (δ : ℝ) :
    (∀ v, ∑ w, (affineDynkinE6.adj v w : ℝ) * f w = δ * f v) ↔
      f 1 = δ * f 0 ∧ f 0 + f 2 = δ * f 1 ∧ f 1 + f 3 + f 5 = δ * f 2 ∧ f 2 + f 4 = δ * f 3 ∧
        f 3 = δ * f 4 ∧ f 2 + f 6 = δ * f 5 ∧ f 5 = δ * f 6 := by
  have h : ∀ v w : Fin 7, affineDynkinE6.adj v w =
      if (v.val, w.val) ∈ [(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3), (2, 5),
          (5, 2), (5, 6), (6, 5)] then 1 else 0 := by decide
  simp only [h, Fin.forall_fin_succ, Fin.sum_univ_succ]
  simp [add_assoc]

variable {f : Fin 7 → ℝ} {δ : ℝ}

/-- **The index is four**: the eigenvalue of a positive eigenvector is `2`, and the vector is a
multiple of the marks `1, 2, 3, 2, 1, 2, 1`. -/
theorem eigenvalue_eq_two (hf : ∀ v, 0 < f v)
    (h : ∀ v, ∑ w, (affineDynkinE6.adj v w : ℝ) * f w = δ * f v) :
    δ = 2 ∧ ∀ v, f v = ![1, 2, 3, 2, 1, 2, 1] v * f 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := (eigenvector_iff f δ).1 h
  have hδ : δ = 2 := by
    have hs : 0 < f 0 + 2 * f 1 + 3 * f 2 + 2 * f 3 + f 4 + 2 * f 5 + f 6 := by
      linarith [hf 0, hf 1, hf 2, hf 3, hf 4, hf 5, hf 6]
    refine mul_right_cancel₀ hs.ne' ?_
    linear_combination -h0 - 2 * h1 - 3 * h2 - 2 * h3 - h4 - 2 * h5 - h6
  subst hδ
  refine ⟨rfl, fun v => ?_⟩
  fin_cases v <;> simp <;> linarith

/-- **The base vertex is determined up to symmetry**: the vertices at which a positive eigenvector
is smallest, where the dimension of a principal graph is `1`, are the three ends, and with each of
them as the base vertex the pointed graph is the same. -/
theorem isomorphic_of_minimal (hf : ∀ v, 0 < f v)
    (h : ∀ v, ∑ w, (affineDynkinE6.adj v w : ℝ) * f w = δ * f v) {b : Fin 7}
    (hb : ∀ v, f b ≤ f v) :
    (b = 0 ∨ b = 4 ∨ b = 6) ∧ affineDynkinE6.Isomorphic { affineDynkinE6 with base := b } := by
  have hv := (eigenvalue_eq_two hf h).2
  have hb' : b = 0 ∨ b = 4 ∨ b = 6 := by
    have h1 := hb 0
    rw [hv b] at h1
    have h0 := hf 0
    fin_cases b <;> simp at h1 ⊢ <;> linarith
  refine ⟨hb', ?_⟩
  rcases hb' with rfl | rfl | rfl
  · exact ⟨Equiv.refl _, by decide, by decide⟩
  · exact ⟨(Equiv.swap 0 4).trans (Equiv.swap 1 3), by decide, by decide⟩
  · exact ⟨(Equiv.swap 0 6).trans (Equiv.swap 1 5), by decide, by decide⟩

end Checks.AffineDynkinE6
