/-
Two complex structures of one tangent space of a four-manifold that induce the orientation.
-/
import Canon.Lemmas.NegativeDefiniteFilling.LoopSurgery.Positivity
import Mathlib.LinearAlgebra.Trace

/-!
# Two complex structures with the same orientation

Let `J` and `K` be complex structures of a tangent space of dimension four that induce the same
orientation.  When `J v` lies in the complex line of `v` for `K`, on the side of `K v`, then the sum
of the diagonal entries of `K J` is negative.

## Main results

* `FloerAnalysis.mul_trace_comp_neg`: the sign of the sum.
-/

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace FloerAnalysis

section Linear

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {J K : V →ₗ[ℝ] V}

/-- The sign of the sum in a basis of two complex lines. -/
theorem mul_trace_comp_neg_of_basis (hJ : ∀ v, J (J v) = -v) (f : Basis (Fin 4) ℝ V)
    (h0 : K (f 0) = f 1) (h1 : K (f 1) = -f 0) (h2 : K (f 2) = f 3) (h3 : K (f 3) = -f 2)
    {a c : ℝ} (h : J (f 0) = a • f 0 + c • f 1)
    (hd : f.det ![f 0, J (f 0), f 2, J (f 2)] ≠ 0 → 0 < f.det ![f 0, J (f 0), f 2, J (f 2)]) :
    c * LinearMap.trace ℝ V (K ∘ₗ J) < 0 := by
  have hs : ∀ v, ∃ r s m n : ℝ, v = r • f 0 + s • f 1 + m • f 2 + n • f 3 := fun v =>
    ⟨_, _, _, _, (f.sum_repr v).symm.trans (Fin.sum_univ_four _)⟩
  obtain ⟨p, q, u, w, hp⟩ := hs (J (f 1))
  obtain ⟨r, s, m, n, hr⟩ := hs (J (f 2))
  obtain ⟨r', s', m', n', hr'⟩ := hs (J (f 3))
  have e0 := hJ (f 0)
  have e2 := hJ (f 2)
  simp only [h, hr, hr', hp, map_add, map_smul] at e0 e2
  have c0 := congrArg (f.repr · 0) e0
  have c1 := congrArg (f.repr · 2) e0
  have c2 := congrArg (f.repr · 2) e2
  simp at c0 c1 c2
  have ht : LinearMap.trace ℝ V (K ∘ₗ J) = -c + p - n + m' := by
    rw [LinearMap.trace_eq_matrix_trace ℝ f, Matrix.trace]
    simp [Fin.sum_univ_four, LinearMap.toMatrix_apply, h, hr, hr', hp, h0, h1, h2, h3]
    ring
  have hc : c ≠ 0 := by
    rintro rfl
    nlinarith [mul_self_nonneg a]
  have hu : u = 0 := by simpa [hc] using c1
  have hdet : f.det ![f 0, J (f 0), f 2, J (f 2)] = c * n := by
    rw [h, hr, Basis.det_apply, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, Basis.toMatrix_apply, Fin.succAbove]
  rw [hu] at c2
  have hn : n ≠ 0 := by
    rintro rfl
    nlinarith [mul_self_nonneg m]
  have hcn : 0 < c * n := hdet ▸ hd (hdet ▸ mul_ne_zero hc hn)
  have h4 : c * m' * (n * n) = -(c * n * (1 + m * m)) := by linear_combination (c * n) * c2
  have h6 : 0 < c * n * (1 + m * m) := mul_pos hcn (by nlinarith [mul_self_nonneg m])
  have hm : c * m' < 0 := by
    by_contra! h5
    nlinarith [mul_nonneg h5 (mul_self_nonneg n)]
  rw [ht]
  nlinarith [mul_self_nonneg a, mul_self_nonneg c]

end Linear

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {x : X}
  {J K : TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}

/-- **Two complex structures with the same orientation.** -/
theorem mul_trace_comp_neg (hJ : ∀ v, J (J v) = -v) (hK : ∀ v, K (K v) = -v)
    (hJo : InducesOrientationAt oX x J) (hKo : InducesOrientationAt oX x K)
    {v : TangentSpace (𝓡∂ 4) x} (hv : v ≠ 0) {a c : ℝ} (h : J v = a • v + c • K v) :
    c * LinearMap.trace ℝ (TangentSpace (𝓡∂ 4) x) ↑(K.comp J) < 0 := by
  have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 4) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)))
  obtain ⟨f, rfl, h1, h3⟩ := exists_quadruple_basis_of_ne_zero
    (J := (K : TangentSpace (𝓡∂ 4) x →ₗ[ℝ] _)) finrank_euclideanSpace_fin hK hv
  refine mul_trace_comp_neg_of_basis hJ f h1.symm (by rw [h1]; exact hK _) h3.symm
    (by rw [h3]; exact hK _) (h.trans (by rw [h1]; rfl)) fun hd => ?_
  obtain ⟨hli, hsp⟩ := (Basis.is_basis_iff_det f).2 (isUnit_iff_ne_zero.2 hd)
  have hb := (hJo (Basis.mk hli hsp.ge) (by simp) (by simp)).trans (hKo f h1 h3).symm
  rw [eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_reindex] at hb
  refine hb.trans_eq (congrArg f.det (funext fun i => ?_))
  simp

end FloerAnalysis
