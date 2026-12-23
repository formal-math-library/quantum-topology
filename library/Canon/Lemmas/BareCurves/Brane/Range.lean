/-
The points of the zero section and of the shifted conormal of a knot.
-/
import Canon.Lemmas.BareCurves.Brane.DiscPoint
import Canon.Lemmas.BareCurves.Brane.Ring

/-!
# The points of the threefold

The threefold consists of the points of the zero section and of the shifted conormal of the knot.

## Main results

* `BareCurves.IsConormalFrame.eq_of_inner_eq`: covectors with equal values on the frame of the knot.
* `BareCurves.mem_range_phaseBrane`: the points of the threefold.
-/

open KnotContact Set
open scoped RealInnerProductSpace

noncomputable section

namespace BareCurves

variable {K : SpaceKnot} {b g : ℝ → ℝ} {N N' : ℝ → Space} (h : IsConormalFrame K b g N N')
include h

/-- Covectors with equal values on the direction and on the frame of the knot are equal. -/
theorem IsConormalFrame.eq_of_inner_eq (t : ℝ) {v w : Space} (hv : ⟪v, N t⟫ = ⟪w, N t⟫)
    (hv' : ⟪v, N' t⟫ = ⟪w, N' t⟫) (h0 : ⟪v, deriv (K 0) t⟫ = ⟪w, deriv (K 0) t⟫) : v = w := by
  have h1 := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.is_basis_iff_det).2
    (isUnit_iff_ne_zero.2 (h.det_neg t).ne)
  refine ext_inner_right ℝ (DFunLike.congr_fun (LinearMap.ext_on (f := (innerSL ℝ v).toLinearMap)
    (g := (innerSL ℝ w).toLinearMap) h1.2 ?_))
  rintro _ ⟨k, rfl⟩
  fin_cases k
  exacts [h0, hv, hv']

/-- **The points of the threefold.** -/
theorem mem_range_phaseBrane {q : Phase} :
    q ∈ range (phaseBrane K b g N N') ↔ q.2 = 0 ∨ q ∈ knotConormal K b := by
  have h0 (t : ℝ) : ⟪deriv (K 0) t, N t⟫ = 0 ∧ ⟪deriv (K 0) t, N' t⟫ = 0 := by
    rw [real_inner_comm, (h.inner_deriv t).1, real_inner_comm, (h.inner_deriv t).2]
    exact ⟨rfl, rfl⟩
  constructor
  · rintro ⟨m, rfl⟩
    by_cases h1 : phasePart m.1 = 0
    · exact .inl (congrArg Prod.snd (if_pos h1 : phaseBrane K b g N N' m = _))
    · rw [← ringPoint_torusCoord 0 h1, phaseBrane_ringPoint h, conormalPoint_zero h]
      refine .inr ⟨_, rfl, ?_⟩
      have h2 := norm_ne_zero_iff.2 (K.deriv_ne_zero 0 (SkeinCount.torusCoord 0 m.1).1)
      simp [inner_add_left, real_inner_smul_left, h.inner_deriv, h2]
  · rintro (h1 | ⟨t, h1, h2⟩)
    · have h2 := norm_shadow_discInverse_lt q.1
      exact ⟨⟨discInverse q.1, mem_thickening_phaseRegion.2 (.inl h2)⟩,
        (if_pos (if_pos (h2.trans (by norm_num)))).trans
          (Prod.ext (discPoint_discInverse _) h1.symm)⟩
    · have h3 := norm_ne_zero_iff.2 (K.deriv_ne_zero 0 t)
      have h4 : ⟪N t, N' t⟫ = 0 := (h.orthonormal t).2 (i := 0) (j := 1) (by simp)
      have h4' : ⟪N' t, N t⟫ = 0 := (h.orthonormal t).2 (i := 1) (j := 0) (by simp)
      have h5 : ‖N t‖ = 1 ∧ ‖N' t‖ = 1 := ⟨(h.orthonormal t).1 0, (h.orthonormal t).1 1⟩
      refine ⟨ringPoint (t, ⟨⟪q.2, N t⟫ / g t, ⟪q.2, N' t⟫ / g t⟩), ?_⟩
      rw [phaseBrane_ringPoint h, conormalPoint_zero h]
      have h6 := (h.shift_pos t).2.ne'
      refine Prod.ext h1 (h.eq_of_inner_eq t ?_ ?_ ?_)
      · simp [inner_add_left, real_inner_smul_left, h0, h4', h5, mul_div_cancel₀ _ h6]
      · simp [inner_add_left, real_inner_smul_left, h0, h4, h5, mul_div_cancel₀ _ h6]
      · simp [inner_add_left, real_inner_smul_left, h.inner_deriv, h2, h3]

end BareCurves
