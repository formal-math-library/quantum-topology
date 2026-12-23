/-
Functions which are invariant under an action of the circle.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Rotation

/-!
# Invariant functions

Let the circle act on a Hilbert space by isometries.  At a point which is not fixed the smooth
invariant functions detect every direction but that of the circle.

## Main result

* `SemilinearFlow.IsCircleAction.exists_invariant`
-/

open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ} {J : H →L[ℝ] H}

/-- **Invariant functions detect all directions** but that of the circle. -/
theorem IsCircleAction.exists_invariant (hJ : IsCircleAction b lam J) {x v : H} (hx : J x ≠ 0)
    (hv : ∀ r : ℝ, v ≠ r • J x) :
    ∃ f : H → ℝ, ContDiff ℝ ∞ f ∧ (∀ θ z, f (rotate J θ z) = f z) ∧ fderiv ℝ f x v ≠ 0 := by
  have h1 (y z : H) : ⟪J y, J (J z)⟫ = -⟪J y, z⟫ := by
    have h1 := hJ.inner_left (J y) (J z)
    have h2 := hJ.inner_left (J (J y)) z
    rw [hJ.apply_apply_apply, inner_neg_left] at h2
    linarith
  -- linear functions
  by_cases h0 : v + J (J v) = 0
  swap
  · have h2 (z : H) : ⟪v + J (J v), J z⟫ = 0 := by
      rw [← neg_inj, ← hJ.inner_left, map_add, hJ.apply_apply_apply, add_neg_cancel,
        inner_zero_left, neg_zero]
    refine ⟨innerSL ℝ (v + J (J v)), (innerSL ℝ _).contDiff, fun θ z => ?_, ?_⟩
    · simp only [innerSL_apply_apply, rotate_apply, inner_add_right _ _ (_ • _),
        real_inner_smul_right, h2, mul_zero, add_zero]
    · rw [ContinuousLinearMap.fderiv, innerSL_apply_apply]
      have h3 : ⟪v + J (J v), v⟫ = ‖v + J (J v)‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_add_right (v + J (J v)), h2, add_zero]
      rw [h3]
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
  -- quadratic functions
  have h2 (e : H) : HasFDerivAt (fun z => ⟪J e, J z⟫ ^ 2 + ⟪J e, z⟫ ^ 2)
      ((2 * ⟪J e, J x⟫) • (innerSL ℝ (J e) ∘L J) + (2 * ⟪J e, x⟫) • innerSL ℝ (J e)) x := by
    have h3 := ((innerSL ℝ (J e) ∘L J).hasFDerivAt (x := x)).pow 2
    have h4 := ((innerSL ℝ (J e)).hasFDerivAt (x := x)).pow 2
    simp only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat] at h3 h4
    exact h3.add h4
  obtain ⟨e, he⟩ : ∃ e, ⟪J e, J x⟫ * ⟪J e, J v⟫ + ⟪J e, x⟫ * ⟪J e, v⟫ ≠ 0 := by
    by_contra! h3
    have h4 := h3 x
    have h5 := h3 (x + v)
    have hX : 0 < ‖J x‖ ^ 2 := by positivity
    have hV : ‖J v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hJ.inner_left, ← inner_neg_right,
        ← eq_neg_of_add_eq_zero_left h0, real_inner_self_eq_norm_sq]
    rw [hJ.inner_self, zero_mul, add_zero, real_inner_self_eq_norm_sq] at h4
    have h6 := (mul_eq_zero.1 h4).resolve_left hX.ne'
    rw [map_add, inner_add_left, inner_add_left, inner_add_left, inner_add_left, hJ.inner_self,
      hJ.inner_self, real_inner_comm (J x) (J v), h6, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hV, hJ.inner_left v x, real_inner_comm (J x) v] at h5
    refine hv (⟪J x, v⟫ / ‖J x‖ ^ 2) (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 ?_)))
    rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right,
      real_inner_comm (J x) v]
    field_simp
    linarith
  refine ⟨fun z => ⟪J e, J z⟫ ^ 2 + ⟪J e, z⟫ ^ 2, ?_, fun θ z => ?_, ?_⟩
  · exact ((innerSL ℝ (J e) ∘L J).contDiff.pow 2).add ((innerSL ℝ (J e)).contDiff.pow 2)
  · beta_reduce
    rw [hJ.apply_rotate, rotate_apply]
    simp only [inner_add_right, real_inner_smul_right, h1]
    linear_combination (⟪J e, J z⟫ ^ 2 + ⟪J e, z⟫ ^ 2) * Real.sin_sq_add_cos_sq θ
  · rw [(h2 e).fderiv]
    simpa [mul_assoc, ← mul_add] using he

end SemilinearFlow
