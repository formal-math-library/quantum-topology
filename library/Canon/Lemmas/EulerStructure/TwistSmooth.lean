/-
The coordinates of a twisted field are smooth.
-/
import Canon.Lemmas.EulerStructure.TubeTwist
import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The coordinates of a twisted field are smooth

The coordinates of a field twisted along a curve are `cos (π|w|)` along the curve and
`sin (π|w|) / |w| · w` across it.  They are the real part and two of the imaginary parts of the
exponential of a pure quaternion, so that they are smooth at the curve too.

## Main results

* `Manifold3.ZeroSurgery.contDiff_twistCoords`: the coordinates are smooth.
* `Manifold3.ZeroSurgery.hasFDerivAt_twistCoords`: their derivative at the curve.
-/

open Quaternion
open scoped ContDiff

noncomputable section

namespace Manifold3.ZeroSurgery

/-- The coordinates of a twisted field are those of a quaternion exponential. -/
theorem exists_twistCoords_eq : ∃ (P : ℍ →L[ℝ] ℝ × ℂ) (L : ℂ →L[ℝ] ℍ),
    (∀ w, twistCoords w = P (NormedSpace.exp (L w))) ∧
      ∀ w, P (L w) = (0, (Real.pi : ℂ) * w) := by
  let L : ℂ →ₗ[ℝ] ℍ :=
    { toFun := fun w => ⟨0, Real.pi * w.re, Real.pi * w.im, 0⟩
      map_add' := fun w w' => Quaternion.ext _ _ (add_zero 0).symm (mul_add _ _ _) (mul_add _ _ _)
        (add_zero 0).symm
      map_smul' := fun a w => Quaternion.ext _ _ (mul_zero a).symm
        ((congrArg (Real.pi * ·) (Complex.smul_re a w)).trans (mul_left_comm Real.pi a w.re))
        ((congrArg (Real.pi * ·) (Complex.smul_im a w)).trans (mul_left_comm Real.pi a w.im))
        (mul_zero a).symm }
  let P : ℍ →ₗ[ℝ] ℝ × ℂ :=
    { toFun := fun q => (q.re, ⟨q.imI, q.imJ⟩)
      map_add' := fun q q' => Prod.ext rfl (Complex.ext rfl rfl)
      map_smul' := fun a q => Prod.ext rfl (Complex.ext (by simp) (by simp)) }
  have hr : ∀ w, (L w).re = 0 := fun _ => rfl
  have hi : ∀ w, (L w).imI = Real.pi * w.re := fun _ => rfl
  have hj : ∀ w, (L w).imJ = Real.pi * w.im := fun _ => rfl
  have hk : ∀ w, (L w).imK = 0 := fun _ => rfl
  have hP : ∀ q, P q = (q.re, ⟨q.imI, q.imJ⟩) := fun _ => rfl
  have hPL : ∀ w, P (L w) = (0, (Real.pi : ℂ) * w) := fun w => by
    rw [hP, hr, hi, hj]
    exact Prod.ext rfl (Complex.ext (by simp) (by simp))
  have hn : ∀ w, ‖L w‖ = Real.pi * ‖w‖ := fun w => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), sq, ← Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_def', mul_pow, Complex.sq_norm, Complex.normSq_apply, hr, hi, hj, hk]
    ring
  refine ⟨P.toContinuousLinearMap, L.toContinuousLinearMap, fun w => ?_, hPL⟩
  have h1 : ∀ c : ℝ, P (c : ℍ) = (c, 0) := fun _ => rfl
  simp only [LinearMap.coe_toContinuousLinearMap']
  rw [Quaternion.exp_of_re_eq_zero _ (hr w), hn, map_add, map_smul, hPL, h1,
    twistCoords_eq, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_add,
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, div_mul_eq_mul_div,
    mul_comm (Real.sin _), mul_div_mul_left _ _ Real.pi_ne_zero]

/-- The coordinates of a twisted field are smooth. -/
theorem contDiff_twistCoords : ContDiff ℝ ∞ twistCoords := by
  obtain ⟨P, L, h, -⟩ := exists_twistCoords_eq
  rw [show twistCoords = fun w => P (NormedSpace.exp (L w)) from funext h]
  exact P.contDiff.comp ((contDiff_iff_contDiffAt.2 fun x =>
    (NormedSpace.exp_analytic x).contDiffAt).comp L.contDiff)

/-- The derivative of the coordinates of a twisted field at the curve. -/
theorem hasFDerivAt_twistCoords : HasFDerivAt twistCoords
    ((0 : ℂ →L[ℝ] ℝ).prod (Real.pi • ContinuousLinearMap.id ℝ ℂ)) 0 := by
  obtain ⟨P, L, h, hPL⟩ := exists_twistCoords_eq
  rw [show twistCoords = fun w => P (NormedSpace.exp (L w)) from funext h]
  have h1 : HasFDerivAt (NormedSpace.exp : ℍ → ℍ) (1 : ℍ →L[ℝ] ℍ) (L 0) := by
    rw [map_zero]
    exact hasFDerivAt_exp_zero
  refine (P.hasFDerivAt.comp 0 (h1.comp 0 L.hasFDerivAt)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun w => (hPL w).trans ?_
  simp

end Manifold3.ZeroSurgery
