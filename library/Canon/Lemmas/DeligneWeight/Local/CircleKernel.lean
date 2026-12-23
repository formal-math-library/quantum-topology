/-
A circle integral that inverts the Euler field on holomorphic functions.
-/
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The logarithmic kernel on a circle

Let `U` be holomorphic on a disc of radius greater than one.  The integral of the derivative of `U`
against `-log (1 - 1 / t)` over a circle around the disc of radius one is `2πi (U 1 - U 0)`.

## Main results

* `FurtherNotions.DeligneWeight.circleIntegral_log_smul_deriv`
-/

open Metric Complex

namespace FurtherNotions.DeligneWeight

/-- A continuous linear map commutes with circle integrals. -/
theorem map_circleIntegral {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (L : E →L[ℂ] F) {g : ℂ → E} {c : ℂ}
    {R : ℝ} (hg : CircleIntegrable g c R) : L (∮ t in C(c, R), g t) = ∮ t in C(c, R), L (g t) := by
  rw [circleIntegral, circleIntegral, ← L.intervalIntegral_comp_comm hg.out]
  simp only [map_smul]

/-- The function `-log (1 - 1 / t)` is holomorphic outside the closed unit disc. -/
theorem hasDerivAt_neg_log_one_sub_inv {t : ℂ} (ht : 1 < ‖t‖) :
    HasDerivAt (fun t : ℂ => -log (1 - t⁻¹)) (t⁻¹ - (t - 1)⁻¹) t := by
  have h0 : t ≠ 0 := norm_pos_iff.1 (by linarith)
  have h1 : t - 1 ≠ 0 := sub_ne_zero.2 fun h => by simp [h] at ht
  have h2 : 1 - t⁻¹ ∈ slitPlane := by
    refine mem_slitPlane_of_norm_lt_one (z := -t⁻¹) ?_
    simpa using inv_lt_one_of_one_lt₀ ht
  refine (((hasDerivAt_inv h0).const_sub 1).clog h2).neg.congr_deriv ?_
  field_simp
  ring

/-- **The logarithmic kernel recovers a holomorphic function from its derivative.** -/
theorem circleIntegral_log_smul_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {U : ℂ → E} {R : ℝ} (hR : 1 < R) {W : Set ℂ} (hW : IsOpen W)
    (hRW : closedBall 0 R ⊆ W) (hU : DifferentiableOn ℂ U W) :
    (∮ t in C(0, R), (-log (1 - t⁻¹)) • deriv U t) = (2 * Real.pi * I) • (U 1 - U 0) := by
  have h0 : 0 < R := by linarith
  have hs : ∀ t ∈ sphere (0 : ℂ) R, ‖t‖ = R := fun t ht => mem_sphere_zero_iff_norm.1 ht
  have hsW : sphere (0 : ℂ) R ⊆ W := sphere_subset_closedBall.trans hRW
  have h1 : ∀ t ∈ sphere (0 : ℂ) R, HasDerivAt (fun t : ℂ => (-log (1 - t⁻¹)) • U t)
      ((-log (1 - t⁻¹)) • deriv U t + (t⁻¹ - (t - 1)⁻¹) • U t) t := fun t ht =>
    (hasDerivAt_neg_log_one_sub_inv ((hs t ht).symm ▸ hR)).smul
      (hU.differentiableAt (hW.mem_nhds (hsW ht))).hasDerivAt
  have hc : DiffContOnCl ℂ U (ball 0 R) := (hU.mono hRW).diffContOnCl_ball subset_rfl
  have key := circleIntegral.integral_eq_zero_of_hasDerivWithinAt h0.le fun t ht =>
    (h1 t ht).hasDerivWithinAt
  have e0 := hc.circleIntegral_sub_inv_smul (w := 0) (mem_ball_self h0)
  have e1 := hc.circleIntegral_sub_inv_smul (w := 1) (by simpa using hR)
  have hne0 : ∀ t ∈ sphere (0 : ℂ) R, t - 0 ≠ 0 := fun t ht => by
    simpa using norm_pos_iff.1 ((hs t ht).symm ▸ h0)
  have hne1 : ∀ t ∈ sphere (0 : ℂ) R, t - 1 ≠ 0 := fun t ht =>
    sub_ne_zero.2 fun h => by simpa [h, hR.ne] using hs t ht
  have hUs : ContinuousOn U (sphere 0 R) := hU.continuousOn.mono hsW
  have i0 : CircleIntegrable (fun t => (t - 0)⁻¹ • U t) 0 R :=
    (ContinuousOn.smul (ContinuousOn.inv₀ (by fun_prop) hne0) hUs).circleIntegrable h0.le
  have i1 : CircleIntegrable (fun t => (t - 1)⁻¹ • U t) 0 R :=
    (ContinuousOn.smul (ContinuousOn.inv₀ (by fun_prop) hne1) hUs).circleIntegrable h0.le
  have i2 : CircleIntegrable (fun t => (-log (1 - t⁻¹)) • deriv U t) 0 R :=
    (ContinuousOn.smul (fun t ht => (hasDerivAt_neg_log_one_sub_inv
      ((hs t ht).symm ▸ hR)).continuousAt.continuousWithinAt)
        ((hU.deriv hW).continuousOn.mono hsW)).circleIntegrable h0.le
  have e : (∮ t in C(0, R), (-log (1 - t⁻¹)) • deriv U t) =
      (∮ t in C(0, R), (t - 1)⁻¹ • U t) - ∮ t in C(0, R), (t - 0)⁻¹ • U t := by
    have i3 : CircleIntegrable (fun t => (t - 1)⁻¹ • U t - (t - 0)⁻¹ • U t) 0 R := i1.sub i0
    rw [← circleIntegral.integral_sub i1 i0, ← sub_eq_zero, ← circleIntegral.integral_sub i2 i3,
      ← key]
    refine circleIntegral.integral_congr h0.le fun t _ => ?_
    simp only [sub_zero, sub_smul]
    abel
  rw [e, e0, e1, smul_sub]

end FurtherNotions.DeligneWeight
