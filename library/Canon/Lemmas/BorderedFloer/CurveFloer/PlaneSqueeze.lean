/-
Squeezes into vertical strips and vertical shears of the plane.
-/
import Canon.Lemmas.FloerAnalysis.CPT.PlanarCurl
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Squeezes and shears of the plane

A squeeze multiplies, about a vertical line, each horizontal line by a positive factor that depends
on the height; a shear lifts each vertical line by an amount that depends on its place on the axis.
Both have Jacobians that are positive, and both are inverted by maps of the same kind.

## Main definitions

* `BorderedFloer.CurveFloer.squeeze c μ`: the squeeze about `re z = c` with the factor `μ`.
* `BorderedFloer.CurveFloer.shear β`: the lift by `β`.
* `BorderedFloer.CurveFloer.squeezeProfile η ε`: a factor that is `1` below `η / 3` and `ε` above
  `2 η / 3`.
-/

open Complex FloerAnalysis.CPT
open scoped ContDiff

noncomputable section

namespace BorderedFloer.CurveFloer

/-- The squeeze about the vertical line at `c` with the factor `μ` at each height. -/
def squeeze (c : ℝ) (μ : ℝ → ℝ) (z : ℂ) : ℂ := ((c + (z.re - c) * μ z.im : ℝ) : ℂ) + z.im * I

/-- The lift of each vertical line by `β`. -/
def shear (β : ℝ → ℝ) (z : ℂ) : ℂ := z + (β z.re : ℝ) * I

variable {c : ℝ} {μ β : ℝ → ℝ} {z : ℂ}

@[simp]
theorem squeeze_re : (squeeze c μ z).re = c + (z.re - c) * μ z.im := by simp [squeeze]

@[simp]
theorem squeeze_im : (squeeze c μ z).im = z.im := by simp [squeeze]

@[simp]
theorem shear_re : (shear β z).re = z.re := by simp [shear]

@[simp]
theorem shear_im : (shear β z).im = z.im + β z.re := by simp [shear]

/-- A squeeze is undone by the squeeze with the reciprocal factor. -/
theorem squeeze_inv_squeeze (h : μ z.im ≠ 0) :
    squeeze c (fun y => (μ y)⁻¹) (squeeze c μ z) = z := by
  apply Complex.ext
  · simp [mul_assoc, mul_inv_cancel₀ h]
  · simp

/-- The squeeze with the reciprocal factor is undone by the squeeze. -/
theorem squeeze_squeeze_inv (h : μ z.im ≠ 0) :
    squeeze c μ (squeeze c (fun y => (μ y)⁻¹) z) = z := by
  apply Complex.ext
  · simp [mul_assoc, inv_mul_cancel₀ h]
  · simp

/-- A squeeze is the identity at the heights where its factor is one. -/
theorem squeeze_eq_self (h : μ z.im = 1) : squeeze c μ z = z := by
  apply Complex.ext <;> simp [h]

/-- A shear is undone by the shear by the opposite amount. -/
theorem shear_neg_shear : shear (fun x => -β x) (shear β z) = z := by
  apply Complex.ext <;> simp

/-- The shear by the opposite amount is undone by the shear. -/
theorem shear_shear_neg : shear β (shear (fun x => -β x) z) = z := by
  apply Complex.ext <;> simp

/-- A squeeze is smooth. -/
theorem contDiff_squeeze (hμ : ContDiff ℝ ∞ μ) : ContDiff ℝ ∞ (squeeze c μ) :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_const.add
    ((Complex.reCLM.contDiff.sub contDiff_const).mul (hμ.comp Complex.imCLM.contDiff)))).add
      ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul contDiff_const)

/-- A shear is smooth. -/
theorem contDiff_shear (hβ : ContDiff ℝ ∞ β) : ContDiff ℝ ∞ (shear β) :=
  contDiff_id.add
    ((Complex.ofRealCLM.contDiff.comp (hβ.comp Complex.reCLM.contDiff)).mul contDiff_const)

/-- The differential of a squeeze has as determinant the factor at the height. -/
theorem planeDet_fderiv_squeeze (hμ : ContDiff ℝ ∞ μ) (z : ℂ) :
    planeDet (fderiv ℝ (squeeze c μ) z) = μ z.im := by
  have h := ((Complex.reCLM.hasFDerivAt (x := z)).sub_const c).mul
    ((hμ.differentiable (by simp) z.im).hasDerivAt.comp_hasFDerivAt z
      (Complex.imCLM.hasFDerivAt (x := z)))
  have h2 : HasFDerivAt (squeeze c μ) _ z :=
    ((Complex.ofRealCLM.hasFDerivAt).comp z (h.const_add c)).add
      ((Complex.ofRealCLM.hasFDerivAt.comp z (Complex.imCLM.hasFDerivAt (x := z))).mul_const I)
  rw [h2.fderiv]
  simp [planeDet]

/-- The differential of a shear has determinant one. -/
theorem planeDet_fderiv_shear (hβ : ContDiff ℝ ∞ β) (z : ℂ) :
    planeDet (fderiv ℝ (shear β) z) = 1 := by
  have h2 : HasFDerivAt (shear β) _ z := (hasFDerivAt_id z).add
    ((Complex.ofRealCLM.hasFDerivAt.comp z
      ((hβ.differentiable (by simp) z.re).hasDerivAt.comp_hasFDerivAt z
        (Complex.reCLM.hasFDerivAt (x := z)))).mul_const I)
  rw [h2.fderiv]
  simp [planeDet]

/-- A factor of squeezes that is one up to the height `η / 3` and `ε` from `2 η / 3` on. -/
def squeezeProfile (η ε : ℝ) (y : ℝ) : ℝ :=
  1 - (1 - ε) * Real.smoothTransition ((3 * y - η) / η)

variable {η ε y : ℝ}

/-- The profile is smooth. -/
theorem contDiff_squeezeProfile : ContDiff ℝ ∞ (squeezeProfile η ε) :=
  contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const η)))

/-- The profile is at most one. -/
theorem squeezeProfile_le_one (hε : ε ≤ 1) : squeezeProfile η ε y ≤ 1 := by
  have := Real.smoothTransition.nonneg ((3 * y - η) / η)
  have h : 0 ≤ (1 - ε) * Real.smoothTransition ((3 * y - η) / η) :=
    mul_nonneg (by linarith) this
  unfold squeezeProfile
  linarith

/-- The profile is at least `ε`. -/
theorem le_squeezeProfile (hε : ε ≤ 1) : ε ≤ squeezeProfile η ε y := by
  have h : (1 - ε) * Real.smoothTransition ((3 * y - η) / η) ≤ (1 - ε) * 1 :=
    mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) (by linarith)
  unfold squeezeProfile
  linarith

/-- The profile is one up to a third of `η`. -/
theorem squeezeProfile_eq_one (hη : 0 < η) (hy : y ≤ η / 3) : squeezeProfile η ε y = 1 := by
  rw [squeezeProfile, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)]
  ring

/-- The profile is `ε` from two thirds of `η` on. -/
theorem squeezeProfile_eq_eps (hη : 0 < η) (hy : 2 * η / 3 ≤ y) : squeezeProfile η ε y = ε := by
  rw [squeezeProfile, Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hη]; linarith)]
  ring

end BorderedFloer.CurveFloer
