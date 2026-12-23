/-
One-forms on the plane and their exterior derivative in coordinates.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Basic

/-!
# One-forms on the plane

A one-form on the plane is a map `L` from `ℂ` to the real linear forms on `ℂ`.  Its exterior
derivative is the function `FloerAnalysis.CPT.planarCurl L`, the value of `dL` on the pair
`(1, i)`.  Under a map `T` of class `C²` it is multiplied by the determinant of the derivative.

## Main results

* `FloerAnalysis.CPT.planarCurl_comp`: the exterior derivative of a pulled back one-form.
* `FloerAnalysis.CPT.planarCurl_add`, `FloerAnalysis.CPT.planarCurl_smul`: linearity.
-/

open scoped Topology ContDiff

noncomputable section

namespace FloerAnalysis.CPT

/-- The value on `(1, i)` of the exterior derivative of the one-form `L` on the plane. -/
def planarCurl (L : ℂ → ℂ →L[ℝ] ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ L z 1 Complex.I - fderiv ℝ L z Complex.I 1

/-- The determinant of a real linear map of the plane, from the images of `1` and `i`. -/
def planeDet (D : ℂ →L[ℝ] ℂ) : ℝ :=
  (D 1).re * (D Complex.I).im - (D 1).im * (D Complex.I).re

/-- A real linear map out of the plane is given by its values at `1` and `i`. -/
theorem apply_eq_re_im {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℂ →L[ℝ] F)
    (v : ℂ) : f v = v.re • f 1 + v.im • f Complex.I := by
  conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • Complex.I by apply Complex.ext <;> simp]
  rw [map_add, map_smul, map_smul]

/-- An antisymmetrised bilinear form of the plane is the determinant times its value on
`(1, i)`. -/
theorem sub_eq_mul_sub (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (a b : ℂ) :
    B a b - B b a = (a.re * b.im - a.im * b.re) * (B 1 Complex.I - B Complex.I 1) := by
  rw [apply_eq_re_im B a, apply_eq_re_im B b]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [apply_eq_re_im (B 1) a, apply_eq_re_im (B 1) b, apply_eq_re_im (B Complex.I) a,
    apply_eq_re_im (B Complex.I) b]
  simp only [smul_eq_mul]
  ring

/-- The determinant of a composite is the product of the determinants. -/
theorem planeDet_comp (D E : ℂ →L[ℝ] ℂ) : planeDet (D.comp E) = planeDet D * planeDet E := by
  simp only [planeDet, ContinuousLinearMap.comp_apply]
  rw [apply_eq_re_im D (E 1), apply_eq_re_im D (E Complex.I)]
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The determinant of the identity is one. -/
@[simp]
theorem planeDet_id : planeDet (ContinuousLinearMap.id ℝ ℂ) = 1 := by
  simp [planeDet]

/-- The exterior derivative only depends on the germ of the form. -/
theorem planarCurl_congr {L M : ℂ → ℂ →L[ℝ] ℝ} {z : ℂ} (h : L =ᶠ[𝓝 z] M) :
    planarCurl L z = planarCurl M z := by
  simp [planarCurl, h.fderiv_eq (𝕜 := ℝ)]

/-- The exterior derivative of the zero form vanishes. -/
theorem planarCurl_of_eventuallyEq_zero {L : ℂ → ℂ →L[ℝ] ℝ} {z : ℂ} (h : L =ᶠ[𝓝 z] 0) :
    planarCurl L z = 0 := by
  simp [planarCurl, h.fderiv_eq (𝕜 := ℝ)]

/-- The exterior derivative is additive. -/
theorem planarCurl_add {L M : ℂ → ℂ →L[ℝ] ℝ} {z : ℂ} (hL : DifferentiableAt ℝ L z)
    (hM : DifferentiableAt ℝ M z) :
    planarCurl (fun w => L w + M w) z = planarCurl L z + planarCurl M z := by
  simp [planarCurl, fderiv_fun_add hL hM]
  ring

/-- The exterior derivative commutes with constant multiples. -/
theorem planarCurl_smul {L : ℂ → ℂ →L[ℝ] ℝ} {z : ℂ} (hL : DifferentiableAt ℝ L z) (r : ℝ) :
    planarCurl (fun w => r • L w) z = r * planarCurl L z := by
  simp [planarCurl, fderiv_fun_const_smul hL]
  ring

/-- The exterior derivative of the pullback of a one-form by a map of class `C²` is the exterior
derivative of the form times the determinant of the derivative of the map. -/
theorem planarCurl_comp {L : ℂ → ℂ →L[ℝ] ℝ} {T : ℂ → ℂ} {z : ℂ}
    (hL : DifferentiableAt ℝ L (T z)) (hT : ContDiffAt ℝ 2 T z) :
    planarCurl (fun w => (L (T w)).comp (fderiv ℝ T w)) z =
      planarCurl L (T z) * planeDet (fderiv ℝ T z) := by
  have hT1 : DifferentiableAt ℝ T z := hT.differentiableAt (by norm_num)
  have hDT : DifferentiableAt ℝ (fderiv ℝ T) z :=
    (hT.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hLT : HasFDerivAt (fun w => L (T w)) ((fderiv ℝ L (T z)).comp (fderiv ℝ T z)) z :=
    hL.hasFDerivAt.comp z hT1.hasFDerivAt
  have h := (hLT.clm_comp hDT.hasFDerivAt).fderiv
  have hsym : fderiv ℝ (fderiv ℝ T) z 1 Complex.I = fderiv ℝ (fderiv ℝ T) z Complex.I 1 :=
    hT.isSymmSndFDerivAt (by simp) 1 Complex.I
  have key := sub_eq_mul_sub (fderiv ℝ L (T z)) (fderiv ℝ T z 1) (fderiv ℝ T z Complex.I)
  simp only [planarCurl, planeDet, h]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply]
  rw [hsym]
  linarith

end FloerAnalysis.CPT
