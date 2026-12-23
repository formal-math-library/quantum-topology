/-
The differential of the radial projection of the punctured plane to the circle.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The radial projection of the punctured plane

The projection of the punctured plane to the unit circle along the rays is smooth, and its
differential is the part of a vector across the ray, divided by the distance from the origin.

## Main results

* `ContactOpenBook.contDiffAt_unit`: it is smooth.
* `ContactOpenBook.im_conj_unit_fderiv`: its differential.
-/

open scoped ContDiff ComplexConjugate
open Filter

namespace ContactOpenBook

/-- The radial projection is smooth off the origin. -/
theorem contDiffAt_unit {w : ℂ} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : ℂ => z / (‖z‖ : ℂ)) w :=
  contDiffAt_id.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp w
    (contDiffAt_norm ℝ hw)).inv (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)))

/-- The radial projection rotates by the reciprocal of the norm. -/
theorem im_conj_unit_fderiv {w : ℂ} (hw : w ≠ 0) (v : ℂ) :
    (conj (w / (‖w‖ : ℂ)) * fderiv ℝ (fun z : ℂ => z / (‖z‖ : ℂ)) w v).im =
      (conj w * v).im / ‖w‖ ^ 2 := by
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hN : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn.ne'
  have hprod := (((contDiffAt_norm ℝ (n := 1) hw).differentiableAt one_ne_zero).hasFDerivAt).smul
    ((contDiffAt_unit hw).differentiableAt (by simp)).hasFDerivAt
  have hid : (fun z : ℂ => ‖z‖ • (z / (‖z‖ : ℂ))) = id := funext fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · rw [Complex.real_smul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))]
      rfl
  have h := (DFunLike.congr_fun ((hprod.congr_of_eventuallyEq
    (Eventually.of_forall fun z => (congrFun hid z).symm)).unique (hasFDerivAt_id w)) v)
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, Complex.real_smul] at h
  set G := fderiv ℝ (fun z : ℂ => z / (‖z‖ : ℂ)) w v
  set r := fderiv ℝ (fun z : ℂ => ‖z‖) w v
  conv_rhs => rw [← h]
  simp [Complex.mul_im, Complex.mul_re, Complex.div_re, Complex.div_im, Complex.normSq_ofReal]
  field_simp
  ring

end ContactOpenBook
