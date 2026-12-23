/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Model
import Canon.Lemmas.DefectTQFT.FRS.Sketch.DepthFraming

/-!
# The framing of the model legs seen along the coupon

Seen across the coupon of the model, with the direction along the coupon to the right and the
height upwards, the framing of a leg is nowhere turned away from the viewer: where it is
horizontal in this view it points to the viewer.

## Main definitions

* `DefectTQFT.DualModel.couponView`: the coordinates of this view.

## Main results

* `DefectTQFT.DualModel.deriv_leg_of_quarter_lt`: the velocity on the straight part of a leg.
* `DefectTQFT.DualModel.re_depthCoord_couponView_pos`: the rule along a leg.
-/

open Set Filter
open DefectTQFT.FRS (depthCoord re_depthCoord im_depthCoord)
open scoped Topology

noncomputable section

namespace DefectTQFT.DualModel

/-- The coordinates of the view across the coupon: towards the viewer, along the coupon, height. -/
def couponView (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (w.1 - w.2.1, w.1 + w.2.1, w.2.2)

private theorem angle_mem_quarter (z : ℝ) : angle z ∈ Icc (-(Real.pi / 2)) 0 := by
  have a₀ := Real.smoothTransition.nonneg (10 * z + 2)
  have a₁ := Real.smoothTransition.le_one (10 * z + 2)
  have b₀ := Real.smoothTransition.nonneg (10 * z - 1)
  have b₁ := Real.smoothTransition.le_one (10 * z - 1)
  have := Real.pi_pos
  constructor <;> unfold angle <;> nlinarith

/-- The front of a turned plane points into the quarter between the first axis and the second
backwards. -/
theorem front_quarter (z : ℝ) : 0 < (front z).1 - (front z).2.1 := by
  obtain ⟨h₀, h₁⟩ := angle_mem_quarter z
  have hs : Real.sin (angle z) ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le h₁ (by linarith [Real.pi_pos])
  have hc : 0 ≤ Real.cos (angle z) :=
    Real.cos_nonneg_of_mem_Icc ⟨h₀, by linarith [Real.pi_pos]⟩
  have h := Real.sin_sq_add_cos_sq (angle z)
  simp only [front]
  nlinarith

/-- Beyond a fifth of the height the turned plane of a leg is at one of the two ends of the turn. -/
theorem angle_height {j : Fin 4} {t : ℝ} (ht : 0 ≤ t) (h : 1 / 5 ≤ |height j t|) :
    angle (height j t) = if isUpper j then -(Real.pi / 2) else 0 := by
  rw [abs_height ht] at h
  cases hj : isUpper j <;> simp only [height, hj, RibbonGraphB.outward]
  · exact angle_eq_zero (by simp; linarith)
  · exact angle_eq_quarter (by simp; linarith)

/-- **Beyond a quarter of the height a leg runs straight away from a vertex.** -/
theorem deriv_leg_of_quarter_lt {j : Fin 4} {t : ℝ} (ht : 0 ≤ t) (h : 1 / 4 < |height j t|) :
    deriv (leg j) t = (17 / 60 : ℝ) • -vertex j := by
  have ht' : 0 < t := by
    rw [abs_height ht] at h
    linarith
  have hev : leg j =ᶠ[𝓝 t] fun u => (1 / 20 + 17 / 60 * u) • -vertex j := by
    filter_upwards [eventually_gt_nhds ht', ((contDiff_height j).continuous.abs.continuousAt
      (x := t)).eventually (lt_mem_nhds h)] with u hu hz
    rw [leg, radius_eq_abs hz.le, abs_height hu.le, turn, angle_height hu.le (by linarith)]
    fin_cases j <;> simp [height, side, isUpper, RibbonGraphB.outward, vertex]
  rw [hev.deriv_eq]
  have hd : HasDerivAt (fun u : ℝ => (1 / 20 + 17 / 60 * u) • -vertex j)
      ((17 / 60 : ℝ) • -vertex j) t :=
    ((((hasDerivAt_id t).const_mul (17 / 60 : ℝ)).const_add (1 / 20)).smul_const _).congr_deriv
      (by simp)
  exact hd.deriv

/-- **Seen across the coupon the framing of a leg is never turned away.** -/
theorem re_depthCoord_couponView_pos (j : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (him : (depthCoord (couponView (deriv (leg j) t)) (couponView (legFraming j t))).im = 0) :
    0 < (depthCoord (couponView (deriv (leg j) t)) (couponView (legFraming j t))).re := by
  rcases le_or_gt |height j t| (1 / 4) with h | h
  · have hz := deriv_leg_snd_snd j t
    have hne : (deriv (leg j) t).2.2 ≠ 0 := by
      rw [hz]
      cases isUpper j <;> simp [RibbonGraphB.outward]
    simp only [im_depthCoord, re_depthCoord, couponView, legFraming, blend_eq_zero h, sub_zero,
      one_smul, zero_div, zero_smul, add_zero] at him ⊢
    have h0 : (front (height j t)).2.2 = 0 := rfl
    rw [h0, zero_mul, sub_zero] at him
    rw [h0, (mul_eq_zero.1 him).resolve_right hne]
    simp only [mul_zero, add_zero, sub_zero]
    exact mul_pos (front_quarter _) (by positivity)
  · obtain ⟨b₀, b₁⟩ := blend_mem_Icc (height j t)
    rw [deriv_leg_of_quarter_lt ht.1 h] at him ⊢
    simp only [im_depthCoord, re_depthCoord, couponView, legFraming, front,
      angle_height ht.1 (show 1 / 5 ≤ |height j t| by linarith)] at him ⊢
    generalize blend (height j t) = β at b₀ b₁ him ⊢
    fin_cases j <;> simp [isUpper, vertex, firstVertex, lastVertex] at him ⊢ <;> nlinarith

end DefectTQFT.DualModel

end
