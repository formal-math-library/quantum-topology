/-
The legs of the piece of the model seen along the middle front.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Model

/-!
# The shape of the legs of the piece

Seen along the middle front of the model, the piece of the dual graph is an upright coupon from
which four legs run to the four quadrants: across they are small about the coupon and as far out
as up or down beyond a quarter, where they run straight from the centre.

## Main definitions

* `FieldTheoryResults.Orbifold.legDistance`, `legSpread`: the coordinates of a leg up and across.

## Main results

* `FieldTheoryResults.Orbifold.leg_eq_ray`: beyond a quarter a leg is a straight ray.
* `FieldTheoryResults.Orbifold.leg_screen`: a leg seen along the middle front.
* `FieldTheoryResults.Orbifold.leg_framed`: it is framed towards the viewer.
-/

open Set RibbonGraphB DefectTQFT.DualModel Filter
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- Whether a leg is on the right. -/
def isRight : Fin 4 → Bool :=
  ![true, false, false, true]

/-- The distance of a point of a leg from the middle height. -/
def legDistance (t : ℝ) : ℝ :=
  1 / 20 + 17 / 60 * t

theorem le_legDistance {t : ℝ} (ht : 0 ≤ t) : 1 / 20 ≤ legDistance t :=
  le_add_of_nonneg_right (by positivity)

/-- The distance across of the legs of one pair. -/
def legSpread (up : Bool) (ζ : ℝ) : ℝ :=
  radius (outward up * ζ) * (Real.cos (angle (outward up * ζ)) - Real.sin (angle (outward up * ζ)))

/-- The turned plane is within a quarter turn. -/
theorem one_le_cos_sub_sin_angle (z : ℝ) :
    1 ≤ Real.cos (angle z) - Real.sin (angle z) := by
  have hp := Real.pi_pos
  have h₀ := Real.smoothTransition.nonneg (10 * z + 2)
  have h₁ := Real.smoothTransition.le_one (10 * z + 2)
  have h₂ := Real.smoothTransition.nonneg (10 * z - 1)
  have h₃ := Real.smoothTransition.le_one (10 * z - 1)
  have ha : angle z ∈ Icc (-(Real.pi / 2)) 0 := by
    unfold angle
    constructor <;> nlinarith
  have hc := Real.cos_nonneg_of_mem_Icc (show angle z ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from
    ⟨ha.1, ha.2.trans (by linarith)⟩)
  have hs := Real.sin_nonpos_of_nonpos_of_neg_pi_le ha.2 (by linarith [ha.1])
  nlinarith [Real.sin_sq_add_cos_sq (angle z), mul_nonneg hc (neg_nonneg.2 hs)]

/-- The distance across is positive, small about the coupon and the height beyond a quarter. -/
theorem legSpread_spec (up : Bool) {ζ : ℝ} (hζ : 1 / 20 ≤ ζ) :
    0 < legSpread up ζ ∧ (ζ ≤ 1 / 4 → legSpread up ζ ≤ 1 / 2) ∧
      (1 / 4 ≤ ζ → legSpread up ζ = ζ) := by
  have habs : |outward up * ζ| = ζ := by
    rw [abs_mul, abs_outward, one_mul, abs_of_nonneg (by linarith)]
  refine ⟨mul_pos (radius_pos _) (zero_lt_one.trans_le (one_le_cos_sub_sin_angle _)),
    fun h => ?_, fun h => ?_⟩
  · have hr : radius (outward up * ζ) ≤ 1 / 4 :=
      (tenth_le_radius _).2.trans (max_le (by norm_num) (habs.le.trans h))
    have hsq : Real.cos (angle (outward up * ζ)) - Real.sin (angle (outward up * ζ)) ≤ 2 := by
      linarith [Real.cos_le_one (angle (outward up * ζ)),
        Real.neg_one_le_sin (angle (outward up * ζ))]
    refine (mul_le_mul hr hsq (zero_le_one.trans (one_le_cos_sub_sin_angle _))
      (by norm_num)).trans ?_
    norm_num
  · rw [legSpread, radius_eq_abs (by rwa [habs]), habs]
    cases up
    · rw [angle_eq_zero (by simp [outward]; linarith)]
      simp
    · rw [angle_eq_quarter (by simp [outward]; linarith)]
      simp

theorem height_eq_outward_mul (j : Fin 4) (t : ℝ) :
    height j t = outward (isUpper j) * legDistance t :=
  rfl

theorem side_eq_outward (j : Fin 4) : side j = outward (isRight j) := by
  fin_cases j <;> simp [side, isRight, outward]

/-- **A leg seen along the middle front.** -/
theorem leg_screen (j : Fin 4) (t : ℝ) :
    (leg j t).1 + (leg j t).2.1 = side j * legSpread (isUpper j) (legDistance t) ∧
      (leg j t).2.2 = outward (isUpper j) * legDistance t := by
  refine ⟨?_, leg_snd_snd j t⟩
  simp only [leg, turn, legSpread, height_eq_outward_mul]
  ring

/-- Beyond a quarter a leg runs straight from the centre. -/
theorem leg_eq_ray (j : Fin 4) {t : ℝ} (ht : 0 ≤ t) (h : 1 / 4 ≤ legDistance t) :
    leg j t = legDistance t • (if isUpper j then (side j, 0, 1) else (0, side j, -1) :
      ℝ × ℝ × ℝ) := by
  have hd : |height j t| = legDistance t := abs_height ht
  rw [leg, radius_eq_abs (by rwa [hd]), hd]
  cases hup : isUpper j <;> simp only [turn, height_eq_outward_mul, hup, outward]
  · rw [angle_eq_zero (by simp; linarith)]
    simp
    ring
  · rw [angle_eq_quarter (by simp; linarith)]
    simp
    ring

/-- **The legs are framed towards the viewer**: where the framing is seen along the leg, what is
left of it after the multiple of the leg is taken off points to the viewer. -/
theorem leg_framed (j : Fin 4) {t c : ℝ} (ht : 0 ≤ t)
    (ha : (legFraming j t).1 + (legFraming j t).2.1 =
      c * ((deriv (leg j) t).1 + (deriv (leg j) t).2.1))
    (hz : (legFraming j t).2.2 = c * (deriv (leg j) t).2.2) :
    0 < ((legFraming j t).1 - (legFraming j t).2.1) -
      c * ((deriv (leg j) t).1 - (deriv (leg j) t).2.1) := by
  rw [deriv_leg_snd_snd] at hz
  rcases le_or_gt |height j t| (1 / 4) with hb | hb
  · have hc : c = 0 := by
      have hne : outward (isUpper j) * (17 / 60 : ℝ) ≠ 0 := by
        cases isUpper j <;> simp [outward]
      simp [legFraming, blend_eq_zero hb, front] at hz
      exact hz.resolve_right (by cases isUpper j <;> simp [outward])
    simp [legFraming, blend_eq_zero hb, front, hc]
    linarith [one_le_cos_sub_sin_angle (height j t)]
  · have hd : |height j t| = legDistance t := abs_height ht
    rw [hd] at hb
    have ht₀ : 0 < t := by
      simp only [legDistance] at hb
      linarith
    have hev : leg j =ᶠ[𝓝 t] fun u => legDistance u •
        (if isUpper j then (side j, 0, 1) else (0, side j, -1) : ℝ × ℝ × ℝ) := by
      filter_upwards [eventually_gt_nhds ht₀,
        (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually
          (eventually_gt_nhds (show 1 / 4 < (1 / 20 : ℝ) + 17 / 60 * id t from hb))] with u hu hu'
      exact leg_eq_ray j hu.le hu'.le
    have hder : deriv (leg j) t = (17 / 60 : ℝ) •
        (if isUpper j then (side j, 0, 1) else (0, side j, -1) : ℝ × ℝ × ℝ) := by
      rw [hev.deriv_eq]
      exact (((((hasDerivAt_id t).const_mul (17 / 60 : ℝ)).const_add (1 / 20)).congr_deriv
        (mul_one _)).smul_const _).deriv
    obtain ⟨hβ₀, hβ₁⟩ := blend_mem_Icc (height j t)
    rw [hder]
    have hang : angle (height j t) = if isUpper j then -(Real.pi / 2) else 0 := by
      cases hup : isUpper j <;> simp only [height_eq_outward_mul, hup, outward]
      · exact angle_eq_zero (by simp; linarith)
      · exact angle_eq_quarter (by simp; linarith)
    fin_cases j <;> simp [isUpper] at hang <;>
      simp [legFraming, front, vertex, firstVertex, lastVertex, isUpper, side, outward,
        hang] at hz hβ₀ hβ₁ ⊢ <;> linarith

end FieldTheoryResults.Orbifold

end
