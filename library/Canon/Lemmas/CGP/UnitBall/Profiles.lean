/-
Three smooth profiles of one variable, for the tubes of the unit ball.
-/
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# Profiles for the tubes of the unit ball

The ribbon of the unit ball is drawn in the cube as a cup-shaped arc, and lies in the ball on a
diameter.  The tubes around these two curves are built from three smooth functions of one
variable, made of smooth steps.

## Main definitions

* `CGP.UnitBall.bendCap`, `CGP.UnitBall.bendSide`: the profiles of the bend of the cup.
* `CGP.UnitBall.ballScale`: the width of the tube around the diameter, which is the distance to
  the centre near the two ends.
-/

open scoped ContDiff Topology
open RibbonGraphB Set

noncomputable section

namespace CGP.UnitBall

/-- The cap profile `c`: `1` for `|t| ≤ 1/4`, `0` for `|t| ≥ 1/2`, even, with values in
`[0, 1]`, nonincreasing on `[0, ∞)`. -/
def bendCap (t : ℝ) : ℝ :=
  1 - smoothStep (1 / 4) (1 / 2) t - smoothStep (1 / 4) (1 / 2) (-t)

/-- The side profile `σ`: `2 t` for `|t| ≤ 1/4`, `1` for `t ≥ 1/2`, `-1` for `t ≤ -1/2`, odd,
nondecreasing. -/
def bendSide (t : ℝ) : ℝ :=
  2 * t * bendCap t + smoothStep (1 / 4) (1 / 2) t - smoothStep (1 / 4) (1 / 2) (-t)

/-- The scale `B`: `|t|` for `|t| ≥ 1/4`, `1/8` for `|t| ≤ 1/8`, even, nondecreasing on
`[0, ∞)`. -/
def ballScale (t : ℝ) : ℝ :=
  (1 - smoothStep (1 / 8) (1 / 4) t - smoothStep (1 / 8) (1 / 4) (-t)) / 8 +
    (smoothStep (1 / 8) (1 / 4) t - smoothStep (1 / 8) (1 / 4) (-t)) * t

/-- The two ends of the transition of the bend profiles: `1/4 < 1/2`. -/
theorem quarter_lt_half : (1 / 4 : ℝ) < 1 / 2 := by norm_num

/-- For `t ≥ 0` the cap profile is `1 - smoothStep (1/4) (1/2) t`. -/
theorem bendCap_of_nonneg {t : ℝ} (h : 0 ≤ t) :
    bendCap t = 1 - smoothStep (1 / 4) (1 / 2) t := by
  unfold bendCap
  rw [smoothStep_of_le quarter_lt_half (by linarith : -t ≤ 1 / 4)]
  ring

/-- For `t ≥ 0` the side profile is a mean of `2 t` and `1` with the weight of the step. -/
theorem bendSide_of_nonneg {t : ℝ} (h : 0 ≤ t) :
    bendSide t = 2 * t * (1 - smoothStep (1 / 4) (1 / 2) t) + smoothStep (1 / 4) (1 / 2) t := by
  unfold bendSide
  rw [bendCap_of_nonneg h, smoothStep_of_le quarter_lt_half (by linarith : -t ≤ 1 / 4)]
  ring

/-- The profile `bendCap` is smooth. -/
theorem contDiff_bendCap : ContDiff ℝ ∞ bendCap :=
  (contDiff_const.sub (contDiff_smoothStep _ _)).sub
    ((contDiff_smoothStep _ _).comp contDiff_neg)

/-- The profile `bendSide` is smooth. -/
theorem contDiff_bendSide : ContDiff ℝ ∞ bendSide :=
  (((contDiff_const.mul contDiff_id).mul contDiff_bendCap).add (contDiff_smoothStep _ _)).sub
    ((contDiff_smoothStep _ _).comp contDiff_neg)

/-- The profile `ballScale` is smooth. -/
theorem contDiff_ballScale : ContDiff ℝ ∞ ballScale := by
  have h1 : ContDiff ℝ ∞ (smoothStep (1 / 8) (1 / 4)) := contDiff_smoothStep _ _
  have h2 : ContDiff ℝ ∞ fun t : ℝ => smoothStep (1 / 8) (1 / 4) (-t) := h1.comp contDiff_neg
  exact (((contDiff_const.sub h1).sub h2).div_const 8).add ((h1.sub h2).mul contDiff_fun_id)

/-- The profile `bendCap` is even. -/
theorem bendCap_neg (t : ℝ) : bendCap (-t) = bendCap t := by
  unfold bendCap
  rw [neg_neg]
  ring

/-- The profile `bendSide` is odd. -/
theorem bendSide_neg (t : ℝ) : bendSide (-t) = -bendSide t := by
  unfold bendSide
  rw [bendCap_neg, neg_neg]
  ring

/-- The profile `ballScale` is even. -/
theorem ballScale_neg (t : ℝ) : ballScale (-t) = ballScale t := by
  simp only [ballScale, neg_neg]
  ring

/-- The profile `bendCap` is `1` near `0`. -/
theorem bendCap_of_abs_le {t : ℝ} (h : |t| ≤ 1 / 4) : bendCap t = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  unfold bendCap
  rw [smoothStep_of_le quarter_lt_half h2, smoothStep_of_le quarter_lt_half (by linarith)]
  ring

/-- The profile `bendCap` vanishes away from `0`. -/
theorem bendCap_of_le_abs {t : ℝ} (h : 1 / 2 ≤ |t|) : bendCap t = 0 := by
  unfold bendCap
  rcases le_abs.1 h with h1 | h1
  · rw [smoothStep_of_ge quarter_lt_half h1, smoothStep_of_le quarter_lt_half (by linarith)]
    ring
  · rw [smoothStep_of_le quarter_lt_half (by linarith), smoothStep_of_ge quarter_lt_half h1]
    ring

/-- The profile `bendCap` is nonnegative. -/
theorem bendCap_nonneg (t : ℝ) : 0 ≤ bendCap t := by
  rcases le_total 0 t with h | h
  · rw [bendCap_of_nonneg h]
    linarith [smoothStep_le_one (1 / 4) (1 / 2) t]
  · rw [← bendCap_neg, bendCap_of_nonneg (neg_nonneg.2 h)]
    linarith [smoothStep_le_one (1 / 4) (1 / 2) (-t)]

/-- The profile `bendCap` is at most `1`. -/
theorem bendCap_le_one (t : ℝ) : bendCap t ≤ 1 := by
  unfold bendCap
  linarith [smoothStep_nonneg (1 / 4) (1 / 2) t, smoothStep_nonneg (1 / 4) (1 / 2) (-t)]

/-- The profile `bendCap` decreases on the nonnegative reals. -/
theorem antitoneOn_bendCap : AntitoneOn bendCap (Ici 0) := by
  intro a ha b hb hab
  rw [bendCap_of_nonneg ha, bendCap_of_nonneg hb]
  linarith [monotone_smoothStep quarter_lt_half hab]

/-- The profile `bendSide` is linear near `0`. -/
theorem bendSide_of_abs_le {t : ℝ} (h : |t| ≤ 1 / 4) : bendSide t = 2 * t := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  unfold bendSide
  rw [bendCap_of_abs_le h, smoothStep_of_le quarter_lt_half h2,
    smoothStep_of_le quarter_lt_half (by linarith)]
  ring

/-- The profile `bendSide` is `1` from `1 / 2` on. -/
theorem bendSide_of_ge {t : ℝ} (h : 1 / 2 ≤ t) : bendSide t = 1 := by
  unfold bendSide
  rw [bendCap_of_le_abs (h.trans (le_abs_self t)), smoothStep_of_ge quarter_lt_half h,
    smoothStep_of_le quarter_lt_half (by linarith)]
  ring

/-- The profile `bendSide` is `-1` up to `-1 / 2`. -/
theorem bendSide_of_le {t : ℝ} (h : t ≤ -1 / 2) : bendSide t = -1 := by
  have h1 : bendSide (-t) = 1 := bendSide_of_ge (by linarith)
  rw [bendSide_neg] at h1
  linarith

/-- The profile `bendSide` is positive on the positive reals. -/
theorem bendSide_pos {t : ℝ} (h : 0 < t) : 0 < bendSide t := by
  rw [bendSide_of_nonneg h.le]
  have h0 := smoothStep_nonneg (1 / 4) (1 / 2) t
  rcases (smoothStep_le_one (1 / 4) (1 / 2) t).lt_or_eq with h1 | h1
  · have h2 : 0 < 2 * t * (1 - smoothStep (1 / 4) (1 / 2) t) :=
      mul_pos (by linarith) (by linarith)
    linarith
  · rw [h1]
    norm_num

/-- The side profile is nonnegative on `[0, ∞)`. -/
theorem bendSide_nonneg {t : ℝ} (h : 0 ≤ t) : 0 ≤ bendSide t := by
  rcases h.eq_or_lt with rfl | h
  · rw [bendSide_of_abs_le (by norm_num)]
    norm_num
  · exact (bendSide_pos h).le

/-- The side profile is at most one on `[0, ∞)`. -/
theorem bendSide_le_one {t : ℝ} (h : 0 ≤ t) : bendSide t ≤ 1 := by
  rcases le_total t (1 / 2) with h1 | h1
  · rw [bendSide_of_nonneg h]
    have h2 := smoothStep_le_one (1 / 4) (1 / 2) t
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 2 * t) (sub_nonneg.2 h2)]
  · exact (bendSide_of_ge h1).le

/-- The profile `bendSide` has absolute value at most `1`. -/
theorem abs_bendSide_le_one (t : ℝ) : |bendSide t| ≤ 1 := by
  rcases le_total 0 t with h | h
  · rw [abs_le]
    exact ⟨by linarith [bendSide_nonneg h], bendSide_le_one h⟩
  · have h1 := neg_nonneg.2 h
    have h2 := bendSide_nonneg h1
    have h3 := bendSide_le_one h1
    rw [bendSide_neg] at h2 h3
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩

/-- The profile `bendSide` increases on the nonnegative reals. -/
theorem monotoneOn_bendSide : MonotoneOn bendSide (Ici 0) := by
  intro a ha b hb hab
  have ha0 : (0 : ℝ) ≤ a := ha
  rcases le_total b (1 / 2) with h | h
  · rw [bendSide_of_nonneg ha, bendSide_of_nonneg hb]
    have h1 := monotone_smoothStep quarter_lt_half hab
    have h2 := smoothStep_le_one (1 / 4) (1 / 2) b
    nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 h2),
      mul_nonneg (sub_nonneg.2 h1) (by linarith : (0 : ℝ) ≤ 1 - 2 * a)]
  · rw [bendSide_of_ge h]
    exact bendSide_le_one ha

/-- The Wronskian of the two bend profiles: `σ' c - σ c' = 2 c² + s' t + s' (-t)`. -/
theorem deriv_bendSide_mul_sub (t : ℝ) :
    deriv bendSide t * bendCap t - bendSide t * deriv bendCap t =
      2 * bendCap t ^ 2 + deriv (smoothStep (1 / 4) (1 / 2)) t
        + deriv (smoothStep (1 / 4) (1 / 2)) (-t) := by
  have hs : ∀ x, HasDerivAt (smoothStep (1 / 4) (1 / 2))
      (deriv (smoothStep (1 / 4) (1 / 2)) x) x := fun x =>
    ((contDiff_smoothStep _ _).differentiable (by simp) x).hasDerivAt
  have hn : HasDerivAt (fun u : ℝ => smoothStep (1 / 4) (1 / 2) (-u))
      (deriv (smoothStep (1 / 4) (1 / 2)) (-t) * -1) t := (hs (-t)).comp t (hasDerivAt_neg' t)
  have hc : HasDerivAt bendCap (0 - deriv (smoothStep (1 / 4) (1 / 2)) t
      - deriv (smoothStep (1 / 4) (1 / 2)) (-t) * -1) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub (hs t)).sub hn
  have hσ : HasDerivAt bendSide (2 * 1 * bendCap t
      + 2 * t * (0 - deriv (smoothStep (1 / 4) (1 / 2)) t
        - deriv (smoothStep (1 / 4) (1 / 2)) (-t) * -1)
      + deriv (smoothStep (1 / 4) (1 / 2)) t
      - deriv (smoothStep (1 / 4) (1 / 2)) (-t) * -1) t :=
    ((((hasDerivAt_id t).const_mul 2).mul hc).add (hs t)).sub hn
  have hc1 : bendCap t = 1 - smoothStep (1 / 4) (1 / 2) t - smoothStep (1 / 4) (1 / 2) (-t) :=
    rfl
  have hσ1 : bendSide t = 2 * t * bendCap t + smoothStep (1 / 4) (1 / 2) t
      - smoothStep (1 / 4) (1 / 2) (-t) := rfl
  have h1 : smoothStep (1 / 4) (1 / 2) (-t) * deriv (smoothStep (1 / 4) (1 / 2)) t = 0 := by
    rcases lt_or_ge t (1 / 4) with h | h
    · rw [deriv_smoothStep_of_lt quarter_lt_half h, mul_zero]
    · rw [smoothStep_of_le quarter_lt_half (by linarith : -t ≤ 1 / 4), zero_mul]
  have h2 : smoothStep (1 / 4) (1 / 2) t * deriv (smoothStep (1 / 4) (1 / 2)) (-t) = 0 := by
    rcases lt_or_ge t (1 / 4) with h | h
    · rw [smoothStep_of_le quarter_lt_half h.le, zero_mul]
    · rw [deriv_smoothStep_of_lt quarter_lt_half (by linarith : -t < 1 / 4), mul_zero]
  rw [hc.deriv, hσ.deriv, hσ1]
  linear_combination (deriv (smoothStep (1 / 4) (1 / 2)) t
    + deriv (smoothStep (1 / 4) (1 / 2)) (-t)) * hc1 - 2 * h1 - 2 * h2

/-- The quantity that makes the cube tube an immersion: for `R > 0`,
`R (σ' c - σ c') + t σ > 0`. -/
theorem bend_det_pos (t : ℝ) {R : ℝ} (hR : 0 < R) :
    0 < R * (deriv bendSide t * bendCap t - bendSide t * deriv bendCap t) + t * bendSide t := by
  rw [deriv_bendSide_mul_sub t]
  have hp := deriv_smoothStep_nonneg quarter_lt_half t
  have hq := deriv_smoothStep_nonneg quarter_lt_half (-t)
  have hc := sq_nonneg (bendCap t)
  rcases lt_trichotomy t 0 with h | rfl | h
  · have h1 := bendSide_pos (neg_pos.2 h)
    rw [bendSide_neg] at h1
    have h2 : 0 < t * bendSide t := mul_pos_of_neg_of_neg h (by linarith)
    have h3 : 0 ≤ R * (2 * bendCap t ^ 2 + deriv (smoothStep (1 / 4) (1 / 2)) t
        + deriv (smoothStep (1 / 4) (1 / 2)) (-t)) := mul_nonneg hR.le (by linarith)
    linarith
  · rw [bendCap_of_abs_le (by norm_num), zero_mul, add_zero]
    exact mul_pos hR (by linarith)
  · have h2 : 0 < t * bendSide t := mul_pos h (bendSide_pos h)
    have h3 : 0 ≤ R * (2 * bendCap t ^ 2 + deriv (smoothStep (1 / 4) (1 / 2)) t
        + deriv (smoothStep (1 / 4) (1 / 2)) (-t)) := mul_nonneg hR.le (by linarith)
    linarith

/-- On `[0, ∞)` the scale `B` is `(1 - s t) / 8 + s t * t`, with `s` the step from `1/8` to
`1/4`. -/
theorem ballScale_of_nonneg {t : ℝ} (h : 0 ≤ t) :
    ballScale t = (1 - smoothStep (1 / 8) (1 / 4) t) / 8 + smoothStep (1 / 8) (1 / 4) t * t := by
  have h0 : smoothStep (1 / 8) (1 / 4) (-t) = 0 :=
    smoothStep_of_le (by norm_num) (by linarith)
  simp only [ballScale, h0, sub_zero]

/-- The scale `B` depends on `|t|` only. -/
theorem ballScale_abs (t : ℝ) : ballScale |t| = ballScale t := by
  rcases abs_cases t with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]
  · rw [h, ballScale_neg]

/-- The profile `ballScale` is the absolute value away from `0`. -/
theorem ballScale_of_le_abs {t : ℝ} (h : 1 / 4 ≤ |t|) : ballScale t = |t| := by
  rw [← ballScale_abs, ballScale_of_nonneg (abs_nonneg t),
    smoothStep_of_ge (by norm_num) h]
  ring

/-- The profile `ballScale` is constant near `0`. -/
theorem ballScale_of_abs_le {t : ℝ} (h : |t| ≤ 1 / 8) : ballScale t = 1 / 8 := by
  rw [← ballScale_abs, ballScale_of_nonneg (abs_nonneg t),
    smoothStep_of_le (by norm_num) h]
  ring

/-- The profile `ballScale` is at least `1 / 8`. -/
theorem one_eighth_le_ballScale (t : ℝ) : 1 / 8 ≤ ballScale t := by
  rcases le_total |t| (1 / 8) with h | h
  · exact (ballScale_of_abs_le h).ge
  · rw [← ballScale_abs, ballScale_of_nonneg (abs_nonneg t)]
    nlinarith [smoothStep_nonneg (1 / 8) (1 / 4) |t|]

/-- The profile `ballScale` increases on the nonnegative reals. -/
theorem monotoneOn_ballScale : MonotoneOn ballScale (Ici 0) := by
  intro x hx y hy hxy
  rw [mem_Ici] at hx hy
  rcases le_total x (1 / 8) with h | h
  · rw [ballScale_of_abs_le (by rwa [abs_of_nonneg hx]), ballScale_of_nonneg hy]
    have h0 := smoothStep_nonneg (1 / 8) (1 / 4) y
    rcases le_total y (1 / 8) with hy8 | hy8
    · rw [smoothStep_of_le (by norm_num) hy8]
      norm_num
    · nlinarith
  · rw [ballScale_of_nonneg hx, ballScale_of_nonneg hy]
    have h0 := smoothStep_nonneg (1 / 8) (1 / 4) y
    have hm : smoothStep (1 / 8) (1 / 4) x ≤ smoothStep (1 / 8) (1 / 4) y :=
      monotone_smoothStep (by norm_num) hxy
    nlinarith

/-- The profile `ballScale` is at most `1 / 4` up to `1 / 4`. -/
theorem ballScale_le_of_abs_le {t : ℝ} (h : |t| ≤ 1 / 4) : ballScale t ≤ 1 / 4 := by
  rw [← ballScale_abs]
  have h4 : ballScale (1 / 4) = 1 / 4 := by
    rw [ballScale_of_le_abs (le_abs_self _), abs_of_nonneg (by norm_num)]
  rw [← h4]
  exact monotoneOn_ballScale (mem_Ici.2 (abs_nonneg t)) (mem_Ici.2 (by norm_num)) h

/-- On `(0, ∞)` the derivative of the scale `B` is nonnegative. -/
theorem deriv_ballScale_nonneg_of_pos {t : ℝ} (h : 0 < t) : 0 ≤ deriv ballScale t := by
  rw [← derivWithin_of_mem_nhds (Ici_mem_nhds h)]
  exact monotoneOn_ballScale.derivWithin_nonneg

/-- The derivative of `ballScale` has the sign of the variable. -/
theorem mul_deriv_ballScale_nonneg (t : ℝ) : 0 ≤ t * deriv ballScale t := by
  rcases lt_trichotomy t 0 with h | h | h
  · have hev : ballScale = fun x => ballScale (-x) := funext fun x => (ballScale_neg x).symm
    have hd : deriv ballScale t = -deriv ballScale (-t) := by
      conv_lhs => rw [hev]
      exact deriv_comp_neg ballScale t
    rw [hd]
    have := deriv_ballScale_nonneg_of_pos (neg_pos.2 h)
    nlinarith
  · rw [h, zero_mul]
  · exact mul_nonneg h.le (deriv_ballScale_nonneg_of_pos h)

end CGP.UnitBall
