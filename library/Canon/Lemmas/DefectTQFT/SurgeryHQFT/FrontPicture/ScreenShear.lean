/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.SmoothSaturation
import Canon.Lemmas.Analysis.SmoothTransitionConcave

/-!
# Saturated shears of the screen

A point of space has a depth towards the viewer, a place across and a height.  A screen shear
adds to one of the two screen coordinates a saturated linear form of the depth and the other
coordinate, faded out by the depth.  So it keeps the depth, is a diffeomorphism of space whose
inverse has the opposite rate, is linear near the origin and the identity far out in depth.  Along
a line through the origin the sheared coordinate is linear plus a saturation, so it turns at most
once, and the comparison of two lines is between those before and after the shear.

## Main definitions

* `RibbonGraphB.ScreenShear`: a shear, and `RibbonGraphB.ScreenShear.move` at a rate.

## Main results

* `RibbonGraphB.ScreenShear.move_move_neg`: the inverse.
* `Real.smoothSaturation.exists_share`: a difference of saturations is a share of the difference.
* `Real.smoothSaturation.exists_turn`: a line plus a saturation turns once, without degeneracy.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Real.smoothSaturation

/-- A difference of saturations is a share of the difference. -/
theorem exists_share (η a b : ℝ) :
    ∃ θ ∈ Icc (0 : ℝ) 1, smoothSaturation η a - smoothSaturation η b = θ * (a - b) := by
  rcases eq_or_ne a b with rfl | hab
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by ring⟩
  rcases lt_or_gt_of_ne hab with h | h
  · obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope (smoothSaturation η) (saturationSlope η) h
      (contDiff η).continuous.continuousOn fun x _ => hasDerivAt η x
    refine ⟨_, slope_mem η c, ?_⟩
    rw [hc, eq_comm, div_mul_eq_mul_div, div_eq_iff (sub_ne_zero.2 h.ne')]
    ring
  · obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope (smoothSaturation η) (saturationSlope η) h
      (contDiff η).continuous.continuousOn fun x _ => hasDerivAt η x
    refine ⟨_, slope_mem η c, ?_⟩
    rw [hc, div_mul_cancel₀ _ (sub_ne_zero.2 h.ne')]

/-- **Two lines plus saturations keep the order** that they have before and after. -/
theorem line_lt {A A' B B' : ℝ} (h₀ : A < A') (h₁ : A + B < A' + B') (η : ℝ) {x : ℝ}
    (hx : 0 < x) :
    A * x + smoothSaturation η (B * x) < A' * x + smoothSaturation η (B' * x) := by
  obtain ⟨θ, hθ, e⟩ := exists_share η (B' * x) (B * x)
  have h : 0 < A' - A + θ * (B' - B) := by
    rcases le_total B B' with hB | hB
    · linarith [mul_nonneg hθ.1 (sub_nonneg.2 hB)]
    · linarith [mul_le_of_le_one_left (sub_nonneg.2 hB) hθ.2]
  linarith [mul_pos hx h]

/-- The derivative of a line plus a saturation. -/
theorem hasDerivAt_line (η a b x : ℝ) :
    HasDerivAt (fun x => a * x + smoothSaturation η (b * x))
      (a + b * saturationSlope η (b * x)) x :=
  (((hasDerivAt_id x).const_mul a).add
    ((hasDerivAt η (b * x)).comp x ((hasDerivAt_id x).const_mul b))).congr_deriv (by
      simp [mul_comm])

/-- The slope strictly inside the transition. -/
theorem hasDerivAt_slope {η u : ℝ} (hη : 0 < η) (hu : η < u) :
    HasDerivAt (saturationSlope η)
      (-(deriv smoothTransition ((u - η) / (2 * η)) / (2 * η))) u := by
  refine HasDerivAt.congr_of_eventuallyEq ?_ ((lt_mem_nhds (show -η < u by linarith)).mono
    fun v hv => slope_eq hη hv.le)
  exact ((((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp u
    (((hasDerivAt_id u).sub_const η).div_const (2 * η))).const_sub 1).congr_deriv (by
      simp [div_eq_mul_inv])

/-- Outside the transition the slope is `0` or `1`. -/
theorem mem_transition {η u : ℝ} (hη : 0 < η) (h₀ : saturationSlope η u ≠ 0)
    (h₁ : saturationSlope η u ≠ 1) : |u| ∈ Ioo η (3 * η) :=
  ⟨not_le.1 fun h => h₁ (slope_eq_one hη h), not_le.1 fun h => h₀ (slope_eq_zero hη h)⟩

/-- The slope decreases strictly in the transition. -/
theorem slope_strictAntiOn {η : ℝ} (hη : 0 < η) :
    StrictAntiOn (saturationSlope η) (Icc η (3 * η)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    (f' := fun u => -(deriv smoothTransition ((u - η) / (2 * η)) / (2 * η)))
    (contDiff_slope η).continuous.continuousOn ?_ ?_ <;> rw [interior_Icc]
  · exact fun u hu => (hasDerivAt_slope hη hu.1).hasDerivWithinAt
  · intro u hu
    exact neg_neg_of_pos (div_pos (smoothTransition.deriv_pos_of_mem_Ioo
      (div_pos (sub_pos.2 hu.1) (by linarith)) ((div_lt_one (by linarith)).2 (by linarith [hu.2])))
      (by linarith))

/-- The slope is antitone on the positive side. -/
theorem slope_antitoneOn {η : ℝ} (hη : 0 < η) : AntitoneOn (saturationSlope η) (Ici 0) := by
  intro u hu v hv huv
  have h₀ : (0 : ℝ) ≤ u := hu
  have h₁ : (0 : ℝ) ≤ v := hv
  rw [slope_eq hη (by linarith), slope_eq hη (by linarith)]
  exact sub_le_sub_left (smoothTransition.monotone
    ((div_le_div_iff_of_pos_right (by linarith)).2 (by linarith))) 1

/-- **A line plus a saturation turns once**, without degeneracy, when its slopes before and after
have opposite signs; before the turn it runs as at the origin. -/
theorem exists_turn {η a b : ℝ} (hη : 0 < η) (h : a * (a + b) < 0) :
    ∃ x₀ : ℝ, x₀ * |b| ∈ Ioo η (3 * η) ∧ a + b * saturationSlope η (b * x₀) = 0 ∧
      iteratedDeriv 2 (fun x => a * x + smoothSaturation η (b * x)) x₀ ≠ 0 ∧
      (∀ x, 0 ≤ x → x < x₀ → 0 < (a + b) * (a + b * saturationSlope η (b * x))) ∧
      ∀ x, x₀ < x → 0 < a * (a + b * saturationSlope η (b * x)) := by
  have hb : b ≠ 0 := fun hb => by
    rw [hb, add_zero] at h
    exact (mul_self_nonneg a).not_gt h
  have hs : ∀ x, saturationSlope η (b * x) = saturationSlope η (|b| * x) := fun x => by
    rcases abs_choice b with e | e <;> rw [e]
    rw [neg_mul, slope_neg]
  set q := -a / b with hq
  have hqm : q ∈ Ioo (0 : ℝ) 1 := by
    rcases lt_or_gt_of_ne hb with hb' | hb'
    · have ha : 0 < a := by nlinarith
      exact ⟨div_pos_of_neg_of_neg (by linarith) hb',
        (div_lt_one_of_neg hb').2 (by nlinarith)⟩
    · have ha : a < 0 := by nlinarith
      exact ⟨div_pos (by linarith) hb', (div_lt_one hb').2 (by nlinarith)⟩
  obtain ⟨u₀, hu₀, e₀⟩ : q ∈ saturationSlope η '' Icc η (3 * η) := by
    refine intermediate_value_Icc' (by linarith) (contDiff_slope η).continuous.continuousOn ?_
    rw [slope_eq_one hη (u := η) (abs_of_pos hη).le,
      slope_eq_zero hη (u := 3 * η) (le_abs_self _)]
    exact Ioo_subset_Icc_self hqm
  have hm : |u₀| ∈ Ioo η (3 * η) := mem_transition hη (e₀.trans_ne hqm.1.ne')
    (e₀.trans_ne hqm.2.ne)
  rw [abs_of_pos (hη.trans_le hu₀.1)] at hm
  have hb' : 0 < |b| := abs_pos.2 hb
  refine ⟨u₀ / |b|, by rwa [div_mul_cancel₀ _ hb'.ne'], ?_, ?_, fun x hx₀ hx => ?_,
    fun x hx => ?_⟩
  · rw [hs, mul_div_cancel₀ _ hb'.ne', e₀, hq]
    field_simp
    ring
  · rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun x => a * x + smoothSaturation η (b * x)) =
        fun x => a + b * saturationSlope η (|b| * x) from
        funext fun x => (hasDerivAt_line η a b x).deriv.trans (by rw [hs])]
    have hd : HasDerivAt (fun x => a + b * saturationSlope η (|b| * x))
        (b * (-(deriv smoothTransition ((u₀ - η) / (2 * η)) / (2 * η)) * |b|)) (u₀ / |b|) :=
      ((((hasDerivAt_slope hη hm.1).comp_of_eq (u₀ / |b|) ((hasDerivAt_id _).const_mul |b|)
        (by simp [mul_div_cancel₀ _ hb'.ne'])).const_mul b).const_add a).congr_deriv (by simp)
    rw [hd.deriv]
    exact mul_ne_zero hb (mul_ne_zero (neg_ne_zero.2 (div_ne_zero
      (smoothTransition.deriv_pos_of_mem_Ioo (div_pos (sub_pos.2 hm.1) (by linarith))
        ((div_lt_one (by linarith)).2 (by linarith [hm.2]))).ne' (by linarith))) hb'.ne')
  · have hx' : |b| * x < u₀ := by rwa [mul_comm, ← lt_div_iff₀ hb']
    have hlt : q < saturationSlope η (|b| * x) := by
      rcases le_or_gt (|b| * x) η with hle | hle
      · rw [slope_eq_one hη (by rwa [abs_of_nonneg (mul_nonneg hb'.le hx₀)])]
        exact hqm.2
      · exact e₀ ▸ slope_strictAntiOn hη ⟨hle.le, hx'.le.trans hu₀.2⟩ hu₀ hx'
    rw [hs, show a + b * saturationSlope η (|b| * x) =
      b * (saturationSlope η (|b| * x) - q) by rw [hq]; field_simp; ring,
      show (a + b) * (b * (saturationSlope η (|b| * x) - q)) =
        ((a + b) * b) * (saturationSlope η (|b| * x) - q) by ring]
    exact mul_pos (by nlinarith [sq_nonneg (a + b)]) (sub_pos.2 hlt)
  · have hx' : u₀ < |b| * x := by rwa [mul_comm, ← div_lt_iff₀ hb']
    have hlt : saturationSlope η (|b| * x) < q := by
      rcases le_or_gt (3 * η) (|b| * x) with hle | hle
      · rw [slope_eq_zero hη (hle.trans (le_abs_self _))]
        exact hqm.1
      · exact e₀ ▸ slope_strictAntiOn hη hu₀ ⟨(hm.1.trans hx').le, hle.le⟩ hx'
    rw [hs, show a + b * saturationSlope η (|b| * x) =
      b * (saturationSlope η (|b| * x) - q) by rw [hq]; field_simp; ring,
      show a * (b * (saturationSlope η (|b| * x) - q)) =
        -(a * b) * (q - saturationSlope η (|b| * x)) by ring]
    exact mul_pos (by nlinarith [sq_nonneg a]) (sub_pos.2 hlt)

end Real.smoothSaturation

namespace RibbonGraphB

/-- A shear of the screen. -/
structure ScreenShear where
  /-- Whether the height is moved; else the place across is. -/
  up : Bool
  /-- The coefficients of the depth and of the coordinate that stays. -/
  form : ℝ × ℝ
  /-- The range in which the form is not saturated. -/
  width : ℝ
  /-- The depth up to which nothing is faded. -/
  reach : ℝ

namespace ScreenShear

variable (S : ScreenShear)

/-- One up to the depth `ξ` and zero from twice that on. -/
def fade (ξ x : ℝ) : ℝ :=
  1 - Real.smoothTransition ((x ^ 2 / ξ ^ 2 - 1) / 3)

theorem fade_mem (ξ x : ℝ) : fade ξ x ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one _), sub_le_self _ (Real.smoothTransition.nonneg _)⟩

theorem fade_eq_one {ξ x : ℝ} (hξ : 0 < ξ) (h : |x| ≤ ξ) : fade ξ x = 1 := by
  rw [fade, Real.smoothTransition.zero_of_nonpos, sub_zero]
  refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ((div_le_one (by positivity)).2 ?_))
    (by norm_num)
  rw [← sq_abs x]
  exact pow_le_pow_left₀ (abs_nonneg x) h 2

theorem fade_eq_zero {ξ x : ℝ} (hξ : 0 < ξ) (h : 2 * ξ ≤ |x|) : fade ξ x = 0 := by
  have h4 : 4 ≤ x ^ 2 / ξ ^ 2 := by
    rw [le_div_iff₀ (by positivity), ← sq_abs x]
    nlinarith
  rw [fade, Real.smoothTransition.one_of_one_le, sub_self]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
  linarith

theorem contDiff_fade (ξ : ℝ) : ContDiff ℝ ∞ (fade ξ) := by
  unfold fade
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((((contDiff_id.pow 2).div_const _).sub contDiff_const).div_const _))

/-- The way gone at the full rate, from the depth and the coordinate that stays. -/
def way (x o : ℝ) : ℝ :=
  fade S.reach x * Real.smoothSaturation S.width (S.form.1 * x + S.form.2 * o)

/-- **The shear** at a rate. -/
def move (r : ℝ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  bif S.up then (v.1, v.2.1, v.2.2 + r * S.way v.1 v.2.1)
    else (v.1, v.2.1 + r * S.way v.1 v.2.2, v.2.2)

@[simp] theorem move_fst (r : ℝ) (v : ℝ × ℝ × ℝ) : (S.move r v).1 = v.1 := by
  unfold move
  cases S.up <;> rfl

theorem move_zero (v : ℝ × ℝ × ℝ) : S.move 0 v = v := by
  unfold move
  cases S.up <;> simp

/-- **The inverse** has the opposite rate. -/
theorem move_move_neg (r : ℝ) (v : ℝ × ℝ × ℝ) : S.move r (S.move (-r) v) = v := by
  unfold move
  cases S.up <;> simp

theorem move_neg_move (r : ℝ) (v : ℝ × ℝ × ℝ) : S.move (-r) (S.move r v) = v := by
  simpa using S.move_move_neg (-r) v

theorem contDiff_way : ContDiff ℝ ∞ fun p : ℝ × ℝ => S.way p.1 p.2 := by
  unfold way
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => S.form.1 * p.1 + S.form.2 * p.2 := by fun_prop
  exact ((contDiff_fade S.reach).comp contDiff_fst).mul
    ((Real.smoothSaturation.contDiff S.width).comp h)

theorem contDiff_move : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => S.move p.1 p.2 := by
  have hv : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => p.2 := contDiff_snd
  have hx := contDiff_fst.comp hv
  have hy := contDiff_fst.comp (contDiff_snd.comp hv)
  have hz := contDiff_snd.comp (contDiff_snd.comp hv)
  have hw : ∀ f g : ℝ × ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun p => S.way (f p) (g p) := fun f g hf hg =>
    S.contDiff_way.comp (f := fun p => (f p, g p)) (hf.prodMk hg)
  unfold move
  cases S.up
  · exact hx.prodMk ((hy.add (contDiff_fst.mul (hw _ _ hx hz))).prodMk hz)
  · exact hx.prodMk (hy.prodMk (hz.add (contDiff_fst.mul (hw _ _ hx hy))))

theorem contDiff_move_apply (r : ℝ) : ContDiff ℝ ∞ (S.move r) :=
  S.contDiff_move.comp (contDiff_const.prodMk contDiff_id)

theorem bijective_fderiv_move (r : ℝ) (v : ℝ × ℝ × ℝ) :
    Function.Bijective (fderiv ℝ (S.move r) v) := by
  have h : ∀ r w, fderiv ℝ (fun u => S.move r (S.move (-r) u)) w =
      ContinuousLinearMap.id ℝ _ := fun r w => by
    simp only [move_move_neg, fderiv_fun_id]
  have hc := fun r u => (S.contDiff_move_apply r).differentiable (by simp) u
  refine ⟨fun a b e => ?_, fun a => ⟨fderiv ℝ (S.move (-r)) (S.move r v) a, ?_⟩⟩
  · have h' := h (-r) v
    rw [neg_neg, fderiv_fun_comp v (hc _ _) (hc _ _)] at h'
    simpa [← ContinuousLinearMap.comp_apply, h'] using
      congrArg (fderiv ℝ (S.move (-r)) (S.move r v)) e
  · have h' := h r (S.move r v)
    rw [fderiv_fun_comp (S.move r v) (hc _ _) (hc _ _), move_neg_move] at h'
    simpa using congrArg (fun f => f a) h'

/-- Far out in depth nothing moves. -/
theorem move_of_reach {v : ℝ × ℝ × ℝ} (hS : 0 < S.reach) (h : 2 * S.reach ≤ |v.1|) (r : ℝ) :
    S.move r v = v := by
  unfold move way
  cases S.up <;> simp [fade_eq_zero hS h]

/-- Near the origin the way is the form. -/
theorem way_of_small {x o : ℝ} (hw : 0 < S.width) (hS : 0 < S.reach) (hx : |x| ≤ S.reach)
    (ho : |S.form.1 * x + S.form.2 * o| ≤ S.width) :
    S.way x o = S.form.1 * x + S.form.2 * o := by
  rw [way, fade_eq_one hS hx, Real.smoothSaturation.of_abs_le hw ho, one_mul]

theorem abs_way_le (hw : 0 < S.width) (x o : ℝ) : |S.way x o| ≤ 2 * S.width := by
  rw [way, abs_mul, abs_of_nonneg (fade_mem _ _).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (fade_mem _ _).2).trans
    (Real.smoothSaturation.abs_le hw _)

end ScreenShear

end RibbonGraphB

end
