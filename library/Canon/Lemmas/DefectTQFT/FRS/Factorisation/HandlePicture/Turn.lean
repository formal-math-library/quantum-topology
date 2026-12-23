/-
Legs whose heights turn at most once.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandlePicture.Cap
import Canon.Lemmas.Skein.SmoothTransitionHalf

/-!
# Legs with at most one turn

A direction for each of the two legs of the picture of the handle: the upper leg descends all
along, and the lower one, whose direction is flattest over the depth `11/20`, has a single lowest
point shortly after it, where it runs inwards, and rises from there to its coupon.

## Main definitions

* `DefectTQFT.FRS.turnCot b t`: the cotangent of the direction of the leg `b` at the depth `t`.

## Main results

* `DefectTQFT.FRS.isLegCot_turnCot`: these are directions of legs.
* `DefectTQFT.FRS.deriv_legHeight_upper`: the upper leg descends.
* `DefectTQFT.FRS.exists_lowerTurn`: the turn of the lower leg.
* `DefectTQFT.FRS.legHeight_lower_mem`: the lower leg stays under its coupon.
-/

open Set Real Filter
open scoped ContDiff Topology
open MonotoneInterpolation (switch switch_of_le switch_of_ge switch_nonneg switch_le_one
  contDiff_switch monotone_switch deriv_switch_nonneg)

noncomputable section

namespace DefectTQFT.FRS

variable {r : ℝ → ℝ}

/-- The tangent of the angle of the lower leg over the chord, beyond its bend. -/
def turnTan (t : ℝ) : ℝ :=
  1 / 60 + 32 / 5 * (t - 11 / 20) ^ 2

/-- Directions of the legs whose heights turn at most once. -/
def turnCot (b : Bool) (t : ℝ) : ℝ :=
  if b then 4 / 3 * switch (1 / 2) (3 / 4) t else switch (1 / 4) (1 / 2) t / turnTan t

/-- The slope of the height of the lower leg beyond its bend. -/
def turnSlope (t : ℝ) : ℝ :=
  64 / 5 * (t - 11 / 20) * ((1 - t) * cos (arctan (turnTan t)) ^ 3 + 2 * t / 5) -
    turnTan t * (cos (arctan (turnTan t)) - 2 / 5)

theorem turnTan_pos (t : ℝ) : 0 < turnTan t := by
  unfold turnTan
  positivity

theorem hasDerivAt_turnTan (t : ℝ) : HasDerivAt turnTan (64 / 5 * (t - 11 / 20)) t :=
  ((((hasDerivAt_id t).sub_const (11 / 20)).pow 2).const_mul (32 / 5)).const_add (1 / 60)
    |>.congr_deriv (by simp; ring)

/-- Beyond the bend the cotangent is the reciprocal of `turnTan`. -/
theorem turnCot_false_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) : turnCot false t = (turnTan t)⁻¹ := by
  rw [turnCot, if_neg Bool.false_ne_true, switch_of_ge (by norm_num) ht, one_div]

/-- The switch of the lower leg is at most a half up to the middle of its bend. -/
theorem lowerSwitch_le_half {t : ℝ} (ht : t ≤ 3 / 8) : switch (1 / 4) (1 / 2) t ≤ 1 / 2 := by
  refine (monotone_switch (by norm_num) ht).trans_eq ?_
  rw [switch, show ((3 / 8 : ℝ) - 1 / 4) / (1 / 2 - 1 / 4) = 1 / 2 by norm_num,
    Skein.smoothTransition_half]

/-- The switch of the lower leg is at least a half beyond the middle of its bend. -/
theorem half_le_lowerSwitch {t : ℝ} (ht : 3 / 8 ≤ t) : 1 / 2 ≤ switch (1 / 4) (1 / 2) t := by
  refine le_of_eq_of_le ?_ (monotone_switch (by norm_num) ht)
  rw [switch, show ((3 / 8 : ℝ) - 1 / 4) / (1 / 2 - 1 / 4) = 1 / 2 by norm_num,
    Skein.smoothTransition_half]

/-- The lower leg is steep early on. -/
theorem turnCot_false_le_two {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 3)) : turnCot false t ≤ 2 := by
  rw [turnCot, if_neg Bool.false_ne_true, div_le_iff₀ (turnTan_pos t)]
  have h := lowerSwitch_le_half (t := t) (by linarith [ht.2])
  have hu : 1 / 4 ≤ turnTan t := by
    unfold turnTan
    nlinarith [ht.2]
  linarith

theorem isLegCot_turnCot (b : Bool) : IsLegCot b (turnCot b) := by
  cases b
  · refine ⟨?_, fun t ht => ?_, fun t _ => ?_, nofun, fun _ => ⟨?_, fun t ht => ?_, fun t ht => ?_⟩,
      fun _ t => turnCot_false_le_two⟩
    · show ContDiff ℝ ∞ fun t => switch (1 / 4) (1 / 2) t / turnTan t
      exact (contDiff_switch _ _).div
        (contDiff_const.add (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)))
        fun t => (turnTan_pos t).ne'
    · rw [turnCot, if_neg Bool.false_ne_true, switch_of_le (by norm_num) ht, zero_div]
    · rw [turnCot, if_neg Bool.false_ne_true]
      exact div_nonneg (switch_nonneg _ _ _) (turnTan_pos t).le
    · rw [turnCot_false_of_ge (by norm_num), turnTan]
      norm_num
    · rw [turnCot_false_of_ge (by linarith [ht.1]), le_inv_comm₀ (by norm_num) (turnTan_pos t),
        turnTan]
      nlinarith [ht.1, ht.2]
    · rw [turnCot_false_of_ge (by linarith [ht.1]), inv_mul_eq_div, le_div_iff₀ (turnTan_pos t),
        turnTan]
      nlinarith [mul_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 ht.2)]
  · refine ⟨?_, fun t ht => ?_, fun t _ => ?_, fun _ => ⟨?_, fun t _ => ?_⟩, nofun, nofun⟩
    · show ContDiff ℝ ∞ fun t => 4 / 3 * switch (1 / 2) (3 / 4) t
      exact contDiff_const.mul (contDiff_switch _ _)
    · rw [turnCot, if_pos rfl, switch_of_le (by norm_num) (by linarith), mul_zero]
    · rw [turnCot, if_pos rfl]
      exact mul_nonneg (by norm_num) (switch_nonneg _ _ _)
    · rw [turnCot, if_pos rfl, switch_of_ge (by norm_num) le_rfl, mul_one]
    · rw [turnCot, if_pos rfl]
      linarith [switch_le_one (1 / 2) (3 / 4) t]

/-! ### Derivatives of heights -/

/-- The derivative of the height of a leg. -/
theorem IsHandleRadius.hasDerivAt_legHeight (hr : IsHandleRadius r) {q : ℝ → ℝ} {q' t : ℝ}
    (hq : HasDerivAt q q' t) :
    HasDerivAt (fun t => (legPoint r (q t) t).2)
      (sin (cotAngle (q t)) * (r (cotAngle (q t)) - 1) +
        ((1 - t) * cos (cotAngle (q t)) +
            t * deriv (fun φ => r φ * sin φ) (cotAngle (q t))) *
          -(q' / (1 + q t ^ 2))) t := by
  have hφ : HasDerivAt (fun t => cotAngle (q t)) (-(q' / (1 + q t ^ 2))) t :=
    (hq.arctan.const_sub (π / 2)).congr_deriv (by ring)
  have hs : HasDerivAt (fun t => sin (cotAngle (q t)))
      (cos (cotAngle (q t)) * -(q' / (1 + q t ^ 2))) t := hφ.sin
  have hz : HasDerivAt (fun t => r (cotAngle (q t)) * sin (cotAngle (q t)))
      (deriv (fun φ => r φ * sin φ) (cotAngle (q t)) * -(q' / (1 + q t ^ 2))) t :=
    HasDerivAt.comp (h₂ := fun φ => r φ * sin φ) t
      (hr.differentiableAt_height (cotAngle (q t))).hasDerivAt hφ
  refine ((((hasDerivAt_id t).const_sub 1).mul hs).add ((hasDerivAt_id t).mul hz)).congr_deriv
    (by simp only [id]; ring) |>.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only [legPoint, id, Pi.add_apply, Pi.mul_apply]
  ring

/-- Up to the middle the slope of the line is nonnegative. -/
theorem IsHandleRadius.deriv_height_nonneg (hr : IsHandleRadius r) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ deriv (fun φ => r φ * sin φ) (cotAngle q) := by
  rcases hq.eq_or_lt with rfl | hq
  · have e : (fun φ => r φ * sin φ) = fun φ => (fun φ => r φ * sin φ) (π - φ) :=
      funext fun φ => by simp [hr.mirror]
    have h : deriv (fun φ => r φ * sin φ) (π / 2) =
        -deriv (fun φ => r φ * sin φ) (π - π / 2) := by
      conv_lhs => rw [e, deriv_comp_const_sub (f := fun φ => r φ * sin φ)]
    rw [cotAngle_zero]
    rw [show π - π / 2 = π / 2 by ring] at h
    linarith
  · refine (hr.rise _ ?_).le
    rw [cos_cotAngle]
    exact mul_pos hq (sin_cotAngle_pos q)

/-- A leg descends while it turns outwards. -/
theorem IsHandleRadius.deriv_legHeight_neg (hr : IsHandleRadius r) {q : ℝ → ℝ} {q' t : ℝ}
    (hq : HasDerivAt q q' t) (hq' : 0 ≤ q') (h0 : 0 ≤ q t) (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv (fun t => (legPoint r (q t) t).2) t < 0 := by
  rw [(hr.hasDerivAt_legHeight hq).deriv]
  have hs := mul_neg_of_pos_of_neg (sin_cotAngle_pos (q t))
    (sub_neg.2 (hr.mem (cotAngle (q t))).2)
  have hK : 0 ≤ (1 - t) * cos (cotAngle (q t)) +
      t * deriv (fun φ => r φ * sin φ) (cotAngle (q t)) :=
    add_nonneg (mul_nonneg (by linarith [ht.2])
      (by rw [cos_cotAngle]; exact mul_nonneg h0 (sin_cotAngle_pos _).le))
      (mul_nonneg ht.1 (hr.deriv_height_nonneg h0))
  have hd := mul_nonpos_of_nonneg_of_nonpos hK
    (neg_nonpos.2 (div_nonneg hq' (by positivity : (0 : ℝ) ≤ 1 + q t ^ 2)))
  linarith

/-- The upper leg descends all along. -/
theorem deriv_legHeight_upper (hr : IsHandleRadius r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (3 / 4)) :
    deriv (fun t => (legPoint r (turnCot true t) t).2) t < 0 := by
  have hq : HasDerivAt (turnCot true) (4 / 3 * deriv (switch (1 / 2) (3 / 4)) t) t :=
    ((((contDiff_switch _ _).differentiable (by simp)) t).hasDerivAt.const_mul (4 / 3))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [turnCot])
  exact hr.deriv_legHeight_neg hq
    (mul_nonneg (by norm_num) (deriv_switch_nonneg (by norm_num) t))
    ((isLegCot_turnCot true).nonneg t ht) ⟨ht.1, by linarith [ht.2]⟩

/-- The lower leg descends at least up to the depth `11/20`. -/
theorem deriv_legHeight_lower_neg (hr : IsHandleRadius r) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (11 / 20)) :
    deriv (fun t => (legPoint r (turnCot false t) t).2) t < 0 := by
  have hsw := ((contDiff_switch (1 / 4) (1 / 2)).differentiable (by simp) t).hasDerivAt
  have hq : HasDerivAt (turnCot false) ((deriv (switch (1 / 4) (1 / 2)) t * turnTan t -
      switch (1 / 4) (1 / 2) t * (64 / 5 * (t - 11 / 20))) / turnTan t ^ 2) t :=
    (hsw.div (hasDerivAt_turnTan t) (turnTan_pos t).ne')
      |>.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [turnCot])
  refine hr.deriv_legHeight_neg hq (div_nonneg (sub_nonneg.2 ?_) (sq_nonneg _))
    ((isLegCot_turnCot false).nonneg t ⟨ht.1, ?_⟩) ⟨ht.1, by linarith [ht.2]⟩
  · exact (mul_nonpos_of_nonneg_of_nonpos (switch_nonneg _ _ _) (by linarith [ht.2])).trans
      (mul_nonneg (deriv_switch_nonneg (by norm_num) t) (turnTan_pos t).le)
  · exact ht.2.trans (by simp only [legEnd, Bool.false_eq_true, if_false]; norm_num)

/-! ### The lower leg beyond its bend -/

/-- Beyond the bend the height is explicit, the line being straight there. -/
theorem legHeight_lower_eq (hr : IsHandleRadius r) {t : ℝ} (ht : t ∈ Ioo (1 / 2 : ℝ) 1) :
    (legPoint r (turnCot false t) t).2 =
      (1 - t) * sin (arctan (turnTan t)) + 2 * t / 5 * turnTan t := by
  have hu := turnTan_pos t
  have hu2 : turnTan t ≤ 3 / 2 := by
    unfold turnTan
    nlinarith [mul_nonneg (sub_nonneg.2 ht.1.le) (sub_nonneg.2 ht.2.le)]
  have hc : 1 / 2 ≤ cos (arctan (turnTan t)) := by
    rw [cos_arctan, le_div_iff₀ (by positivity)]
    have h : √(1 + turnTan t ^ 2) ≤ 2 := by
      rw [sqrt_le_iff]
      exact ⟨by norm_num, by nlinarith⟩
    linarith
  have h : r (arctan (turnTan t)) * sin (arctan (turnTan t)) = 2 / 5 * turnTan t := by
    have h := congrArg Prod.snd (hr.archPoint_of_cos hc)
    simpa only [capArchPoint, tan_arctan] using h
  have hφ : cotAngle (turnTan t)⁻¹ = arctan (turnTan t) := by
    rw [cotAngle, arctan_inv_of_pos hu]
    ring
  rw [turnCot_false_of_ge ht.1.le]
  simp only [legPoint, hφ]
  linear_combination t * h

theorem hasDerivAt_legHeight_lower (hr : IsHandleRadius r) {t : ℝ} (ht : t ∈ Ioo (1 / 2 : ℝ) 1) :
    HasDerivAt (fun t => (legPoint r (turnCot false t) t).2) (turnSlope t) t := by
  have hu := hasDerivAt_turnTan t
  have h := (((hasDerivAt_id t).const_sub 1).mul hu.arctan.sin).add
    ((((hasDerivAt_id t).const_mul 2).div_const 5).mul hu)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs => ?_)
  · have hs : sin (arctan (turnTan t)) = turnTan t * cos (arctan (turnTan t)) := by
      rw [sin_arctan, cos_arctan, mul_one_div]
    rw [← cos_sq_arctan, hs, turnSlope]
    simp only [id]
    ring
  · simpa using legHeight_lower_eq hr hs

/-- The slope increases up to the depth `3/5`. -/
theorem strictMonoOn_turnSlope : StrictMonoOn turnSlope (Icc (11 / 20) (3 / 5)) := by
  have hd : ∀ t, HasDerivAt turnSlope
      (64 / 5 * ((1 - t) * cos (arctan (turnTan t)) ^ 3 + 2 * t / 5) +
        64 / 5 * (t - 11 / 20) * (4 / 5 - cos (arctan (turnTan t)) ^ 3 - cos (arctan (turnTan t)) +
          (turnTan t ^ 2 * cos (arctan (turnTan t)) ^ 3 - 3 * ((1 - t) *
            cos (arctan (turnTan t)) ^ 5 * (turnTan t * (64 / 5 * (t - 11 / 20))))))) t :=
    fun t => by
    have hu := hasDerivAt_turnTan t
    have hc : HasDerivAt (fun t => cos (arctan (turnTan t)))
        (-(turnTan t * cos (arctan (turnTan t)) ^ 3 * (64 / 5 * (t - 11 / 20)))) t :=
      hu.arctan.cos.congr_deriv (by
        rw [← cos_sq_arctan,
          show sin (arctan (turnTan t)) = turnTan t * cos (arctan (turnTan t)) by
            rw [sin_arctan, cos_arctan, mul_one_div]]
        ring)
    refine ((((hasDerivAt_id t).sub_const (11 / 20)).const_mul (64 / 5)).mul
      ((((hasDerivAt_id t).const_sub 1).mul (hc.pow 3)).add
        (((hasDerivAt_id t).const_mul 2).div_const 5))).sub
      (hu.mul (hc.sub_const (2 / 5))) |>.congr_deriv ?_
    simp only [id, Pi.pow_apply, Pi.add_apply, Pi.mul_apply]
    push_cast
    ring
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Icc] at ht
  rw [(hd t).deriv]
  set c := cos (arctan (turnTan t)) with hc
  have hc0 : 0 < c := cos_arctan_pos _
  have hc1 : c ≤ 1 := cos_le_one _
  have hu1 : turnTan t ≤ 1 / 30 := by
    unfold turnTan
    nlinarith [ht.1, ht.2]
  have hu0 := turnTan_pos t
  set d := 64 / 5 * (t - 11 / 20) with hd'
  have hd0 : 0 ≤ d := by rw [hd']; linarith [ht.1]
  have hd1 : d ≤ 16 / 25 := by rw [hd']; linarith [ht.2]
  have hX : (1 - t) * c ^ 5 * (turnTan t * d) ≤ 1 / 2 * 1 * (1 / 30 * (16 / 25)) :=
    mul_le_mul (mul_le_mul (by linarith [ht.1]) (pow_le_one₀ hc0.le hc1) (by positivity)
      (by norm_num)) (mul_le_mul hu1 hd1 hd0 (by norm_num)) (mul_nonneg hu0.le hd0) (by norm_num)
  have hA : 11 / 50 ≤ (1 - t) * c ^ 3 + 2 * t / 5 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - t by linarith [ht.2]) (pow_nonneg hc0.le 3), ht.1]
  nlinarith [mul_le_mul_of_nonneg_left (show -(2 : ℝ) ≤ 4 / 5 - c ^ 3 - c +
    (turnTan t ^ 2 * c ^ 3 - 3 * ((1 - t) * c ^ 5 * (turnTan t * d))) by
      nlinarith [pow_le_one₀ hc0.le hc1 (n := 3), mul_nonneg (sq_nonneg (turnTan t))
        (pow_nonneg hc0.le 3)]) hd0]

/-- From the depth `3/5` on the lower leg rises. -/
theorem turnSlope_pos {t : ℝ} (ht : t ∈ Icc (3 / 5 : ℝ) (4 / 5)) : 0 < turnSlope t := by
  unfold turnSlope
  set c := cos (arctan (turnTan t)) with hc
  have hc0 : 0 < c := cos_arctan_pos _
  have hc1 : c ≤ 1 := cos_le_one _
  have hA : 6 / 25 ≤ (1 - t) * c ^ 3 + 2 * t / 5 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - t by linarith [ht.2]) (pow_nonneg hc0.le 3), ht.1]
  have h1 := mul_le_mul_of_nonneg_left hA (show (0 : ℝ) ≤ 64 / 5 * (t - 11 / 20) by
    linarith [ht.1])
  have h2 := mul_le_mul_of_nonneg_left (show c - 2 / 5 ≤ 3 / 5 by linarith) (turnTan_pos t).le
  have h3 : turnTan t * (3 / 5) < 64 / 5 * (t - 11 / 20) * (6 / 25) := by
    unfold turnTan
    nlinarith [mul_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 ht.2)]
  linarith

/-- At the flattest point of the lower leg it still descends. -/
theorem turnSlope_neg : turnSlope (11 / 20) < 0 := by
  have hu := turnTan_pos (11 / 20)
  have hc : 1 / 2 ≤ cos (arctan (turnTan (11 / 20))) := by
    rw [cos_arctan, le_div_iff₀ (by positivity)]
    have h : √(1 + turnTan (11 / 20) ^ 2) ≤ 2 := by
      rw [sqrt_le_iff, turnTan]
      norm_num
    linarith
  rw [turnSlope, sub_self, mul_zero, zero_mul, zero_sub, neg_lt_zero]
  exact mul_pos hu (by linarith)

/-- The lower leg has one lowest point, where it runs inwards. -/
theorem exists_lowerTurn (hr : IsHandleRadius r) :
    ∃ t₀ ∈ Ioo (11 / 20 : ℝ) (3 / 5),
      (∀ t ∈ Icc (0 : ℝ) (4 / 5),
        (t < t₀ → deriv (fun t => (legPoint r (turnCot false t) t).2) t < 0) ∧
        (t₀ < t → 0 < deriv (fun t => (legPoint r (turnCot false t) t).2) t)) ∧
      deriv (fun t => (legPoint r (turnCot false t) t).1) t₀ < 0 := by
  have hcont : Continuous turnSlope := by
    have hu : Continuous turnTan :=
      continuous_iff_continuousAt.2 fun t => (hasDerivAt_turnTan t).continuousAt
    unfold turnSlope
    fun_prop
  obtain ⟨t₀, ht₀, h0⟩ := intermediate_value_Ioo (by norm_num) hcont.continuousOn
    ⟨turnSlope_neg, turnSlope_pos ⟨le_rfl, by norm_num⟩⟩
  have hζ := hasDerivAt_legHeight_lower hr (t := t₀) ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  refine ⟨t₀, ht₀, fun t ht => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · rcases le_or_gt t (11 / 20) with h' | h'
    · exact deriv_legHeight_lower_neg hr ⟨ht.1, h'⟩
    · rw [(hasDerivAt_legHeight_lower hr ⟨by linarith, by linarith [ht.2]⟩).deriv, ← h0]
      exact strictMonoOn_turnSlope ⟨h'.le, by linarith [ht₀.2]⟩ (Ioo_subset_Icc_self ht₀) h
  · rw [(hasDerivAt_legHeight_lower hr ⟨by linarith [ht₀.1], by linarith [ht.2]⟩).deriv]
    rcases le_or_gt t (3 / 5) with h' | h'
    · rw [← h0]
      exact strictMonoOn_turnSlope (Ioo_subset_Icc_self ht₀) ⟨by linarith [ht₀.1], h'⟩ h
    · exact turnSlope_pos ⟨h'.le, ht.2⟩
  · have hq : HasDerivAt (turnCot false) (-(64 / 5 * (t₀ - 11 / 20)) / turnTan t₀ ^ 2) t₀ :=
      ((hasDerivAt_turnTan t₀).inv (turnTan_pos t₀).ne').congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds (show 1 / 2 < t₀ by linarith [ht₀.1]))
          fun s hs => turnCot_false_of_ge (mem_Ioi.1 hs).le)
    rw [h0] at hζ
    have hx : HasDerivAt (fun t => (legPoint r (turnCot false t) t).1)
        (-(64 / 5 * (t₀ - 11 / 20)) / turnTan t₀ ^ 2 * (legPoint r (turnCot false t₀) t₀).2 +
          turnCot false t₀ * 0) t₀ :=
      (hq.mul hζ).congr_of_eventuallyEq (Eventually.of_forall fun s => legPoint_fst r _ s)
    rw [hx.deriv, mul_zero, add_zero]
    refine mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith [ht₀.1])
      (pow_pos (turnTan_pos t₀) 2)) (hr.legPoint_snd_pos ⟨?_, ?_⟩) <;>
      linarith [ht₀.1, ht₀.2]

/-- Beside its turn the lower leg is below the bottom of the coupon. -/
theorem legHeight_lower_mem (hr : IsHandleRadius r) {t : ℝ}
    (ht : t ∈ Ico (47 / 100 : ℝ) (4 / 5)) :
    (legPoint r (turnCot false t) t).2 ∈ Ioo (0 : ℝ) (41 / 195) := by
  have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨hr.legPoint_snd_pos ht01, ?_⟩
  rcases le_or_gt t (3 / 5) with h | h
  · have hq : 25 / 3 ≤ turnCot false t := by
      rw [turnCot, if_neg Bool.false_ne_true, le_div_iff₀ (turnTan_pos t)]
      have hu : turnTan t ≤ 3 / 50 := by
        unfold turnTan
        nlinarith [mul_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 h)]
      linarith [half_le_lowerSwitch (t := t) (by linarith [ht.1])]
    refine (mul_le_of_le_one_left (sin_cotAngle_pos _).le (hr.radius_pos ht01 _).2.1).trans_lt ?_
    rw [sin_cotAngle, div_lt_iff₀ (by positivity)]
    have := sqrt_le_sqrt (show (25 / 3 : ℝ) ^ 2 ≤ 1 + turnCot false t ^ 2 by nlinarith)
    rw [sqrt_sq (by norm_num)] at this
    linarith
  · have hd : ∀ s ∈ Icc (3 / 5 : ℝ) (4 / 5),
        HasDerivAt (fun t => (legPoint r (turnCot false t) t).2) (turnSlope s) s := fun s hs =>
      hasDerivAt_legHeight_lower hr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hm : StrictMonoOn (fun t => (legPoint r (turnCot false t) t).2) (Icc (3 / 5) (4 / 5)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun s hs => (hd s hs).continuousAt.continuousWithinAt) fun s hs => by
          rw [interior_Icc] at hs
          rw [(hd s (Ioo_subset_Icc_self hs)).deriv]
          exact turnSlope_pos (Ioo_subset_Icc_self hs)
    refine (hm ⟨h.le, ht.2.le⟩ ⟨by norm_num, le_rfl⟩ ht.2).trans_eq ?_
    show (legPoint r (turnCot false (4 / 5)) (4 / 5)).2 = 41 / 195
    rw [legHeight_lower_eq hr ⟨by norm_num, by norm_num⟩, sin_arctan, turnTan,
      show (1 : ℝ) + (1 / 60 + 32 / 5 * (4 / 5 - 11 / 20) ^ 2) ^ 2 = (13 / 12) ^ 2 by norm_num,
      sqrt_sq (by norm_num)]
    norm_num

end DefectTQFT.FRS

end
