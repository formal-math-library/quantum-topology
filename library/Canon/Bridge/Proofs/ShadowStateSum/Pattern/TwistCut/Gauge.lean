/-
The gauge that the rotation along the circle above the slots preserves.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.TwistCut.CutShape
import Canon.Lemmas.BordismPresentation.GenusZero.Motion.Translating

/-!
# The gauge above the slots

The circle cut off by the four tangents is carried onto itself by the shift of the angle.  Radial
squeezes about the points above the slots turn the sheared discs back into round ones and keep
the tangents.

## Main definitions

* `Canon.CraneYetter.IsOuter`: outside the gauge;
* `Canon.CraneYetter.squashMove`: the squeezes.

## Main results

* `Canon.CraneYetter.isOuter_fullShift_iff`: the shift keeps the outside;
* `Canon.CraneYetter.topArc_le_squashMove_iff`: the squeezes keep the half above the arc;
* `Canon.CraneYetter.squash_shearMove`: squeezed shears keep the distance from the centre.
-/

open Set Function Metric
open BordismPresentation.GenusZero

noncomputable section

namespace Canon.CraneYetter

/-- The points outside the gauge. -/
def IsOuter (w : ℂ) : Prop :=
  3685 ≤ ‖w‖ ^ 2 ∨ ∃ m, 3649 ≤ topDot m w

theorem sq_norm_eq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- Above the axis the outside of the gauge lies above the arc. -/
theorem topArc_le_iff {w : ℂ} (h : 0 < w.im) : topArc w.re ≤ w.im ↔ IsOuter w := by
  have ht : ∀ m, topTangent m w.re ≤ w.im ↔ 3649 ≤ topDot m w := fun m => by
    rw [topTangent, div_le_iff₀ (by linarith [slotTop_im_pos m]), topDot]
    constructor <;> intro h' <;> linarith
  have hs : √(3685 - w.re ^ 2) ≤ w.im ↔ 3685 ≤ ‖w‖ ^ 2 := by
    rw [Real.sqrt_le_iff, sq_norm_eq]
    constructor
    · rintro ⟨-, h'⟩; linarith
    · exact fun h' => ⟨h.le, by linarith⟩
  simp only [topArc, max_le_iff, min_le_iff, h.le, true_and, hs, ht, IsOuter, Fin.exists_fin_succ,
    Fin.exists_fin_zero, or_false]
  tauto

/-- On and below the axis only the circle counts. -/
theorem isOuter_iff_of_nonpos {w : ℂ} (h : w.im ≤ 0) : IsOuter w ↔ 3685 ≤ ‖w‖ ^ 2 := by
  refine ⟨?_, .inl⟩
  rintro (h' | ⟨m, hm⟩)
  · exact h'
  · have h1 : w.im * (slotTop m).im ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h (by linarith [slotTop_im_pos m])
    have h2 : |(slotTop m).re| ≤ 20 := by fin_cases m <;> norm_num [slotTop]
    have h3 : 182 ≤ |w.re| := by
      by_contra! hlt
      have := mul_le_mul hlt.le h2 (abs_nonneg _) (by norm_num)
      rw [← abs_mul] at this
      have := (le_abs_self _).trans this
      simp only [topDot] at hm
      linarith
    have : 182 ^ 2 ≤ w.re ^ 2 := by rw [← sq_abs w.re]; gcongr
    rw [sq_norm_eq]
    nlinarith

/-- On and below the axis the part above the arc is on the axis. -/
theorem topArc_le_iff_of_nonpos {w : ℂ} (h : w.im ≤ 0) :
    topArc w.re ≤ w.im ↔ w.im = 0 ∧ 3685 ≤ w.re ^ 2 := by
  constructor
  · intro h'
    have e : w.im = 0 := le_antisymm h ((topArc_nonneg _).trans h')
    refine ⟨e, ?_⟩
    by_contra! hlt
    have hs : 0 < √(3685 - w.re ^ 2) := Real.sqrt_pos.2 (by linarith)
    have ht : ∀ m, 0 < topTangent m w.re := fun m => by
      refine div_pos ?_ (by linarith [slotTop_im_pos m])
      have h2 : |(slotTop m).re| ≤ 20 := by fin_cases m <;> norm_num [slotTop]
      have h3 : |w.re| ≤ 61 := by
        nlinarith [sq_abs w.re, abs_nonneg w.re]
      have := mul_le_mul h3 h2 (abs_nonneg _) (by norm_num)
      rw [← abs_mul] at this
      linarith [(le_abs_self _).trans this]
    rw [e, topArc] at h'
    have := lt_min hs (lt_min (lt_min (ht 0) (ht 1)) (lt_min (ht 2) (ht 3)))
    linarith [(le_max_right _ _).trans h']
  · rintro ⟨e, h'⟩
    rw [e, topArc, Real.sqrt_eq_zero'.2 (by linarith)]
    exact max_le le_rfl (min_le_left _ _)

theorem topDot_eq (m : Fin 4) (w : ℂ) : topDot m w = (w * (starRingEnd ℂ) (slotTop m)).re := by
  simp [topDot]

theorem cross_eq (m : Fin 4) (w : ℂ) :
    w.re * (slotTop m).im - w.im * (slotTop m).re = -(w * (starRingEnd ℂ) (slotTop m)).im := by
  simp; ring

theorem turned_slotTop (m : Fin 4) (w : ℂ) :
    w * Complex.exp ((-rotGain m : ℝ) * Complex.I) * (starRingEnd ℂ) (slotTop (m + 1)) =
      w * (starRingEnd ℂ) (slotTop m) := by
  rw [← slotTop_mul_gain, map_mul]
  have : Complex.exp ((-rotGain m : ℝ) * Complex.I) *
      (starRingEnd ℂ) (Complex.exp ((-rotGain m : ℝ) * Complex.I)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    simp
  linear_combination (w * (starRingEnd ℂ) (slotTop m)) * this

/-- The full shift of the angle. -/
def fullShift (w : ℂ) : ℂ := angleShift rotAmount (fun _ => 1) w

theorem fullShift_of_sector {m : Fin 4} {w : ℂ} (h : InSector m w) :
    fullShift w = w * Complex.exp ((-rotGain m : ℝ) * Complex.I) := by
  rw [fullShift, angleShift_of_sector h, one_mul]

theorem bijective_fullShift : Bijective fullShift :=
  bijective_angleShift periodic_rotAmount (fun _ => strictMono_rotAmount ⟨zero_le_one, le_rfl⟩)
    continuous_rotAmount

/-- **The shift keeps the outside of the gauge.** -/
theorem isOuter_fullShift_iff (w : ℂ) : IsOuter (fullShift w) ↔ IsOuter w := by
  have hn : ∀ v, ‖fullShift v‖ = ‖v‖ := norm_angleShift _ _
  have hs := sqrt_circle_bounds
  have h36 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3649 by norm_num)
  have sector : ∀ (m : Fin 4) (v : ℂ), 3649 ≤ topDot m v → ‖v‖ ^ 2 < 3685 → InSector m v := by
    intro m v hd hv
    refine ⟨by linarith, ?_⟩
    have hq := sq_norm_slotTop m
    rw [sq_norm_eq] at hv
    set c := v.re * (slotTop m).im - v.im * (slotTop m).re
    have hc : c ^ 2 ≤ 6 ^ 2 * 3649 := by
      have e : c ^ 2 + topDot m v ^ 2 = (v.re ^ 2 + v.im ^ 2) * 3649 := by
        rw [← hq]; simp only [c, topDot]; ring
      nlinarith
    have : |c| ≤ 6 * √3649 := abs_le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt (by norm_num)];
                                                     linarith) (by positivity)
    nlinarith
  constructor
  · rintro (h | ⟨m, hm⟩)
    · exact .inl (by rwa [hn] at h)
    rcases le_or_gt 3685 (‖w‖ ^ 2) with h | h
    · exact .inl h
    obtain ⟨k, rfl⟩ : ∃ k, k + 1 = m := ⟨m - 1, sub_add_cancel m 1⟩
    obtain ⟨hd, hc⟩ := sector _ _ hm (by rwa [hn])
    set v := fullShift w * Complex.exp ((rotGain k : ℝ) * Complex.I)
    have hv : v * Complex.exp ((-rotGain k : ℝ) * Complex.I) = fullShift w := by
      simp only [v, mul_assoc, ← Complex.exp_add]
      push_cast
      simp
    have e := turned_slotTop k v
    rw [hv] at e
    rw [cross_eq, topDot_eq, e, ← cross_eq, ← topDot_eq] at hc
    rw [topDot_eq, e, ← topDot_eq] at hd hm
    have hvw : v = w := bijective_fullShift.1 ((fullShift_of_sector ⟨hd, hc⟩).trans hv)
    exact .inr ⟨k, hvw ▸ hm⟩
  · rintro (h | ⟨m, hm⟩)
    · exact .inl (by rwa [hn])
    rcases le_or_gt 3685 (‖w‖ ^ 2) with h | h
    · exact .inl (by rwa [hn])
    refine .inr ⟨m + 1, ?_⟩
    rwa [fullShift_of_sector (sector m w hm h), topDot_eq, turned_slotTop, ← topDot_eq]

/-- The length of a point sheared back. -/
def shearNorm (c : ℝ) (e : ℂ) : ℝ := √(e.re ^ 2 + (e.im - c * e.re) ^ 2)

/-- The slopes of the shears stay small. -/
theorem abs_slope_le (m : Fin 4) (t : ℝ) : |unitClamp t * topSlope m| ≤ 5 / 13 := by
  have hk : |topSlope m| ≤ 5 / 13 := by fin_cases m <;> norm_num [topSlope, slotTop, abs_le]
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_unitClamp_le t)).trans hk

theorem shearNorm_bounds {c : ℝ} (hc : |c| ≤ 5 / 13) (e : ℂ) :
    ‖e‖ ≤ 31 / 25 * shearNorm c e ∧ shearNorm c e ≤ 31 / 25 * ‖e‖ := by
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  have key : ∀ a b x : ℝ, -5 / 13 ≤ a → a ≤ 5 / 13 →
      x ^ 2 + (b + a * x) ^ 2 ≤ (31 / 25) ^ 2 * (x ^ 2 + b ^ 2) := fun a b x a1 a2 => by
    nlinarith [mul_nonneg (sub_nonneg.2 a2) (sq_nonneg (b + x)),
      mul_nonneg (sub_nonneg.2 a2) (sq_nonneg (b - x)),
      mul_nonneg (show 0 ≤ a + 5 / 13 by linarith) (sq_nonneg (b - x)),
      mul_nonneg (show 0 ≤ a + 5 / 13 by linarith) (sq_nonneg (b + x)),
      mul_nonneg (mul_nonneg (sub_nonneg.2 a2) (show 0 ≤ a + 5 / 13 by linarith)) (sq_nonneg x),
      sq_nonneg x, sq_nonneg b]
  have hN : shearNorm c e ^ 2 = e.re ^ 2 + (e.im - c * e.re) ^ 2 := Real.sq_sqrt (by positivity)
  have h0 : 0 ≤ shearNorm c e := Real.sqrt_nonneg _
  constructor
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hN, sq_norm_eq]
    have := key c (e.im - c * e.re) e.re (by linarith) c2
    rwa [sub_add_cancel] at this
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hN, sq_norm_eq]
    have := key (-c) e.im e.re (by linarith) (by linarith)
    rwa [neg_mul, ← sub_eq_add_neg] at this

/-- The radius of the sheared disc in the direction of a point. -/
def squashRadius (c : ℝ) (e : ℂ) : ℝ :=
  if e = 0 then 4 else 4 * ‖e‖ / shearNorm c e

theorem squashRadius_mem {c : ℝ} (hc : |c| ≤ 5 / 13) (e : ℂ) :
    squashRadius c e ∈ Icc (3 : ℝ) (124 / 25) := by
  rw [squashRadius]
  split_ifs with he
  · norm_num
  · obtain ⟨h1, h2⟩ := shearNorm_bounds hc e
    have hp := norm_pos_iff.2 he
    have hN : 0 < shearNorm c e := by linarith
    exact ⟨by rw [le_div_iff₀ hN]; linarith, by rw [div_le_iff₀ hN]; linarith⟩

theorem squashRadius_smul (c : ℝ) {s : ℝ} (hs : 0 < s) (e : ℂ) :
    squashRadius c (s • e) = squashRadius c e := by
  rcases eq_or_ne e 0 with rfl | he
  · simp
  rw [squashRadius, squashRadius, if_neg (smul_ne_zero hs.ne' he), if_neg he]
  have : shearNorm c (s • e) = s * shearNorm c e := by
    rw [shearNorm, shearNorm, show (s • e).re ^ 2 + ((s • e).im - c * (s • e).re) ^ 2 =
      s ^ 2 * (e.re ^ 2 + (e.im - c * e.re) ^ 2) by simp; ring,
      Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  rw [this, norm_smul, Real.norm_of_nonneg hs.le, mul_left_comm, mul_div_mul_left _ _ hs.ne']

/-- The squeeze about a point from the sheared disc to the round one. -/
def squashAt (a : ℂ) (c : ℝ) (z : ℂ) : ℂ :=
  squeezeMap a (squashRadius c (z - a)) 4 5 z

/-- The squeeze back. -/
def unsquashAt (a : ℂ) (c : ℝ) (z : ℂ) : ℂ :=
  squeezeMap a 4 (squashRadius c (z - a)) 5 z

theorem unsquashAt_squashAt {c : ℝ} (hc : |c| ≤ 5 / 13) (a z : ℂ) :
    unsquashAt a c (squashAt a c z) = z ∧ squashAt a c (unsquashAt a c z) = z := by
  obtain ⟨h1, h2⟩ := squashRadius_mem hc (z - a)
  constructor
  · rw [unsquashAt, show squashAt a c z - a = squeezeFactor (squashRadius c (z - a)) 4 5 ‖z - a‖ •
      (z - a) from add_sub_cancel_left _ _, squashRadius_smul c
      (squeezeFactor_pos (by linarith) (by linarith) (by norm_num) (by norm_num))]
    exact squeezeMap_squeezeMap (by linarith) (by linarith) (by norm_num) (by norm_num) a z
  · rw [squashAt, show unsquashAt a c z - a = squeezeFactor 4 (squashRadius c (z - a)) 5 ‖z - a‖ •
      (z - a) from add_sub_cancel_left _ _, squashRadius_smul c
      (squeezeFactor_pos (by norm_num) (by norm_num) (by linarith) (by linarith))]
    exact squeezeMap_squeezeMap (by norm_num) (by norm_num) (by linarith) (by linarith) a z

theorem continuous_squashAt {T : Type*} [TopologicalSpace T] (a : ℂ) {c : T → ℝ}
    (hc : Continuous c) (hb : ∀ t, |c t| ≤ 5 / 13) :
    Continuous fun q : T × ℂ => squashAt a (c q.1) q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨t, z⟩ => ?_
  rcases eq_or_ne z a with rfl | hz
  · have e : squashAt z (c t) z = z := by simp [squashAt, squeezeMap]
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    simp only [e]
    refine squeeze_zero' (g := fun q : T × ℂ => 4 / 3 * ‖q.2 - z‖)
      (Filter.Eventually.of_forall fun q => norm_nonneg _) ?_
      ((by fun_prop : Continuous fun q : T × ℂ => 4 / 3 * ‖q.2 - z‖).tendsto' _ _ (by simp))
    have hn : ∀ᶠ q : T × ℂ in nhds (t, z), ‖q.2 - z‖ ≤ 3 :=
      ((continuous_snd.sub continuous_const).norm.tendsto' (t, z) 0 (by simp)).eventually
        (eventually_le_nhds (by norm_num))
    filter_upwards [hn] with q hq
    obtain ⟨h1, h2⟩ := squashRadius_mem (hb q.1) (q.2 - z)
    rw [squashAt, squeezeMap, add_sub_cancel_left, norm_smul,
      squeezeFactor_of_le (by linarith) (by linarith), Real.norm_of_nonneg
        (div_nonneg (by norm_num) (by linarith))]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1)
      (norm_nonneg _)
  · have hU : ∀ᶠ q : T × ℂ in nhds (t, z), q.2 - a ≠ 0 :=
      (continuous_snd.sub continuous_const).continuousAt.eventually_ne (sub_ne_zero.2 hz)
    have hN : shearNorm (c t) (z - a) ≠ 0 := by
      have h1 := (shearNorm_bounds (hb t) (z - a)).1
      have := norm_pos_iff.2 (sub_ne_zero.2 hz)
      intro e
      rw [e] at h1
      linarith
    have hr : ContinuousAt (fun q : T × ℂ => squashRadius (c q.1) (q.2 - a)) (t, z) := by
      refine ContinuousAt.congr (f := fun q : T × ℂ => 4 * ‖q.2 - a‖ / shearNorm (c q.1) (q.2 - a))
        ?_ (hU.mono fun q hq => (if_neg hq).symm)
      refine ContinuousAt.div (by fun_prop) ?_ hN
      unfold shearNorm
      fun_prop
    obtain ⟨h1, h2⟩ := squashRadius_mem (hb t) (z - a)
    have hm : ContinuousAt (fun q : T × ℂ =>
        max (squashRadius (c q.1) (q.2 - a)) (min 5 ‖q.2 - a‖)) (t, z) :=
      hr.max (continuousAt_const.min (continuous_snd.sub continuous_const).norm.continuousAt)
    have hm0 : max (squashRadius (c t) (z - a)) (min 5 ‖z - a‖) ≠ 0 :=
      (lt_max_of_lt_left (by linarith)).ne'
    have hd : 5 - squashRadius (c t) (z - a) ≠ 0 := by linarith
    unfold squashAt squeezeMap squeezeFactor
    fun_prop (disch := assumption)

theorem squashAt_of_far {c : ℝ} (hc : |c| ≤ 5 / 13) {a z : ℂ} (h : 5 ≤ ‖z - a‖) :
    squashAt a c z = z := by
  obtain ⟨h1, h2⟩ := squashRadius_mem hc (z - a)
  rw [squashAt, squeezeMap, squeezeFactor_of_ge (by linarith) (by linarith) h, one_smul,
    add_sub_cancel]

theorem continuous_squashSlope (m : Fin 4) : Continuous fun t => unitClamp t * topSlope m :=
  continuous_unitClamp.mul continuous_const

theorem slotTop_apart {i j : Fin 4} (h : i ≠ j) : 12 ≤ ‖slotTop i - slotTop j‖ := by
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  fin_cases i <;> fin_cases j <;> simp [slotTop] at h ⊢ <;> norm_num

theorem exists_homeomorph_of_bijective {f : ℂ → ℂ} (hc : Continuous f) (hb : Bijective f) :
    ∃ Φ : ℂ ≃ₜ ℂ, ∀ z, Φ z = f z :=
  ⟨(Equiv.ofBijective f hb).toHomeomorphOfContinuousOpen hc fun _ hU =>
    isOpen_image_of_continuousOn_injOn hU hc.continuousOn hb.1.injOn, fun _ => rfl⟩

theorem exists_squashMove : ∃ Q : ℝ → ℂ ≃ₜ ℂ, (Continuous fun q : ℝ × ℂ => Q q.1 q.2) ∧
    (∀ t m z, ‖z - slotTop m‖ ≤ 5 → Q t z = squashAt (slotTop m) (unitClamp t * topSlope m) z) ∧
    ∀ t z, (∀ m, 5 ≤ ‖z - slotTop m‖) → Q t z = z := by
  have hj : ∀ m, Continuous fun q : ℝ × ℂ =>
      squashAt (slotTop m) (unitClamp q.1 * topSlope m) q.2 := fun m =>
    continuous_squashAt (T := ℝ) (c := fun t => unitClamp t * topSlope m) (slotTop m)
      (continuous_squashSlope m) (fun t => abs_slope_le m t)
  have hone : ∀ m t, ∃ Φ : ℂ ≃ₜ ℂ, ∀ z, Φ z = squashAt (slotTop m) (unitClamp t * topSlope m) z :=
    fun m t => by
    have hi : Continuous fun z : ℂ => ((t, z) : ℝ × ℂ) := Continuous.prodMk_right t
    have hc : Continuous (squashAt (slotTop m) (unitClamp t * topSlope m)) := by
      simpa only [comp_def] using (hj m).comp hi
    have hb : Bijective (squashAt (slotTop m) (unitClamp t * topSlope m)) :=
      bijective_iff_has_inverse.2 ⟨_, fun z => (unsquashAt_squashAt (abs_slope_le m t) _ z).1,
        fun z => (unsquashAt_squashAt (abs_slope_le m t) _ z).2⟩
    exact exists_homeomorph_of_bijective hc hb
  choose Φ hΦ using hone
  have hd : ∀ (_ : ℝ) (i j : Fin 4), i ≠ j →
      Disjoint (ball (slotTop i) 5) (ball (slotTop j) 5) := fun _ i j hij =>
    ball_disjoint_ball (by rw [dist_eq_norm]; linarith [slotTop_apart hij])
  have hc : ∀ m, Continuous fun q : ℝ × ℂ => Φ m q.1 q.2 := fun m =>
    (hj m).congr fun q => (hΦ m q.1 q.2).symm
  have hf : ∀ (m : Fin 4) (t : ℝ) (z : ℂ), z ∉ ball (slotTop m) 5 → Φ m t z = z := fun m t z hz =>
    (hΦ m t z).trans (squashAt_of_far (abs_slope_le m t) (by simpa [dist_eq_norm] using hz))
  obtain ⟨Q, hQ, hin, hout, -⟩ :=
    exists_disjoint_family (T := ℝ) (ι := Fin 4) (fun _ => slotTop) 5 hd Φ hc hf
  refine ⟨Q, hQ, fun t m z hz => ?_, fun t z hz => hout t z fun m => by
    simpa [dist_eq_norm] using hz m⟩
  rcases hz.lt_or_eq with h | h
  · exact (hin m t z (by simpa [dist_eq_norm] using h)).trans (hΦ m t z)
  · rw [squashAt_of_far (abs_slope_le m t) h.ge]
    refine hout t z fun j => ?_
    rcases eq_or_ne j m with rfl | hj
    · simp [dist_eq_norm, h]
    · have := norm_sub_le_norm_sub_add_norm_sub (slotTop j) z (slotTop m)
      have := slotTop_apart hj
      simp only [mem_ball, dist_eq_norm, not_lt]
      rw [norm_sub_rev z (slotTop j)]
      linarith

/-- The squeezes about the points above the slots. -/
def squashMove : ℝ → ℂ ≃ₜ ℂ := exists_squashMove.choose

theorem squashMove_near (t : ℝ) (m : Fin 4) {z : ℂ} (hz : ‖z - slotTop m‖ ≤ 5) :
    squashMove t z = squashAt (slotTop m) (unitClamp t * topSlope m) z :=
  exists_squashMove.choose_spec.2.1 t m z hz

theorem squashMove_far (t : ℝ) {z : ℂ} (hz : ∀ m, 5 ≤ ‖z - slotTop m‖) : squashMove t z = z :=
  exists_squashMove.choose_spec.2.2 t z hz

theorem norm_squashAt_le {c : ℝ} (hc : |c| ≤ 5 / 13) {a z : ℂ} (h : ‖z - a‖ ≤ 5) :
    ‖squashAt a c z - a‖ ≤ 5 := by
  by_contra! hlt
  have hfix := squashAt_of_far hc (a := a) (z := squashAt a c z) hlt.le
  have e := congrArg (unsquashAt a c) hfix
  rw [(unsquashAt_squashAt hc a _).1, (unsquashAt_squashAt hc a z).1] at e
  rw [e] at hlt
  linarith

theorem squash_shearMove (m : Fin 4) (t : ℝ) {e : ℂ} (he : ‖e‖ ≤ 4) :
    squashMove t (shearMove t (slotTop m + e)) = slotTop m +
      (‖e‖ / ‖(⟨e.re, e.im + unitClamp t * topSlope m * e.re⟩ : ℂ)‖) •
        (⟨e.re, e.im + unitClamp t * topSlope m * e.re⟩ : ℂ) := by
  rw [shearMove_near m t ((Complex.abs_re_le_norm e).trans (by linarith))
    ((Complex.abs_im_le_norm e).trans (by linarith))]
  set c := unitClamp t * topSlope m
  set v : ℂ := ⟨e.re, e.im + c * e.re⟩
  have hN : shearNorm c v = ‖e‖ := by
    rw [shearNorm, Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp only [v]
    ring
  obtain ⟨b1, b2⟩ := shearNorm_bounds (abs_slope_le m t) v
  rw [hN] at b1 b2
  rw [squashMove_near t m (by rw [add_sub_cancel_left]; linarith), squashAt,
    squeezeMap, add_sub_cancel_left]
  rcases eq_or_ne v 0 with h0 | h0
  · simp [h0]
  · congr 2
    have hp := norm_pos_iff.2 h0
    have he0 : 0 < ‖e‖ := by linarith
    have hρ : squashRadius c v = 4 * ‖v‖ / ‖e‖ := by rw [squashRadius, if_neg h0, hN]
    rw [squeezeFactor_of_le (by linarith [(squashRadius_mem (abs_slope_le m t) v).2])
      (by rw [hρ, le_div_iff₀ he0]; nlinarith), hρ]
    field_simp

/-- The squeezes keep the half above the arc. -/
theorem topArc_le_squashMove_iff (w : ℂ) :
    topArc (squashMove 1 w).re ≤ (squashMove 1 w).im ↔ topArc w.re ≤ w.im := by
  by_cases h : ∃ m, ‖w - slotTop m‖ ≤ 5
  · obtain ⟨m, hm⟩ := h
    set c := unitClamp 1 * topSlope m
    rw [squashMove_near 1 m hm]
    have hc : c = topSlope m := by simp [c, unitClamp_of_one_le le_rfl]
    set s := squeezeFactor (squashRadius c (w - slotTop m)) 4 5 ‖w - slotTop m‖
    obtain ⟨r1, r2⟩ := squashRadius_mem (abs_slope_le m 1) (w - slotTop m)
    have hs : 0 < s :=
      squeezeFactor_pos (by linarith) (by linarith) (by norm_num) (by norm_num)
    have e : squashAt (slotTop m) c w = slotTop m + s • (w - slotTop m) := rfl
    have hn := norm_squashAt_le (abs_slope_le m 1) hm
    have key : ∀ u : ℂ, ‖u - slotTop m‖ ≤ 5 → (topArc u.re ≤ u.im ↔
        0 ≤ (u - slotTop m).im - topSlope m * (u - slotTop m).re) := fun u hu => by
      have h5 : |u.re - (slotTop m).re| ≤ 5 := by
        simpa using (Complex.abs_re_le_norm (u - slotTop m)).trans hu
      have hp := slotTop_im_pos m
      rw [topArc_near m h5, topTangent, topSlope, div_le_iff₀ (by linarith)]
      have hq := sq_norm_slotTop m
      simp only [Complex.sub_re, Complex.sub_im]
      rw [show u.im - (slotTop m).im - -((slotTop m).re / (slotTop m).im) *
        (u.re - (slotTop m).re) = ((u.im - (slotTop m).im) * (slotTop m).im +
          (slotTop m).re * (u.re - (slotTop m).re)) / (slotTop m).im by field_simp; ring,
        le_div_iff₀ (by linarith), zero_mul]
      constructor <;> intro h' <;> linarith
    rw [key _ hn, key _ hm, e, add_sub_cancel_left]
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
    rw [show s * (w - slotTop m).im - topSlope m * (s * (w - slotTop m).re) =
      s * ((w - slotTop m).im - topSlope m * (w - slotTop m).re) by ring]
    exact mul_nonneg_iff_of_pos_left hs
  · rw [squashMove_far 1 fun m => (not_le.1 fun hm => h ⟨m, hm⟩).le]

theorem continuous_squashMove : Continuous fun q : ℝ × ℂ => squashMove q.1 q.2 :=
  exists_squashMove.choose_spec.1

theorem norm_squashMove_sub_le (t : ℝ) (w : ℂ) : ‖squashMove t w - w‖ ≤ 10 := by
  by_cases h : ∃ m, ‖w - slotTop m‖ ≤ 5
  · obtain ⟨m, hm⟩ := h
    have h' : ‖squashMove t w - slotTop m‖ ≤ 5 := by
      rw [squashMove_near t m hm]
      exact norm_squashAt_le (abs_slope_le m t) hm
    linarith [norm_sub_le_norm_sub_add_norm_sub (squashMove t w) (slotTop m) w,
      norm_sub_rev w (slotTop m)]
  · rw [squashMove_far t fun m => (not_le.1 fun hm => h ⟨m, hm⟩).le]
    simp

end Canon.CraneYetter

end
