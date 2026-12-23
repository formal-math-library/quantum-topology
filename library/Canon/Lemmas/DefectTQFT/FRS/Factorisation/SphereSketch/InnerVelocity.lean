/-
The velocity of the pushed diameters of the two-point sphere.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.InnerPoint

/-!
# The velocity of the pushed diameters

Along the pushed diameter the distance from the centre falls and then grows, while the level
before the slide, `z / (r + push)`, never decreases and increases strictly as long as it is
pushed. The slide has slope at most `5` against the height.

## Main results

* `DefectTQFT.FRS.SphereSketch.hasDerivAt_innerPoint`: the velocity.
* `DefectTQFT.FRS.SphereSketch.strictMonoOn_innerRadius`: the radius grows from the middle on.
* `DefectTQFT.FRS.SphereSketch.deriv_innerPlace_pos`: the level increases where it is pushed.
* `DefectTQFT.FRS.SphereSketch.deriv_innerSlide_le`: the slope of the slide.
-/

open Set Real Filter
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.SphereSketch

/-- The slope of a smooth step is at most twice the inverse of its length. -/
theorem deriv_smoothStep_le {a b : ℝ} (h : a < b) (x : ℝ) :
    deriv (smoothStep a b) x ≤ 2 / (b - a) := by
  have hd : HasDerivAt (smoothStep a b)
      (deriv smoothTransition ((x - a) / (b - a)) * (1 / (b - a))) x :=
    HasDerivAt.comp x ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
      (((hasDerivAt_id x).sub_const a).div_const _)
  rw [hd.deriv, mul_one_div]
  exact div_le_div_of_nonneg_right (deriv_smoothTransition_le_two _) (sub_pos.2 h).le

/-- From the middle of its interval on a smooth step is at least a half. -/
theorem half_le_smoothStep {a b x : ℝ} (h : a < b) (hx : (a + b) / 2 ≤ x) :
    1 / 2 ≤ smoothStep a b x := by
  have hm : smoothTransition (1 / 2) = 1 / 2 := by
    have := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    field_simp
    ring
  rw [← hm]
  exact smoothTransition.monotone ((le_div_iff₀ (sub_pos.2 h)).2 (by linarith))

/-- How fast the push decreases, over the place. -/
def pushRate (z : ℝ) : ℝ :=
  3 / 25 * deriv (smoothStep (1 / 250) (9 / 40)) (z ^ 2)

theorem pushRate_mem (z : ℝ) : pushRate z ∈ Icc (0 : ℝ) (11 / 10) := by
  have h0 := (monotone_smoothStep (show (1 / 250 : ℝ) < 9 / 40 by norm_num)).deriv_nonneg
    (x := z ^ 2)
  have h1 := deriv_smoothStep_le (show (1 / 250 : ℝ) < 9 / 40 by norm_num) (z ^ 2)
  norm_num at h1
  constructor <;> simp only [pushRate] <;> norm_num <;> linarith

theorem hasDerivAt_innerPush (z : ℝ) : HasDerivAt innerPush (-(z * pushRate z)) z := by
  have hS := ((contDiff_smoothStep (1 / 250) (9 / 40)).differentiable (by simp) (z ^ 2)).hasDerivAt
  refine (((HasDerivAt.comp (h := fun x => x ^ 2) z hS
    (hasDerivAt_pow 2 z)).const_sub 1).const_mul (3 / 50)).congr_deriv ?_
  simp only [pushRate]
  ring

/-- The share of the push in the growth of the radius. -/
def radiusShare (z : ℝ) : ℝ :=
  1 - innerPush z * pushRate z

theorem radiusShare_mem (z : ℝ) : radiusShare z ∈ Ioc (0 : ℝ) 1 := by
  obtain ⟨p0, p1⟩ := innerPush_mem z
  obtain ⟨q0, q1⟩ := pushRate_mem z
  constructor <;> simp only [radiusShare] <;> nlinarith

theorem hasDerivAt_innerRadius (z : ℝ) :
    HasDerivAt innerRadius (z * radiusShare z / innerRadius z) z := by
  have h := (((hasDerivAt_innerPush z).pow 2).add (hasDerivAt_pow 2 z)).sqrt
    (sqrt_pos.1 (innerRadius_pos z)).ne'
  refine h.congr_deriv ?_
  have := (innerRadius_pos z).ne'
  simp only [radiusShare, innerRadius, Pi.pow_apply, Pi.add_apply] at this ⊢
  field_simp
  push_cast
  ring

/-- From the middle on the diameter moves away from the centre. -/
theorem strictMonoOn_innerRadius : StrictMonoOn innerRadius (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) contDiff_innerRadius.continuous.continuousOn
    fun z hz => by
      rw [interior_Ici] at hz
      rw [(hasDerivAt_innerRadius z).deriv]
      exact div_pos (mul_pos hz (radiusShare_mem z).1) (innerRadius_pos z)

theorem innerRadius_le_abs_add (z : ℝ) : innerRadius z ≤ |z| + innerPush z := by
  have hp := (innerPush_mem z).1
  rw [innerRadius, sqrt_le_left (by positivity)]
  nlinarith [sq_abs z, mul_nonneg (abs_nonneg z) hp]

theorem abs_le_innerRadius (z : ℝ) : |z| ≤ innerRadius z :=
  abs_le_sqrt (by nlinarith)

/-- The derivative of the height along the diameter. -/
def innerRise (z : ℝ) : ℝ :=
  deriv innerLevel (innerRadius z) * (z * radiusShare z / innerRadius z)

theorem hasDerivAt_innerLevel_radius (z : ℝ) :
    HasDerivAt (fun z => innerLevel (innerRadius z)) (innerRise z) z :=
  (contDiff_innerLevel.differentiable (by simp) _).hasDerivAt.comp z (hasDerivAt_innerRadius z)

theorem innerRise_pos {z : ℝ} (h : 0 < z) : 0 < innerRise z :=
  mul_pos (deriv_innerLevel_pos _)
    (div_pos (mul_pos h (radiusShare_mem z).1) (innerRadius_pos z))

theorem innerRise_nonpos {z : ℝ} (h : z ≤ 0) : innerRise z ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (deriv_innerLevel_pos _).le
    (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg h (radiusShare_mem z).1.le) (innerRadius_pos z).le)

theorem innerRise_neg {z : ℝ} (h : z < 0) : innerRise z < 0 :=
  mul_neg_of_pos_of_neg (deriv_innerLevel_pos _)
    (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h (radiusShare_mem z).1) (innerRadius_pos z))

/-- The level of the diameter before the slide. -/
def innerPlace (z : ℝ) : ℝ :=
  z / (innerRadius z + innerPush z)

theorem differentiable_innerPlace : Differentiable ℝ innerPlace :=
  (contDiff_id.div (contDiff_innerRadius.add contDiff_innerPush) fun z =>
    (innerRadius_add_innerPush_pos z).ne').differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)

/-- The velocity of the level before the slide. -/
theorem push_le_deriv_innerPlace (z : ℝ) :
    innerPush z / (innerRadius z + innerPush z) ^ 2 ≤ deriv innerPlace z := by
  have hd : HasDerivAt innerPlace _ z := (hasDerivAt_id z).div
    ((hasDerivAt_innerRadius z).add (hasDerivAt_innerPush z)) (innerRadius_add_innerPush_pos z).ne'
  rw [hd.deriv]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  obtain ⟨q0, -⟩ := pushRate_mem z
  obtain ⟨-, c1⟩ := radiusShare_mem z
  have hr := innerRadius_pos z
  have hzr : z * (z * radiusShare z / innerRadius z) ≤ innerRadius z := by
    rw [mul_div_assoc', div_le_iff₀ hr]
    have := abs_le_innerRadius z
    nlinarith [sq_abs z, abs_nonneg z, mul_le_mul_of_nonneg_left c1 (mul_self_nonneg z)]
  simp only [id_eq]
  nlinarith [mul_nonneg (mul_self_nonneg z) q0]

theorem deriv_innerPlace_nonneg (z : ℝ) : 0 ≤ deriv innerPlace z :=
  le_trans (div_nonneg (innerPush_mem z).1 (sq_nonneg _)) (push_le_deriv_innerPlace z)

/-- **The level increases where the diameter is pushed.** -/
theorem deriv_innerPlace_pos {z : ℝ} (h : 0 < innerPush z) : 0 < deriv innerPlace z :=
  lt_of_lt_of_le (div_pos h (pow_pos (innerRadius_add_innerPush_pos z) 2))
    (push_le_deriv_innerPlace z)

theorem monotone_innerPlace : Monotone innerPlace :=
  monotone_of_deriv_nonneg differentiable_innerPlace deriv_innerPlace_nonneg

theorem innerPlace_mem (z : ℝ) : innerPlace z ∈ Icc (-1 : ℝ) 1 := by
  have hd := innerRadius_add_innerPush_pos z
  obtain ⟨h1, h2⟩ := abs_le.1 ((abs_le_innerRadius z).trans
    (le_add_of_nonneg_right (innerPush_mem z).1))
  exact ⟨(le_div_iff₀ hd).2 (by linarith), (div_le_iff₀ hd).2 (by linarith)⟩

theorem innerPlace_zero : innerPlace 0 = 0 :=
  zero_div _

/-- Beyond the push the level is that of a pole. -/
theorem innerPlace_of_ge {z : ℝ} (h : 9 / 40 ≤ z ^ 2) :
    innerPlace z = if 0 ≤ z then 1 else -1 := by
  rw [innerPlace, innerRadius_of_ge h, innerPush_of_ge h, add_zero]
  split_ifs with hz
  · rw [abs_of_nonneg hz, div_self]
    rintro rfl
    norm_num at h
  · have hz' := not_le.1 hz
    rw [abs_of_neg hz', div_neg, div_self hz'.ne]

theorem deriv_innerPlace_of_gt {z : ℝ} (h : 9 / 40 < z ^ 2) : deriv innerPlace z = 0 := by
  have hc : ∀ᶠ z' in 𝓝 z, 9 / 40 < z' ^ 2 :=
    (continuous_pow 2).continuousAt.eventually (eventually_gt_nhds h)
  rcases lt_or_ge z 0 with hz | hz
  · have e : innerPlace =ᶠ[𝓝 z] fun _ => (-1 : ℝ) := by
      filter_upwards [hc, eventually_lt_nhds hz] with z' h1 h2
      rw [innerPlace_of_ge h1.le, if_neg (not_le.2 h2)]
    rw [e.deriv_eq, deriv_const]
  · have hz0 : 0 < z := hz.lt_of_ne fun e => by
      rw [← e] at h
      norm_num at h
    have e : innerPlace =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
      filter_upwards [hc, eventually_gt_nhds hz0] with z' h1 h2
      rw [innerPlace_of_ge h1.le, if_pos h2.le]
    rw [e.deriv_eq, deriv_const]

theorem deriv_innerSlide_of_lt {η : ℝ} (h : η < 39 / 40) : deriv innerSlide η = 0 := by
  have e : innerSlide =ᶠ[𝓝 η] fun _ => (0 : ℝ) :=
    (eventually_lt_nhds h).mono fun _ hx => innerSlide_of_le hx.le
  rw [e.deriv_eq, deriv_const]

theorem innerSlide_mem {η : ℝ} (h : η ≤ 1) : innerSlide η ∈ Icc (0 : ℝ) (1 / 40) := by
  have h0 : 0 ≤ smoothStep (39 / 40) (197 / 200) η := smoothTransition.nonneg _
  have h1 : smoothStep (39 / 40) (197 / 200) η ≤ 1 := smoothTransition.le_one _
  rcases le_or_gt η (39 / 40) with h2 | h2
  · rw [innerSlide_of_le h2]
    norm_num
  · constructor <;> simp only [innerSlide] <;> nlinarith

/-- **The slide has slope at most `5`.** -/
theorem deriv_innerSlide_le (η : ℝ) : deriv innerSlide η ≤ 5 := by
  rcases lt_or_ge η (39 / 40) with h | h
  · rw [deriv_innerSlide_of_lt h]
    norm_num
  have hS := ((contDiff_smoothStep (39 / 40) (197 / 200)).differentiable (by simp) η).hasDerivAt
  have hd : HasDerivAt innerSlide _ η := hS.mul ((hasDerivAt_id η).const_sub 1)
  rw [hd.deriv]
  have h0 : 0 ≤ smoothStep (39 / 40) (197 / 200) η := smoothTransition.nonneg _
  have h1 := deriv_smoothStep_le (show (39 / 40 : ℝ) < 197 / 200 by norm_num) η
  have h2 := (monotone_smoothStep (show (39 / 40 : ℝ) < 197 / 200 by norm_num)).deriv_nonneg
    (x := η)
  norm_num at h1
  rcases le_or_gt η 1 with h3 | h3
  · nlinarith [mul_le_mul h1 (show 1 - η ≤ 1 / 40 by linarith) (by linarith) (by norm_num)]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos h2 (show 1 - η ≤ 0 by linarith)]

/-- The height stays above the slice with room. -/
theorem half_lt_innerLevel_radius (z : ℝ) : 1 / 2 < innerLevel (innerRadius z) := by
  have h := strictMono_innerLevel (one_div_twenty_lt_innerRadius z)
  rw [innerLevel_of_le (by norm_num)] at h
  linarith

/-- The shear of a diameter. -/
theorem shear_side_mul (above : Bool) {η : ℝ} (h : 1 / 2 ≤ η) :
    shear (side above * η) = -((2 + scale * side above) * η) := by
  cases above
  · rw [shear_of_neg_le (by simp [side]; linarith)]
    simp only [side, Bool.false_eq_true, if_false]
    ring
  · rw [shear_of_le (by simp [side]; linarith)]
    simp only [side, if_true]
    ring

theorem innerPoint_eq (above : Bool) (z : ℝ) :
    innerPoint above z = (side above * innerLevel (innerRadius z),
      innerSlide (innerLevel (innerRadius z)) * slot above -
        (2 + scale * side above) * innerLevel (innerRadius z),
      innerPlace z + innerSlide (innerLevel (innerRadius z)) * scale) := by
  rw [innerPoint, shear_side_mul above (half_lt_innerLevel_radius z).le]
  rfl

/-- **The velocity of the diameter.** -/
theorem hasDerivAt_innerPoint (above : Bool) (z : ℝ) :
    HasDerivAt (innerPoint above) (side above * innerRise z,
      deriv innerSlide (innerLevel (innerRadius z)) * innerRise z * slot above -
        (2 + scale * side above) * innerRise z,
      deriv innerPlace z + deriv innerSlide (innerLevel (innerRadius z)) * innerRise z * scale)
      z := by
  rw [show innerPoint above = _ from funext (innerPoint_eq above)]
  have hη := hasDerivAt_innerLevel_radius z
  have hs := (contDiff_innerSlide.differentiable (by simp) _).hasDerivAt.comp z hη
  exact (hη.const_mul _).prodMk (((hs.mul_const _).sub (hη.const_mul _)).prodMk
    ((differentiable_innerPlace z).hasDerivAt.add (hs.mul_const _)))

end DefectTQFT.FRS.SphereSketch

end
