/-
The plane coordinates of the band of an edge near one of its ends.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.BandTwist
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Convex.Deriv

/-!
# The band of an edge in the plane of its disc

Half of the band, `x ≤ 13/5` along it and `|y| ≤ 11/5` across, goes into the unit disc: at first
in polar coordinates, the radius `exp (-10 (x - 51/20))` and the angle `l y`, then in elliptical
coordinates that shrink onto a segment through the centre, twisted by the Möbius angle so that
the two halves of the band fit together.

## Main definitions and results

* `Manifold3.GraphLink.bandDepth`, `Manifold3.GraphLink.bandWidth`,
  `Manifold3.GraphLink.bandPlane`: the map.
* `Manifold3.GraphLink.contDiff_bandPlane`, `Manifold3.GraphLink.bandPlane_of_le`,
  `Manifold3.GraphLink.bandJacobian_mul_neg`: it is smooth, polar at first and of the orientation
  of `-l`.
-/

open Set Function Real Filter MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace Manifold3.GraphLink

open Clasper.ModelBridge (step mix)

/-- The radius along the half of the band, which ends as the distance to the middle. -/
def bandDepth (x : ℝ) : ℝ :=
  mix (64 / 25) (259 / 100) (fun x => exp (-10 * (x - 51 / 20))) (fun x => 13 / 5 - x) x

/-- The second semiaxis of the elliptical coordinates. -/
def bandWidth (X : ℝ) : ℝ := 1 / 50 + ∫ t in (1 / 50 : ℝ)..X, step (1 / 100) (1 / 50) t

/-- The speed of the elliptical angle across the band. -/
def bandSpeed (b l : ℝ) : ℝ := l * (1 + |b|) / (1 - |b|)

/-- The radius within which the twist has not begun. -/
def twistRadius (w : ℝ) : ℝ := if sin w = 0 then 1 / 200 else |sin w| / 200

/-- The weight of the Möbius angle. -/
def angleWeight (x : ℝ) : ℝ := step (639 / 250) (64 / 25) x

/-- The angle in the polar part of the band. -/
def polarAngle (b l x y : ℝ) : ℝ :=
  (1 - angleWeight x) * (l * y) + angleWeight x * endAngle b (bandSpeed b l * y)

/-- The polar part of the band. -/
def polarPart (b l : ℝ) (q : ℝ × ℝ) : ℂ :=
  (bandDepth q.1 : ℂ) * Complex.exp (polarAngle b l q.1 q.2 * Complex.I)

/-- The elliptical coordinates of the middle part of the band. -/
def bandCore (b l : ℝ) (q : ℝ × ℝ) : ℂ :=
  ((bandDepth q.1 * cos (bandSpeed b l * q.2) : ℝ) : ℂ) +
    ((bandWidth (bandDepth q.1) * sin (bandSpeed b l * q.2) : ℝ) : ℂ) * Complex.I

/-- The middle part of the band. -/
def middlePart (b l : ℝ) (q : ℝ × ℝ) : ℂ :=
  discTwist (twistRadius (bandSpeed b l)) b (bandCore b l q)

/-- The place in the unit disc of the point `(x, y)` of half the band. -/
def bandPlane (b l x y : ℝ) : ℂ :=
  if x ≤ 64 / 25 then polarPart b l (x, y) else middlePart b l (x, y)

/-- The Jacobian of the band. -/
def bandJacobian (b l x y : ℝ) : ℝ :=
  cross (fderiv ℝ (fun q : ℝ × ℝ => bandPlane b l q.1 q.2) (x, y) (1, 0))
    (fderiv ℝ (fun q : ℝ × ℝ => bandPlane b l q.1 q.2) (x, y) (0, 1))

/-! ### The radius and the second semiaxis -/

/-- The radius along the band is smooth. -/
theorem contDiff_bandDepth : ContDiff ℝ ∞ bandDepth :=
  Clasper.ModelBridge.contDiff_mix (contDiff_const.mul (contDiff_id.sub contDiff_const)).exp
    (contDiff_const.sub contDiff_id)

/-- The radius decreases. -/
theorem exists_hasDerivAt_bandDepth (x : ℝ) : ∃ d, d < 0 ∧ HasDerivAt bandDepth d x := by
  have hf : HasDerivAt (fun x => -exp (-10 * (x - 51 / 20)))
      (10 * exp (-10 * (x - 51 / 20))) x := by
    refine ((((hasDerivAt_id x).sub_const (51 / 20)).const_mul (-10)).exp.neg).congr_deriv ?_
    simp
    ring
  have hg : HasDerivAt (fun x : ℝ => -(13 / 5 - x)) 1 x :=
    (((hasDerivAt_id x).const_sub (13 / 5)).neg).congr_deriv (by ring)
  obtain ⟨d, hd, hm⟩ := Clasper.ModelBridge.exists_hasDerivAt_mix
    (lo := 64 / 25) (hi := 259 / 100) (by norm_num) hf (by positivity) hg one_pos fun hx => by
      linarith [add_one_le_exp (-10 * (x - 51 / 20)), hx.1, hx.2]
  refine ⟨-d, neg_lt_zero.2 hd, (hm.neg).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)⟩
  simp only [bandDepth, mix, Pi.neg_apply]
  ring

/-- The radius strictly decreases along the band. -/
theorem strictAnti_bandDepth : StrictAnti bandDepth :=
  strictAnti_of_deriv_neg fun x => by
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_bandDepth x
    rwa [h.deriv]

/-- Up to `64 / 25` the radius is exponential. -/
theorem bandDepth_of_le {x : ℝ} (h : x ≤ 64 / 25) : bandDepth x = exp (-10 * (x - 51 / 20)) :=
  Clasper.ModelBridge.mix_eq_left (by norm_num) h

/-- From `259 / 100` on the radius is the distance to the middle. -/
theorem bandDepth_of_ge {x : ℝ} (h : 259 / 100 ≤ x) : bandDepth x = 13 / 5 - x :=
  Clasper.ModelBridge.mix_eq_right (by norm_num) h

/-- The radius vanishes at the middle of the band. -/
theorem bandDepth_middle : bandDepth (13 / 5) = 0 := by
  rw [bandDepth_of_ge (by norm_num)]; norm_num

/-- The radius is positive before the middle. -/
theorem bandDepth_pos {x : ℝ} (h : x < 13 / 5) : 0 < bandDepth x :=
  bandDepth_middle ▸ strictAnti_bandDepth h

/-- The radius is non-negative up to the middle. -/
theorem bandDepth_nonneg {x : ℝ} (h : x ≤ 13 / 5) : 0 ≤ bandDepth x :=
  bandDepth_middle ▸ strictAnti_bandDepth.antitone h

/-- Up to `257 / 100` the radius is at least `1 / 50`. -/
theorem one_fiftieth_le_bandDepth {x : ℝ} (h : x ≤ 257 / 100) : 1 / 50 ≤ bandDepth x := by
  refine le_trans ?_ (strictAnti_bandDepth.antitone h)
  exact Clasper.ModelBridge.le_mix
    (by linarith [add_one_le_exp (-10 * ((257 : ℝ) / 100 - 51 / 20))]) (by norm_num)

/-- The derivative of the second semiaxis is the step from `1 / 100` to `1 / 50`. -/
theorem hasDerivAt_bandWidth (X : ℝ) :
    HasDerivAt bandWidth (step (1 / 100) (1 / 50) X) X := by
  have hc := (Clasper.ModelBridge.contDiff_step (lo := (1 : ℝ) / 100) (hi := 1 / 50)).continuous
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _

/-- The second semiaxis is smooth. -/
theorem contDiff_bandWidth : ContDiff ℝ ∞ bandWidth := by
  refine contDiff_infty_iff_deriv.2 ⟨fun X => (hasDerivAt_bandWidth X).differentiableAt, ?_⟩
  rw [show deriv bandWidth = step (1 / 100) (1 / 50) from
    funext fun X => (hasDerivAt_bandWidth X).deriv]
  exact Clasper.ModelBridge.contDiff_step

/-- The second semiaxis is monotone. -/
theorem monotone_bandWidth : Monotone bandWidth :=
  monotone_of_deriv_nonneg (fun X => (hasDerivAt_bandWidth X).differentiableAt) fun X => by
    rw [(hasDerivAt_bandWidth X).deriv]; exact Clasper.ModelBridge.step_nonneg

/-- The second semiaxis grows no faster than its argument. -/
theorem monotone_id_sub_bandWidth : Monotone fun X => X - bandWidth X := by
  have hd : ∀ X, HasDerivAt (fun X => X - bandWidth X) (1 - step (1 / 100) (1 / 50) X) X :=
    fun X => (hasDerivAt_id X).sub (hasDerivAt_bandWidth X)
  exact monotone_of_deriv_nonneg (fun X => (hd X).differentiableAt) fun X => by
    rw [(hd X).deriv, sub_nonneg]
    exact Clasper.ModelBridge.step_le_one

/-- From `1 / 50` on the second semiaxis equals the first. -/
theorem bandWidth_of_ge {X : ℝ} (h : 1 / 50 ≤ X) : bandWidth X = X := by
  rw [bandWidth, intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun t ht => ?_]
  · simp
  · rw [uIcc_of_le h] at ht
    exact Clasper.ModelBridge.step_eq_one (by norm_num) ht.1

/-- Up to `1 / 100` the second semiaxis is constant. -/
theorem bandWidth_of_le {X : ℝ} (h : X ≤ 1 / 100) : bandWidth X = bandWidth (1 / 100) := by
  have hc := (Clasper.ModelBridge.contDiff_step (lo := (1 : ℝ) / 100) (hi := 1 / 50)).continuous
  rw [bandWidth, bandWidth, ← intervalIntegral.integral_add_adjacent_intervals
    (b := (1 : ℝ) / 100) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_congr (a := (1 : ℝ) / 100) (b := X) (g := fun _ => (0 : ℝ))
      fun t ht => ?_]
  · simp
  · rw [uIcc_of_ge h] at ht
    exact Clasper.ModelBridge.step_eq_zero (by norm_num) ht.2

/-- The second semiaxis is at least the first. -/
theorem self_le_bandWidth (X : ℝ) : X ≤ bandWidth X := by
  rcases le_total X (1 / 50) with h | h
  · have := monotone_id_sub_bandWidth h
    simp only [bandWidth_of_ge (le_refl (1 / 50 : ℝ))] at this
    linarith
  · rw [bandWidth_of_ge h]

/-- The second semiaxis is at most the larger of the first and `1 / 50`. -/
theorem bandWidth_le {X : ℝ} : bandWidth X ≤ max X (1 / 50) := by
  rcases le_total X (1 / 50) with h | h
  · exact le_max_of_le_right ((monotone_bandWidth h).trans (bandWidth_of_ge le_rfl).le)
  · exact le_max_of_le_left (bandWidth_of_ge h).le

/-- The second semiaxis is at least `1 / 100`. -/
theorem one_hundredth_le_bandWidth (X : ℝ) : 1 / 100 ≤ bandWidth X := by
  have h0 : 1 / 100 ≤ bandWidth (1 / 100) := self_le_bandWidth _
  rcases le_total X (1 / 100) with h | h
  · rwa [bandWidth_of_le h]
  · exact h0.trans (monotone_bandWidth h)

/-- The second semiaxis is positive. -/
theorem bandWidth_pos (X : ℝ) : 0 < bandWidth X :=
  lt_of_lt_of_le (by norm_num) (one_hundredth_le_bandWidth X)

/-- The twist radius is positive. -/
theorem twistRadius_pos (w : ℝ) : 0 < twistRadius w := by
  rw [twistRadius]
  split_ifs with h
  · norm_num
  · exact div_pos (abs_pos.2 h) (by norm_num)

/-- Twice the twist radius is at most `1 / 100`. -/
theorem two_mul_twistRadius_le (w : ℝ) : 2 * twistRadius w ≤ 1 / 100 := by
  rw [twistRadius]
  split_ifs
  · norm_num
  · linarith [abs_sin_le_one w]

/-- The twist radius depends only on the absolute value of the speed. -/
theorem twistRadius_congr {v w : ℝ} (h : |v| = |w|) : twistRadius v = twistRadius w := by
  have : |sin v| = |sin w| := by
    rcases abs_eq_abs.1 h with rfl | rfl <;> simp
  simp only [twistRadius, this, ← abs_eq_zero (a := sin v), ← abs_eq_zero (a := sin w)]

/-! ### The two parts -/

/-- Up to `257 / 100` the elliptical coordinates are polar ones. -/
theorem bandCore_of_le {b l x : ℝ} (h : x ≤ 257 / 100) (y : ℝ) :
    bandCore b l (x, y) =
      (bandDepth x : ℂ) * Complex.exp ((bandSpeed b l * y : ℝ) * Complex.I) := by
  rw [bandCore, bandWidth_of_ge (one_fiftieth_le_bandDepth h), Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

/-- On the overlap `64 / 25 ≤ x ≤ 257 / 100` the middle and polar parts agree. -/
theorem middlePart_eq_polarPart {b l : ℝ} (hb : |b| < 1) {x : ℝ} (h0 : 64 / 25 ≤ x)
    (h1 : x ≤ 257 / 100) (y : ℝ) : middlePart b l (x, y) = polarPart b l (x, y) := by
  have hD := one_fiftieth_le_bandDepth h1
  rw [middlePart, bandCore_of_le h1, discTwist_polar (twistRadius_pos _) hb
    (by linarith [two_mul_twistRadius_le (bandSpeed b l)]), polarPart, polarAngle, angleWeight,
    Clasper.ModelBridge.step_eq_one (by norm_num) h0, sub_self, zero_mul, zero_add, one_mul]

/-- Up to `257 / 100` the band is its polar part. -/
theorem bandPlane_eq_polarPart {b l : ℝ} (hb : |b| < 1) {x : ℝ} (h : x ≤ 257 / 100) (y : ℝ) :
    bandPlane b l x y = polarPart b l (x, y) := by
  rcases le_or_gt x (64 / 25) with h0 | h0
  · rw [bandPlane, if_pos h0]
  · rw [bandPlane, if_neg (not_le.2 h0), middlePart_eq_polarPart hb h0.le h y]

/-- Beyond `64 / 25` the band is its middle part. -/
theorem bandPlane_eq_middlePart {b l : ℝ} {x : ℝ} (h : 64 / 25 < x) (y : ℝ) :
    bandPlane b l x y = middlePart b l (x, y) := by
  rw [bandPlane, if_neg (not_le.2 h)]

/-- Near a point before `257 / 100` the band is its polar part. -/
theorem bandPlane_eventuallyEq_polarPart {b l : ℝ} (hb : |b| < 1) {q : ℝ × ℝ}
    (h : q.1 < 257 / 100) :
    (fun q : ℝ × ℝ => bandPlane b l q.1 q.2) =ᶠ[𝓝 q] polarPart b l :=
  (continuous_fst.continuousAt.eventually (gt_mem_nhds h)).mono fun p hp =>
    bandPlane_eq_polarPart hb hp.le p.2

/-- Near a point beyond `64 / 25` the band is its middle part. -/
theorem bandPlane_eventuallyEq_middlePart (b l : ℝ) {q : ℝ × ℝ} (h : 64 / 25 < q.1) :
    (fun q : ℝ × ℝ => bandPlane b l q.1 q.2) =ᶠ[𝓝 q] middlePart b l :=
  (continuous_fst.continuousAt.eventually (lt_mem_nhds h)).mono fun p hp =>
    bandPlane_eq_middlePart hp p.2

/-- The angle of the polar part is smooth. -/
theorem contDiff_polarAngle {b : ℝ} (hb : |b| < 1) (l : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => polarAngle b l q.1 q.2 := by
  have hw : ContDiff ℝ ∞ fun q : ℝ × ℝ => angleWeight q.1 :=
    Clasper.ModelBridge.contDiff_step.comp contDiff_fst
  exact ((contDiff_const.sub hw).mul (contDiff_const.mul contDiff_snd)).add
    (hw.mul (((contDiff_mobiusAngle hb).comp (contDiff_const.mul contDiff_snd)).sub contDiff_const))

/-- The polar part is smooth. -/
theorem contDiff_polarPart {b : ℝ} (hb : |b| < 1) (l : ℝ) : ContDiff ℝ ∞ (polarPart b l) :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_bandDepth.comp contDiff_fst)).mul
    ((Complex.ofRealCLM.contDiff.comp (contDiff_polarAngle hb l)).mul contDiff_const).cexp

/-- The elliptical coordinates are smooth. -/
theorem contDiff_bandCore (b l : ℝ) : ContDiff ℝ ∞ (bandCore b l) :=
  (Complex.ofRealCLM.contDiff.comp ((contDiff_bandDepth.comp contDiff_fst).mul
    (contDiff_cos.comp (contDiff_const.mul contDiff_snd)))).add
    ((Complex.ofRealCLM.contDiff.comp (((contDiff_bandWidth.comp contDiff_bandDepth).comp
      contDiff_fst).mul (contDiff_sin.comp (contDiff_const.mul contDiff_snd)))).mul
      contDiff_const)

/-- The middle part is smooth. -/
theorem contDiff_middlePart {b : ℝ} (hb : |b| < 1) (l : ℝ) : ContDiff ℝ ∞ (middlePart b l) :=
  (contDiff_discTwist (twistRadius_pos _) hb).comp (contDiff_bandCore b l)

/-- **The band is smooth.** -/
theorem contDiff_bandPlane {b : ℝ} (hb : |b| < 1) (l : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => bandPlane b l q.1 q.2 := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  rcases lt_or_ge q.1 (257 / 100) with h | h
  · exact (contDiff_polarPart hb l).contDiffAt.congr_of_eventuallyEq
      (bandPlane_eventuallyEq_polarPart hb h)
  · exact (contDiff_middlePart hb l).contDiffAt.congr_of_eventuallyEq
      (bandPlane_eventuallyEq_middlePart b l (by linarith))

/-- **At first the band is polar.** -/
theorem bandPlane_of_le {b l x : ℝ} (h : x ≤ 639 / 250) (y : ℝ) :
    bandPlane b l x y =
      ((exp (-10 * (x - 51 / 20)) : ℝ) : ℂ) * Complex.exp ((l * y : ℝ) * Complex.I) := by
  rw [bandPlane, if_pos (by linarith), polarPart, bandDepth_of_le (by linarith), polarAngle,
    angleWeight, Clasper.ModelBridge.step_eq_zero (by norm_num) h, sub_zero, one_mul, zero_mul,
    add_zero]

/-! ### The Jacobian -/

/-- The differential on `(1, 0)` is the derivative in the first variable. -/
theorem fderiv_apply_fst {G : ℝ × ℝ → ℂ} {q : ℝ × ℝ} {d : ℂ} (hG : DifferentiableAt ℝ G q)
    (h : HasDerivAt (fun t => G (t, q.2)) d q.1) : fderiv ℝ G q (1, 0) = d :=
  (hG.hasFDerivAt.comp_hasDerivAt (l := G) q.1
    ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).unique h

/-- The differential on `(0, 1)` is the derivative in the second variable. -/
theorem fderiv_apply_snd {G : ℝ × ℝ → ℂ} {q : ℝ × ℝ} {d : ℂ} (hG : DifferentiableAt ℝ G q)
    (h : HasDerivAt (fun t => G (q.1, t)) d q.2) : fderiv ℝ G q (0, 1) = d :=
  (hG.hasFDerivAt.comp_hasDerivAt (l := G) q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).unique h

/-- The elliptical speed has the sign of the polar speed. -/
theorem bandSpeed_mul_self_pos {b l : ℝ} (hb : |b| < 1) (hl : l ≠ 0) : 0 < bandSpeed b l * l := by
  rw [bandSpeed, show l * (1 + |b|) / (1 - |b|) * l = l ^ 2 * ((1 + |b|) / (1 - |b|)) by ring]
  exact mul_pos (by positivity) (div_pos (by positivity) (by linarith))

/-- The derivative of the polar angle across the band, in closed form. -/
theorem hasDerivAt_polarAngle_snd {b : ℝ} (hb : |b| < 1) (l x y : ℝ) :
    HasDerivAt (polarAngle b l x) ((1 - angleWeight x) * l + angleWeight x *
      (bandSpeed b l * ((1 - b ^ 2) / (1 + 2 * b * sin (bandSpeed b l * y) + b ^ 2)))) y :=
  (((hasDerivAt_id y).const_mul l).const_mul _).add
    ((((hasDerivAt_mobiusAngle hb _).comp y ((hasDerivAt_id y).const_mul _)).sub_const _).const_mul
      _) |>.congr_deriv (by simp only [id]; ring)

/-- The angle of the polar part goes across in the sense of `l`. -/
theorem polarAngle_deriv_mul_pos {b l : ℝ} (hb : |b| < 1) (hl : l ≠ 0) (x y : ℝ) :
    0 < ((1 - angleWeight x) * l + angleWeight x *
      (bandSpeed b l * ((1 - b ^ 2) / (1 + 2 * b * sin (bandSpeed b l * y) + b ^ 2)))) * l := by
  set m := (1 - b ^ 2) / (1 + 2 * b * sin (bandSpeed b l * y) + b ^ 2)
  have hm : 0 < bandSpeed b l * l * m := mul_pos (bandSpeed_mul_self_pos hb hl)
    (div_pos (sub_pos.2 ((sq_lt_one_iff_abs_lt_one b).2 hb)) (mobiusAngle_normSq_pos hb _))
  have hl2 : 0 < l * l := mul_self_pos.2 hl
  have h0 : 0 ≤ angleWeight x := Clasper.ModelBridge.step_nonneg
  have h1 : angleWeight x ≤ 1 := Clasper.ModelBridge.step_le_one
  have := (convex_Ioi (0 : ℝ)) (mem_Ioi.2 hl2) (mem_Ioi.2 hm) (sub_nonneg.2 h1) h0
    (sub_add_cancel 1 _)
  simp only [smul_eq_mul, mem_Ioi] at this
  linarith

/-- The Jacobian of the polar part has the sign opposite to the speed. -/
theorem cross_polarPart {b l : ℝ} (hb : |b| < 1) (hl : l ≠ 0) {x : ℝ} (hx : x < 13 / 5) (y : ℝ) :
    cross (fderiv ℝ (polarPart b l) (x, y) (1, 0)) (fderiv ℝ (polarPart b l) (x, y) (0, 1)) * l <
      0 := by
  have hd := (contDiff_polarPart hb l).differentiable (by simp) (x, y)
  obtain ⟨d, hd0, hD⟩ := exists_hasDerivAt_bandDepth x
  have hw : DifferentiableAt ℝ (fun t => polarAngle b l t y) x := ((contDiff_polarAngle hb l).comp
    (contDiff_id.prodMk (contDiff_const (c := y)))).differentiable (by simp) x
  have hx' := hD.ofReal_comp.mul ((hw.hasDerivAt.ofReal_comp.mul_const Complex.I).cexp)
  have hy' :=
    (((hasDerivAt_polarAngle_snd hb l x y).ofReal_comp.mul_const Complex.I).cexp).const_mul
    ((bandDepth x : ℝ) : ℂ)
  rw [fderiv_apply_fst hd hx', fderiv_apply_snd hd hy']
  set p := polarAngle b l x y with hp
  set u := deriv (fun t => polarAngle b l t y) x
  set k := (1 - angleWeight x) * l + angleWeight x *
    (bandSpeed b l * ((1 - b ^ 2) / (1 + 2 * b * sin (bandSpeed b l * y) + b ^ 2)))
  have hk : 0 < k * l := polarAngle_deriv_mul_pos hb hl x y
  have e : ∀ v : ℝ, cross ((d : ℂ) * Complex.exp (p * Complex.I) +
      (bandDepth x : ℂ) * (Complex.exp (p * Complex.I) * ((v : ℂ) * Complex.I)))
      ((bandDepth x : ℂ) * (Complex.exp (p * Complex.I) * ((k : ℂ) * Complex.I))) =
        bandDepth x * d * k := fun v => by
    simp [cross, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination bandDepth x * d * k * Real.sin_sq_add_cos_sq p
  simp only [← hp] at *
  rw [e, mul_assoc]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (bandDepth_pos hx) hd0) hk

/-- The middle part has the orientation of `-l`. -/
theorem cross_middlePart {b l : ℝ} (hb : |b| < 1) (hl : l ≠ 0) {x y : ℝ}
    (hy : |bandSpeed b l * y| < π / 2) :
    cross (fderiv ℝ (middlePart b l) (x, y) (1, 0)) (fderiv ℝ (middlePart b l) (x, y) (0, 1)) * l <
      0 := by
  set r := twistRadius (bandSpeed b l)
  have hT := (contDiff_discTwist (twistRadius_pos (bandSpeed b l)) hb).differentiable (by simp)
    (bandCore b l (x, y))
  have hC := (contDiff_bandCore b l).differentiable (by simp) (x, y)
  rw [show middlePart b l = discTwist r b ∘ bandCore b l from rfl, fderiv_comp _ hT hC,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, cross_map, mul_assoc]
  refine mul_neg_of_pos_of_neg (twistDet_pos (twistRadius_pos _) hb _) ?_
  obtain ⟨d, hd0, hD⟩ := exists_hasDerivAt_bandDepth x
  have hF := (hasDerivAt_bandWidth (bandDepth x)).comp x hD
  set w := bandSpeed b l
  set D := bandDepth x
  set F := bandWidth D
  set m := step (1 / 100 : ℝ) (1 / 50) D
  have hx' : HasDerivAt (fun t => bandCore b l (t, y))
      (((d * cos (w * y) : ℝ) : ℂ) + ((m * d * sin (w * y) : ℝ) : ℂ) * Complex.I) x :=
    ((hD.mul_const (cos (w * y))).ofReal_comp).add
      ((hF.mul_const (sin (w * y))).ofReal_comp.mul_const Complex.I)
  have hw : HasDerivAt (fun t : ℝ => w * t) w y :=
    ((hasDerivAt_id y).const_mul w).congr_deriv (mul_one w)
  have hy' : HasDerivAt (fun t => bandCore b l (x, t))
      (((D * (-sin (w * y) * w) : ℝ) : ℂ) + ((F * (cos (w * y) * w) : ℝ) : ℂ) * Complex.I) y :=
    ((hw.cos.const_mul D).ofReal_comp).add ((hw.sin.const_mul F).ofReal_comp.mul_const _)
  rw [fderiv_apply_fst hC hx', fderiv_apply_snd hC hy']
  have hcos : 0 < cos (w * y) := cos_pos_of_mem_Ioo ⟨(abs_lt.1 hy).1, (abs_lt.1 hy).2⟩
  have hm : 0 ≤ D * m := by
    rcases le_or_gt D (1 / 100) with h | h
    · simp [m,
        Clasper.ModelBridge.step_eq_zero (lo := (1 : ℝ) / 100) (hi := 1 / 50) (by norm_num) h]
    · exact mul_nonneg (by linarith) Clasper.ModelBridge.step_nonneg
  have key : 0 < F * cos (w * y) ^ 2 + D * m * sin (w * y) ^ 2 :=
    add_pos_of_pos_of_nonneg (mul_pos (bandWidth_pos _) (by positivity))
      (mul_nonneg hm (sq_nonneg _))
  have hwl : 0 < w * l := bandSpeed_mul_self_pos hb hl
  have e : cross (((d * cos (w * y) : ℝ) : ℂ) + ((m * d * sin (w * y) : ℝ) : ℂ) * Complex.I)
      (((D * (-sin (w * y) * w) : ℝ) : ℂ) + ((F * (cos (w * y) * w) : ℝ) : ℂ) * Complex.I) =
      d * w * (F * cos (w * y) ^ 2 + D * m * sin (w * y) ^ 2) := by
    generalize cos (w * y) = c
    generalize sin (w * y) = s
    simp [cross]
    ring
  rw [e, show d * w * (F * cos (w * y) ^ 2 + D * m * sin (w * y) ^ 2) * l =
    d * (w * l * (F * cos (w * y) ^ 2 + D * m * sin (w * y) ^ 2)) by ring]
  exact mul_neg_of_neg_of_pos hd0 (mul_pos hwl key)

/-- A small enough speed keeps the elliptical angle within a quarter turn across the band. -/
theorem abs_bandSpeed_mul_lt {b l y : ℝ} (hω : |bandSpeed b l| * (11 / 5) < π / 2)
    (hy : |y| ≤ 11 / 5) : |bandSpeed b l * y| < π / 2 := by
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left hy (abs_nonneg _)).trans_lt hω

/-- **The band has the orientation of `-l`**, beyond the middle too. -/
theorem bandJacobian_mul_neg {b l : ℝ} (hb : |b| < 1) (hl : l ≠ 0)
    (hω : |bandSpeed b l| * (11 / 5) < π / 2) {x y : ℝ} (hy : |y| ≤ 11 / 5) :
    bandJacobian b l x y * l < 0 := by
  rcases lt_or_ge x (257 / 100) with h | h
  · rw [bandJacobian,
      (bandPlane_eventuallyEq_polarPart hb (q := (x, y)) h).fderiv_eq]
    exact cross_polarPart hb hl (by linarith) y
  · rw [bandJacobian,
      (bandPlane_eventuallyEq_middlePart b l (q := (x, y))
        (show 64 / 25 < x by linarith)).fderiv_eq]
    exact cross_middlePart hb hl (abs_bandSpeed_mul_lt hω hy)

end Manifold3.GraphLink
