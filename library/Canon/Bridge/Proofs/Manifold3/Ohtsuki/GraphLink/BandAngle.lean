/-
The angle along the band of an edge in its disc.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.BandHalf
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The angle along a band

Off the middle line of the band, `1 ≤ |y|`, the angle of the band in the disc changes monotonely
along it, from `l y` to a right angle turned back by the twist.

## Main results

* `Manifold3.GraphLink.bandAngle`, `Manifold3.GraphLink.bandPlane_eq_norm_mul_exp`,
  `Manifold3.GraphLink.contDiffAt_bandAngle`, `Manifold3.GraphLink.monotone_mul_bandAngle`,
  `Manifold3.GraphLink.bandAngle_middle`.
-/

open Set Function Real Filter
open scoped ContDiff Topology

noncomputable section

namespace Manifold3.GraphLink

open Clasper.ModelBridge (step)

/-- The angle of the band in the disc. -/
def bandAngle (b l x y : ℝ) : ℝ :=
  if x ≤ 64 / 25 then polarAngle b l x y else endAngle b (bandCore b l (x, y)).arg

/-- At depth at least `1 / 50` the core of the band is polar. -/
theorem bandCore_of_one_fiftieth_le {b l x : ℝ} (h : 1 / 50 ≤ bandDepth x) (y : ℝ) :
    bandCore b l (x, y) =
      (bandDepth x : ℂ) * Complex.exp ((bandSpeed b l * y : ℝ) * Complex.I) := by
  rw [bandCore, bandWidth_of_ge h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

/-- At that depth the argument of the core is the angle of the band's speed. -/
theorem arg_bandCore {b l x y : ℝ} (h : 1 / 50 ≤ bandDepth x) (hy : |bandSpeed b l * y| < π) :
    (bandCore b l (x, y)).arg = bandSpeed b l * y := by
  rw [bandCore_of_one_fiftieth_le h, Complex.arg_real_mul _ (by linarith : 0 < bandDepth x),
    Complex.arg_exp_mul_I]
  exact (toIocMod_eq_self two_pi_pos).2 ⟨(abs_lt.1 hy).1, by linarith [(abs_lt.1 hy).2, pi_pos]⟩

/-- Up to abscissa `257 / 100` the angle of the band is that of the polar part. -/
theorem bandAngle_of_le {b l x : ℝ} (h : x ≤ 257 / 100) {y : ℝ} (hy : |bandSpeed b l * y| < π) :
    bandAngle b l x y = polarAngle b l x y := by
  rcases le_or_gt x (64 / 25) with h0 | h0
  · rw [bandAngle, if_pos h0]
  · rw [bandAngle, if_neg (not_le.2 h0), arg_bandCore (one_fiftieth_le_bandDepth h) hy, polarAngle,
      angleWeight, Clasper.ModelBridge.step_eq_one (by norm_num) h0.le, sub_self, zero_mul,
      zero_add, one_mul]

/-- At first the angle is `l y`. -/
theorem bandAngle_start {b l x : ℝ} (h : x ≤ 639 / 250) (y : ℝ) : bandAngle b l x y = l * y := by
  rw [bandAngle, if_pos (by linarith), polarAngle, angleWeight,
    Clasper.ModelBridge.step_eq_zero (by norm_num) h, sub_zero, one_mul, zero_mul, add_zero]

/-- Off the middle line the elliptical point is outside the radius where the twist grows. -/
theorem two_mul_twistRadius_le_norm {b l : ℝ} (hb : |b| < 1) (hl : l ≠ 0) {x y : ℝ}
    (hy1 : 1 ≤ |y|) (hy : |bandSpeed b l * y| < π / 2) :
    2 * twistRadius (bandSpeed b l) ≤ ‖bandCore b l (x, y)‖ ∧ sin (bandSpeed b l * y) ≠ 0 := by
  set w := bandSpeed b l
  have hw : 0 < |w| := abs_pos.2 (left_ne_zero_of_mul (bandSpeed_mul_self_pos hb hl).ne')
  have hle : |w| ≤ |w * y| := by rw [abs_mul]; exact le_mul_of_one_le_right hw.le hy1
  have habs : ∀ t : ℝ, |t| < π / 2 → |sin t| = sin |t| := fun t ht => by
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h (by
        linarith [(abs_lt.1 ht).2, pi_pos]))]
    · rw [abs_of_neg h, sin_neg, abs_of_neg (sin_neg_of_neg_of_neg_pi_lt h (by
        linarith [(abs_lt.1 ht).1, pi_pos]))]
  have h1 : |sin w| = sin |w| := habs w (hle.trans_lt hy)
  have h2 : |sin (w * y)| = sin |w * y| := habs _ hy
  have hmono : sin |w| ≤ sin |w * y| :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hy.le hle
  have hpos : 0 < sin |w| := sin_pos_of_pos_of_lt_pi hw (by linarith [hle, pi_pos])
  have hne : sin (w * y) ≠ 0 := abs_pos.1 (by rw [h2]; linarith)
  refine ⟨?_, hne⟩
  rw [twistRadius, if_neg (abs_pos.1 (h1 ▸ hpos))]
  have him : |(bandCore b l (x, y)).im| = bandWidth (bandDepth x) * |sin (w * y)| := by
    simp only [bandCore]
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, mul_one, zero_add, add_zero]
    rw [abs_mul, abs_of_pos (bandWidth_pos _)]
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  rw [him, h1, h2]
  nlinarith [mul_le_mul_of_nonneg_right (one_hundredth_le_bandWidth (bandDepth x))
    (by linarith : 0 ≤ sin |w * y|)]

/-- The core is off the real axis where the sine of its angle is non-zero. -/
theorem im_bandCore_ne {b l x y : ℝ} (h : sin (bandSpeed b l * y) ≠ 0) :
    (bandCore b l (x, y)).im ≠ 0 := by
  simp only [bandCore]
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, mul_one, zero_add, add_zero]
  exact mul_ne_zero (bandWidth_pos _).ne' h

/-- **The band has its angle.** -/
theorem bandPlane_eq_norm_mul_exp {b l : ℝ} (hb : |b| < 1) (hl : l ≠ 0) {x y : ℝ}
    (hy1 : 1 ≤ |y|) (hy : |bandSpeed b l * y| < π / 2) :
    bandPlane b l x y =
        (‖bandPlane b l x y‖ : ℂ) * Complex.exp (bandAngle b l x y * Complex.I) ∧
      bandPlane b l x y ≠ 0 := by
  rcases le_or_gt x (64 / 25) with h | h
  · have hD := bandDepth_pos (show x < 13 / 5 by linarith)
    rw [bandAngle, if_pos h, norm_bandPlane_of_le h, bandPlane, if_pos h, polarPart]
    exact ⟨rfl, mul_ne_zero (by exact_mod_cast hD.ne') (Complex.exp_ne_zero _)⟩
  · obtain ⟨hr, hs⟩ := two_mul_twistRadius_le_norm (x := x) hb hl hy1 hy
    have hW : bandCore b l (x, y) ≠ 0 := fun e =>
      im_bandCore_ne (x := x) hs (by rw [e]; simp)
    rw [bandAngle, if_neg (not_le.2 h), bandPlane_eq_middlePart h, middlePart,
      norm_discTwist hb]
    refine ⟨?_, fun e => hW ?_⟩
    · conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (bandCore b l (x, y))]
      exact discTwist_polar (twistRadius_pos _) hb hr _
    · rw [← norm_eq_zero, ← norm_discTwist (r := twistRadius (bandSpeed b l)) hb, e, norm_zero]

/-- Near a point of the polar part the angle of the band is the polar one. -/
theorem bandAngle_eventuallyEq_polarAngle {b l : ℝ} {q : ℝ × ℝ} (hx : q.1 < 257 / 100)
    (hy : |bandSpeed b l * q.2| < π) :
    (fun q : ℝ × ℝ => bandAngle b l q.1 q.2) =ᶠ[𝓝 q] fun q => polarAngle b l q.1 q.2 := by
  filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hx),
    ((continuous_const.mul continuous_snd).abs.continuousAt).eventually (gt_mem_nhds hy)]
    with p hp hp'
  exact bandAngle_of_le hp.le hp'

/-- Near a point beyond the join the angle of the band is that of the turned core. -/
theorem bandAngle_eventuallyEq_middle (b l : ℝ) {q : ℝ × ℝ} (hx : 64 / 25 < q.1) :
    (fun q : ℝ × ℝ => bandAngle b l q.1 q.2) =ᶠ[𝓝 q]
      fun q => endAngle b (bandCore b l q).arg := by
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hx)] with p hp
  rw [bandAngle, if_neg (not_le.2 hp)]

/-- **The angle is smooth off the middle line.** -/
theorem contDiffAt_bandAngle {b l : ℝ} (hb : |b| < 1) (hl : l ≠ 0) {x y : ℝ}
    (hy1 : 1 ≤ |y|) (hy : |bandSpeed b l * y| < π / 2) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => bandAngle b l q.1 q.2) (x, y) := by
  rcases lt_or_ge x (257 / 100) with h | h
  · exact (contDiff_polarAngle hb l).contDiffAt.congr_of_eventuallyEq
      (bandAngle_eventuallyEq_polarAngle (q := (x, y)) h (by linarith [pi_pos]))
  · have hs := (two_mul_twistRadius_le_norm (x := x) hb hl hy1 hy).2
    have hslit : bandCore b l (x, y) ∈ Complex.slitPlane := Or.inr (im_bandCore_ne hs)
    have harg : ContDiffAt ℝ ∞ Complex.arg (bandCore b l (x, y)) := by
      have h1 := Complex.imCLM.contDiff.contDiffAt.comp (bandCore b l (x, y))
        ((Complex.contDiffAt_log hslit (n := ∞)).restrict_scalars ℝ)
      exact h1.congr_of_eventuallyEq (.of_forall fun w => (Complex.log_im w).symm)
    exact (((contDiff_mobiusAngle hb).sub contDiff_const).contDiffAt.comp (x, y)
      (harg.comp (x, y) (contDiff_bandCore b l).contDiffAt)).congr_of_eventuallyEq
      (bandAngle_eventuallyEq_middle b l (q := (x, y)) (show 64 / 25 < x by linarith))

/-- The slope of the Möbius angle lies between `(1 - |β|) / (1 + |β|)` and its inverse. -/
theorem mobiusAngle_slope_bounds {β : ℝ} (h : |β| < 1) (p : ℝ) :
    (1 - |β|) / (1 + |β|) ≤ (1 - β ^ 2) / (1 + 2 * β * sin p + β ^ 2) ∧
      (1 - β ^ 2) / (1 + 2 * β * sin p + β ^ 2) ≤ (1 + |β|) / (1 - |β|) := by
  have hN := mobiusAngle_normSq_pos h p
  have hbs : |β * sin p| ≤ |β| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg β) (abs_sin_le_one p)
  obtain ⟨l1, l2⟩ := abs_le.1 hbs
  have hs := sq_abs β
  have h0 := abs_nonneg β
  constructor
  · rw [div_le_div_iff₀ (by linarith) hN]
    nlinarith [mul_nonneg (show 0 ≤ 1 - |β| by linarith)
      (show 0 ≤ 2 * |β| - 2 * β * sin p by linarith)]
  · rw [div_le_div_iff₀ hN (by linarith)]
    nlinarith [mul_nonneg (show 0 ≤ 1 + |β| by linarith)
      (show 0 ≤ 2 * β * sin p + 2 * |β| by linarith)]

/-- The turned back angle is at least the straight one and at most its inverse multiple. -/
theorem endAngle_bounds {b : ℝ} (hb : |b| < 1) (p : ℝ) :
    (1 - |b|) / (1 + |b|) * p ^ 2 ≤ endAngle b p * p ∧
      |endAngle b p| ≤ (1 + |b|) / (1 - |b|) * |p| := by
  have hd : ∀ t, HasDerivAt (endAngle b) ((1 - b ^ 2) / (1 + 2 * b * sin t + b ^ 2)) t := fun t =>
    (hasDerivAt_mobiusAngle hb t).sub_const _
  have h0 : endAngle b 0 = 0 := by simp [endAngle, mobiusAngle_zero]
  set q := (1 - |b|) / (1 + |b|)
  set K := (1 + |b|) / (1 - |b|)
  have hq : 0 ≤ q := div_nonneg (by linarith) (by positivity)
  have hdlo : ∀ t, HasDerivAt (fun t => endAngle b t - q * t)
      ((1 - b ^ 2) / (1 + 2 * b * sin t + b ^ 2) - q) t := fun t =>
    ((hd t).sub ((hasDerivAt_id t).const_mul q)).congr_deriv (by ring)
  have hdhi : ∀ t, HasDerivAt (fun t => K * t - endAngle b t)
      (K - (1 - b ^ 2) / (1 + 2 * b * sin t + b ^ 2)) t := fun t =>
    (((hasDerivAt_id t).const_mul K).sub (hd t)).congr_deriv (by ring)
  have hlo : Monotone fun t => endAngle b t - q * t :=
    monotone_of_deriv_nonneg (fun t => (hdlo t).differentiableAt) fun t => by
      rw [(hdlo t).deriv]; exact sub_nonneg.2 (mobiusAngle_slope_bounds hb t).1
  have hhi : Monotone fun t => K * t - endAngle b t :=
    monotone_of_deriv_nonneg (fun t => (hdhi t).differentiableAt) fun t => by
      rw [(hdhi t).deriv]; exact sub_nonneg.2 (mobiusAngle_slope_bounds hb t).2
  rcases le_total 0 p with hp | hp
  · have a1 := hlo hp
    have a2 := hhi hp
    simp only [h0, mul_zero, sub_self] at a1 a2
    refine ⟨by nlinarith [mul_le_mul_of_nonneg_right (sub_nonneg.1 a1) hp], ?_⟩
    rw [abs_of_nonneg (le_trans (mul_nonneg hq hp) (sub_nonneg.1 a1)), abs_of_nonneg hp]
    linarith
  · have a1 := hlo hp
    have a2 := hhi hp
    simp only [h0, mul_zero, sub_self] at a1 a2
    refine ⟨by nlinarith [mul_le_mul_of_nonpos_right (show endAngle b p ≤ q * p by linarith) hp],
      ?_⟩
    rw [abs_of_nonpos (le_trans (show endAngle b p ≤ q * p by linarith)
      (mul_nonpos_of_nonneg_of_nonpos hq hp)), abs_of_nonpos hp]
    linarith

/-- The Möbius angle at the speed of the ellipses is ahead of the straight one. -/
theorem mul_le_endAngle_mul {b : ℝ} (hb : |b| < 1) (l y : ℝ) :
    l * y * (l * y) ≤ l * y * endAngle b (bandSpeed b l * y) := by
  set q := (1 - |b|) / (1 + |b|) with hq'
  set p := bandSpeed b l * y
  have hq : 0 < q := div_pos (by linarith) (by positivity)
  have e : l * y = q * p := by
    have h1 : 1 - |b| ≠ 0 := (sub_pos.2 hb).ne'
    show l * y = (1 - |b|) / (1 + |b|) * (l * (1 + |b|) / (1 - |b|) * y)
    field_simp
  rw [e]
  calc q * p * (q * p) = q * (q * p ^ 2) := by ring
    _ ≤ q * (endAngle b p * p) := mul_le_mul_of_nonneg_left (endAngle_bounds hb p).1 hq.le
    _ = q * p * endAngle b p := by ring

/-- **The angle goes on in the sense of `l y` along the band.** -/
theorem monotone_mul_bandAngle {b l : ℝ} (hb : |b| < 1) (hl : l ≠ 0) {y : ℝ}
    (hy1 : 1 ≤ |y|) (hy : |bandSpeed b l * y| < π / 2) :
    Monotone fun x => l * y * bandAngle b l x y := by
  have hdiff : ∀ x, DifferentiableAt ℝ (fun t => l * y * bandAngle b l t y) x := fun x =>
    (((contDiffAt_bandAngle (x := x) hb hl hy1 hy).comp x
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).const_mul _
  refine monotone_of_deriv_nonneg hdiff fun x => ?_
  rcases lt_or_ge x (257 / 100) with h | h
  · -- the weight grows towards the larger angle
    have hev : (fun t => l * y * bandAngle b l t y) =ᶠ[𝓝 x]
        fun t => l * y * polarAngle b l t y := by
      filter_upwards [gt_mem_nhds h] with t ht
      rw [bandAngle_of_le ht.le (by linarith [pi_pos])]
    obtain ⟨s, hs0, hs, -⟩ := Clasper.ModelBridge.exists_hasDerivAt_step
      (lo := (639 : ℝ) / 250) (hi := 64 / 25) (x := x) (by norm_num)
    have hd : HasDerivAt (fun t => l * y * polarAngle b l t y)
        (s * (l * y * endAngle b (bandSpeed b l * y) - l * y * (l * y))) x :=
      ((((hs.const_sub 1).mul_const _).add (hs.mul_const _)).const_mul (l * y)).congr_deriv
        (by ring)
    rw [hev.deriv_eq, hd.deriv]
    exact mul_nonneg hs0 (sub_nonneg.2 (mul_le_endAngle_mul hb l y))
  · -- the elliptical angle grows and the Möbius map keeps the sense
    have hev : (fun t => l * y * bandAngle b l t y) =ᶠ[𝓝 x]
        fun t => l * y * endAngle b (bandCore b l (t, y)).arg := by
      filter_upwards [lt_mem_nhds (show 64 / 25 < x by linarith)] with t ht
      rw [bandAngle, if_neg (not_le.2 ht)]
    have hs := (two_mul_twistRadius_le_norm (x := x) hb hl hy1 hy).2
    set w := bandSpeed b l
    set W := bandCore b l (x, y)
    have hslit : W ∈ Complex.slitPlane := Or.inr (im_bandCore_ne hs)
    obtain ⟨d, hd0, hD⟩ := exists_hasDerivAt_bandDepth x
    have hF := (hasDerivAt_bandWidth (bandDepth x)).comp x hD
    set D := bandDepth x
    set m := step (1 / 100 : ℝ) (1 / 50) D
    have hx' : HasDerivAt (fun t => bandCore b l (t, y))
        (((d * cos (w * y) : ℝ) : ℂ) + ((m * d * sin (w * y) : ℝ) : ℂ) * Complex.I) x :=
      ((hD.mul_const (cos (w * y))).ofReal_comp).add
        ((hF.mul_const (sin (w * y))).ofReal_comp.mul_const Complex.I)
    have harg : HasDerivAt (fun t => (bandCore b l (t, y)).arg)
        (((((d * cos (w * y) : ℝ) : ℂ) + ((m * d * sin (w * y) : ℝ) : ℂ) * Complex.I) / W).im)
          x := by
      have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hx'.clog_real hslit)
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp [Complex.log_im]
    have hd := (((hasDerivAt_mobiusAngle hb W.arg).comp x harg).sub_const (2 * arctan b)).const_mul
      (l * y)
    have hd' : HasDerivAt (fun t => l * y * endAngle b (bandCore b l (t, y)).arg) _ x := hd
    rw [hev.deriv_eq, hd'.deriv]
    have hpos : 0 < (1 - b ^ 2) / (1 + 2 * b * sin W.arg + b ^ 2) :=
      div_pos (sub_pos.2 ((sq_lt_one_iff_abs_lt_one b).2 hb)) (mobiusAngle_normSq_pos hb _)
    rw [mul_left_comm]
    refine mul_nonneg hpos.le ?_
    have hcos : 0 < cos (w * y) := cos_pos_of_mem_Ioo (abs_lt.1 hy)
    have hFD : D * m ≤ bandWidth D := by
      rcases le_or_gt D (1 / 100) with h' | h'
      · simp only [m,
          Clasper.ModelBridge.step_eq_zero (lo := (1 : ℝ) / 100) (hi := 1 / 50) (by norm_num) h']
        rw [mul_zero]; exact (bandWidth_pos _).le
      · exact (mul_le_of_le_one_right (by linarith) Clasper.ModelBridge.step_le_one).trans
          (self_le_bandWidth D)
    have hsign : 0 ≤ l * y * sin (w * y) := by
      obtain ⟨a0, a1⟩ := abs_lt.1 hy
      have hwy : l * y = (1 - |b|) / (1 + |b|) * (w * y) := by
        have h1 : 1 - |b| ≠ 0 := (sub_pos.2 hb).ne'
        show l * y = (1 - |b|) / (1 + |b|) * (l * (1 + |b|) / (1 - |b|) * y)
        field_simp
      rw [hwy, mul_assoc ((1 - |b|) / (1 + |b|))]
      refine mul_nonneg (div_nonneg (by linarith) (by positivity)) ?_
      rcases le_total 0 (w * y) with hp | hp
      · exact mul_nonneg hp (sin_nonneg_of_nonneg_of_le_pi hp (by linarith [pi_pos]))
      · exact mul_nonneg_of_nonpos_of_nonpos hp
          (sin_nonpos_of_nonpos_of_neg_pi_le hp (by linarith [pi_pos]))
    have him : ((((d * cos (w * y) : ℝ) : ℂ) + ((m * d * sin (w * y) : ℝ) : ℂ) * Complex.I) /
        W).im = -d * cos (w * y) * sin (w * y) * (bandWidth D - D * m) / Complex.normSq W := by
      simp only [W, bandCore]
      generalize cos (w * y) = c
      generalize sin (w * y) = u
      simp only [Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [him]
    have : 0 ≤ -d * cos (w * y) * (l * y * sin (w * y)) * (bandWidth D - D * m) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hcos.le) hsign) (by linarith)
    rw [← mul_div_assoc]
    exact div_nonneg (by linarith) (Complex.normSq_nonneg _)

/-- **At the middle the angle is a right angle in the sense of `l y`, turned back.** -/
theorem bandAngle_middle {b l : ℝ} (hb : |b| < 1) (hl : l ≠ 0) {y : ℝ}
    (hy1 : 1 ≤ |y|) (hy : |bandSpeed b l * y| < π / 2) :
    bandAngle b l (13 / 5) y = (if 0 < l * y then π / 2 else -(π / 2)) - 2 * arctan b := by
  have hs := (two_mul_twistRadius_le_norm (x := 13 / 5) hb hl hy1 hy).2
  have e : bandCore b l (13 / 5, y) =
      ((bandWidth 0 * sin (bandSpeed b l * y) : ℝ) : ℂ) * Complex.I := by
    simp [bandCore, bandDepth_middle]
  have hne : bandWidth 0 * sin (bandSpeed b l * y) ≠ 0 := mul_ne_zero (bandWidth_pos _).ne' hs
  have hwy : 0 < l * y ↔ 0 < bandSpeed b l * y := by
    have hK : 0 < (1 + |b|) / (1 - |b|) := div_pos (by positivity) (by linarith)
    rw [show bandSpeed b l * y = (1 + |b|) / (1 - |b|) * (l * y) by rw [bandSpeed]; ring,
      mul_pos_iff_of_pos_left hK]
  obtain ⟨a0, a1⟩ := abs_lt.1 hy
  rw [bandAngle, if_neg (by norm_num), e]
  by_cases hp : 0 < l * y
  · have : 0 < bandWidth 0 * sin (bandSpeed b l * y) :=
      mul_pos (bandWidth_pos _) (sin_pos_of_pos_of_lt_pi (hwy.1 hp) (by linarith [pi_pos]))
    rw [if_pos hp, Complex.arg_real_mul _ this, Complex.arg_I, endAngle, mobiusAngle_half_pi]
  · have hp' : bandSpeed b l * y < 0 := by
      refine lt_of_le_of_ne (not_lt.1 fun h => hp (hwy.2 h)) fun e0 => hs ?_
      rw [e0, sin_zero]
    have : bandWidth 0 * sin (bandSpeed b l * y) < 0 := mul_neg_of_pos_of_neg (bandWidth_pos _)
      (sin_neg_of_neg_of_neg_pi_lt hp' (by linarith [pi_pos]))
    rw [if_neg hp, show ((bandWidth 0 * sin (bandSpeed b l * y) : ℝ) : ℂ) * Complex.I =
      ((-(bandWidth 0 * sin (bandSpeed b l * y)) : ℝ) : ℂ) * -Complex.I by push_cast; ring,
      Complex.arg_real_mul _ (neg_pos.2 this), Complex.arg_neg_I, endAngle,
      show -(π / 2) = -(π / 2) from rfl, mobiusAngle_neg_half_pi]

end Manifold3.GraphLink
