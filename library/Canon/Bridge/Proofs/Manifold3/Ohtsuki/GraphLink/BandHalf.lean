/-
The two halves of the band of an edge in the disc.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.BandPlane

/-!
# The halves of a band in the disc

Half of the band is embedded; it meets the unit circle where it is polar, and the other half,
turned by the half turn and the twice doubled twist, meets it in the middle segment only.

## Main results

* `Manifold3.GraphLink.injOn_bandPlane`, `Manifold3.GraphLink.norm_bandPlane_lt_one_iff`
* `Manifold3.GraphLink.bandPlane_middle_match`, `Manifold3.GraphLink.eq_middle_of_bandPlane_eq`
-/

open Set Function Real Filter
open scoped ContDiff Topology

noncomputable section

namespace Manifold3.GraphLink

/-- On `[0, 1]` the arctangent lies above its chord. -/
theorem quarter_pi_mul_le_arctan {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : π / 4 * q ≤ arctan q := by
  set g : ℝ → ℝ := fun t => arctan t - π / 4 * t
  have hd : ∀ t, HasDerivAt g (1 / (1 + t ^ 2) - π / 4) t := fun t =>
    (hasDerivAt_arctan t).sub (((hasDerivAt_id t).const_mul _).congr_deriv (mul_one _))
  have hc : ConcaveOn ℝ (Icc 0 1) g := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_
    intro s hs t ht hst
    rw [interior_Icc] at hs ht
    rw [(hd s).deriv, (hd t).deriv]
    gcongr
    exact hs.1.le
  have := hc.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) (sub_nonneg.2 h1) h0
    (sub_add_cancel 1 q)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, g, arctan_zero, arctan_one, sub_self] at this
  linarith

/-- The straight angle of a point of half the band, and the twice doubled twist, make less than a
right angle. -/
theorem abs_mul_add_lt {b l y : ℝ} (hb : |b| < 1) (hω : |bandSpeed b l * y| < π / 2) :
    |l * y| + 2 * |arctan b| < π / 2 := by
  set β := |b|
  have hβ : 0 ≤ β := abs_nonneg b
  set q := (1 - β) / (1 + β) with hq
  have hq0 : 0 < q := div_pos (by linarith) (by linarith)
  have hq1 : q ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hqm : β * q < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hβ hq1) hb
  have hsum : arctan β + arctan q = π / 4 := by
    rw [arctan_add hqm, ← arctan_one]
    congr 1
    rw [div_eq_one_iff_eq (by linarith), hq]
    field_simp
    ring
  have hl : |l * y| = q * |bandSpeed b l * y| := by
    have e : l * y = q * (bandSpeed b l * y) := by
      have h1 : 1 - |b| ≠ 0 := (sub_pos.2 hb).ne'
      have h2 : 1 + |b| ≠ 0 := by positivity
      show l * y = (1 - |b|) / (1 + |b|) * (l * (1 + |b|) / (1 - |b|) * y)
      field_simp
    rw [e, abs_mul, abs_of_pos hq0]
  have ha : |arctan b| = arctan β := by
    rcases le_or_gt 0 b with h | h
    · rw [abs_of_nonneg (show 0 ≤ arctan b from arctan_zero ▸ arctan_strictMono.monotone h),
        show β = b from abs_of_nonneg h]
    · rw [abs_of_neg (show arctan b < 0 from arctan_zero ▸ arctan_strictMono h),
        show β = -b from abs_of_neg h, arctan_neg]
  have := quarter_pi_mul_le_arctan hq0.le hq1
  rw [hl, ha]
  nlinarith [mul_lt_mul_of_pos_left hω hq0]

/-- The angle of the polar part is within a right angle of the turned back middle. -/
theorem abs_polarAngle_add_lt {b l : ℝ} (hb : |b| < 1) (x : ℝ) {y : ℝ}
    (hω : |bandSpeed b l * y| < π / 2) : |polarAngle b l x y + 2 * arctan b| < π / 2 := by
  have h1 : l * y + 2 * arctan b ∈ Ioo (-(π / 2)) (π / 2) := by
    refine abs_lt.1 ((abs_add_le _ _).trans_lt ?_)
    rw [abs_mul 2, abs_of_pos (two_pos (α := ℝ))]
    exact abs_mul_add_lt hb hω
  have h2 : mobiusAngle b (bandSpeed b l * y) ∈ Ioo (-(π / 2)) (π / 2) :=
    abs_lt.1 (mobiusAngle_mem hb hω)
  have := (convex_Ioo (-(π / 2)) (π / 2)) h1 h2
    (sub_nonneg.2
      (Clasper.ModelBridge.step_le_one (lo := (639 : ℝ) / 250) (hi := 64 / 25) (x := x)))
    Clasper.ModelBridge.step_nonneg (sub_add_cancel 1 _)
  simp only [smul_eq_mul] at this
  rw [polarAngle, endAngle, abs_lt]
  simp only [angleWeight] at *
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- At a fixed abscissa the angle of the polar part is injective in the ordinate, for a non-zero
rate. -/
theorem polarAngle_strict {b l : ℝ} (hb : |b| < 1) (hl : l ≠ 0) (x : ℝ) :
    Injective (polarAngle b l x) := by
  have hd := fun y => (hasDerivAt_polarAngle_snd hb l x y).mul_const l
  have : StrictMono fun y => polarAngle b l x y * l := strictMono_of_deriv_pos fun y => by
    rw [(hd y).deriv]; exact polarAngle_deriv_mul_pos hb hl x y
  intro y y' h
  exact this.injective (congrArg (· * l) h)

/-- Where the band leaves its polar part it is still at depth at least `9 / 10`. -/
theorem bandDepth_at_join : 9 / 10 ≤ bandDepth (64 / 25) := by
  rw [bandDepth_of_le le_rfl]
  linarith [add_one_le_exp (-10 * ((64 : ℝ) / 25 - 51 / 20))]

/-- The polar part at an abscissa has the radius of the depth there. -/
theorem norm_polarPart (b l : ℝ) {x : ℝ} (hx : x ≤ 13 / 5) (y : ℝ) :
    ‖polarPart b l (x, y)‖ = bandDepth x := by
  rw [polarPart, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_of_nonneg (bandDepth_nonneg hx)]

/-- The core of the band lies within the larger of the depth and `1 / 50`. -/
theorem norm_bandCore_le (b l : ℝ) {x : ℝ} (hx : x ≤ 13 / 5) (y : ℝ) :
    ‖bandCore b l (x, y)‖ ≤ max (bandDepth x) (1 / 50) := by
  refine le_trans ?_ bandWidth_le
  rw [← sq_le_sq₀ (norm_nonneg _) (bandWidth_pos _).le, Complex.sq_norm, Complex.normSq_apply]
  have hDF := pow_le_pow_left₀ (bandDepth_nonneg hx) (self_le_bandWidth (bandDepth x)) 2
  simp only [bandCore]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  nlinarith [mul_le_mul_of_nonneg_right hDF (sq_nonneg (cos (bandSpeed b l * y))),
    Real.sin_sq_add_cos_sq (bandSpeed b l * y)]

/-- Past the join the band is nearer to the centre than at the join. -/
theorem norm_bandPlane_lt_join {b l : ℝ} (hb : |b| < 1) {x : ℝ} (h0 : 64 / 25 < x)
    (hx : x ≤ 13 / 5) (y : ℝ) : ‖bandPlane b l x y‖ < bandDepth (64 / 25) := by
  rw [bandPlane_eq_middlePart h0, middlePart, norm_discTwist hb]
  exact (norm_bandCore_le b l hx y).trans_lt
    (max_lt (strictAnti_bandDepth h0) (by linarith [bandDepth_at_join]))

/-- Up to the join the band has the radius of the depth. -/
theorem norm_bandPlane_of_le {b l x : ℝ} (h0 : x ≤ 64 / 25) (y : ℝ) :
    ‖bandPlane b l x y‖ = bandDepth x := by
  rw [bandPlane, if_pos h0, norm_polarPart b l (by linarith)]

/-- The band starts on the unit circle. -/
theorem bandDepth_start : bandDepth (51 / 20) = 1 := by
  rw [bandDepth_of_le (by norm_num)]; simp

/-- **Half the band is inside the circle exactly from `x = 51/20` on**, and on it there. -/
theorem norm_bandPlane_lt_one_iff {b l : ℝ} (hb : |b| < 1) {x : ℝ} (hx : x ≤ 13 / 5) (y : ℝ) :
    (‖bandPlane b l x y‖ < 1 ↔ 51 / 20 < x) ∧ (‖bandPlane b l x y‖ = 1 ↔ x = 51 / 20) := by
  rcases le_or_gt x (64 / 25) with h | h
  · rw [norm_bandPlane_of_le h, ← bandDepth_start]
    exact ⟨strictAnti_bandDepth.lt_iff_gt, strictAnti_bandDepth.injective.eq_iff⟩
  · have h1 : ‖bandPlane b l x y‖ < 1 := (norm_bandPlane_lt_join hb h hx y).trans
      (bandDepth_start ▸ strictAnti_bandDepth (show (51 : ℝ) / 20 < 64 / 25 by norm_num))
    exact ⟨iff_of_true h1 (by linarith), iff_of_false h1.ne (by linarith)⟩

/-- The core of half the band is injective in its two coordinates. -/
theorem bandCore_injective {b l x y x' y' : ℝ} (hb : |b| < 1) (hl : l ≠ 0) (hx : x ≤ 13 / 5)
    (hx' : x' ≤ 13 / 5) (hy : |bandSpeed b l * y| < π / 2) (hy' : |bandSpeed b l * y'| < π / 2)
    (h : bandCore b l (x, y) = bandCore b l (x', y')) : x = x' ∧ y = y' := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [bandCore] at hre him
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, sub_zero,
    add_zero, zero_add] at hre him
  have hw : bandSpeed b l ≠ 0 := left_ne_zero_of_mul (bandSpeed_mul_self_pos hb hl).ne'
  obtain ⟨a0, a1⟩ := abs_lt.1 hy
  obtain ⟨c0, c1⟩ := abs_lt.1 hy'
  have key : ∀ {x x' y y' : ℝ}, x' ≤ 13 / 5 → |bandSpeed b l * y| < π / 2 →
      |bandSpeed b l * y'| < π / 2 →
      bandDepth x * cos (bandSpeed b l * y) = bandDepth x' * cos (bandSpeed b l * y') →
      bandWidth (bandDepth x) * sin (bandSpeed b l * y) =
        bandWidth (bandDepth x') * sin (bandSpeed b l * y') →
      bandDepth x' < bandDepth x → False := by
    intro x x' y y' hx' hy hy' e1 e2 hlt
    set c := cos (bandSpeed b l * y)
    set c' := cos (bandSpeed b l * y')
    set s := sin (bandSpeed b l * y)
    set s' := sin (bandSpeed b l * y')
    have hc : 0 < c := cos_pos_of_mem_Ioo (abs_lt.1 hy)
    have hD0 : 0 ≤ bandDepth x' := bandDepth_nonneg hx'
    have hD' : 0 < bandDepth x' := by
      rcases eq_or_lt_of_le hD0 with e | e
      · exact absurd e1 (by rw [← e, zero_mul]; exact (mul_pos (e ▸ hlt) hc).ne')
      · exact e
    have hc' : c < c' := by
      have : bandDepth x' * c < bandDepth x' * c' := e1 ▸ mul_lt_mul_of_pos_right hlt hc
      exact lt_of_mul_lt_mul_left this hD'.le
    have hF := monotone_bandWidth hlt.le
    have hF0 := bandWidth_pos (bandDepth x')
    have hs : s ^ 2 ≤ s' ^ 2 := by
      have : bandWidth (bandDepth x') * |s| ≤ bandWidth (bandDepth x') * |s'| := by
        rw [← abs_of_pos hF0, ← abs_mul, ← abs_mul, ← e2, abs_mul, abs_mul, abs_of_pos hF0,
          abs_of_pos (bandWidth_pos _)]
        exact mul_le_mul_of_nonneg_right hF (abs_nonneg _)
      exact sq_le_sq.2 (le_of_mul_le_mul_left this hF0)
    nlinarith [Real.sin_sq_add_cos_sq (bandSpeed b l * y),
      Real.sin_sq_add_cos_sq (bandSpeed b l * y'), pow_lt_pow_left₀ hc' hc.le two_ne_zero]
  have hxx : bandDepth x = bandDepth x' := by
    rcases lt_trichotomy (bandDepth x) (bandDepth x') with hlt | he | hlt
    · exact (key hx hy' hy hre.symm him.symm hlt).elim
    · exact he
    · exact (key hx' hy hy' hre him hlt).elim
  refine ⟨strictAnti_bandDepth.injective hxx, ?_⟩
  rw [hxx] at him
  exact mul_left_cancel₀ hw (injOn_sin ⟨a0.le, a1.le⟩ ⟨c0.le, c1.le⟩
    (mul_left_cancel₀ (bandWidth_pos _).ne' him))

/-- **Half the band is embedded.** -/
theorem injOn_bandPlane {b l : ℝ} (hb : |b| < 1) (hl : l ≠ 0)
    (hω : |bandSpeed b l| * (11 / 5) < π / 2) :
    InjOn (fun q : ℝ × ℝ => bandPlane b l q.1 q.2) {q | q.1 ≤ 13 / 5 ∧ |q.2| ≤ 11 / 5} := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩ ⟨x', y'⟩ ⟨hx', hy'⟩ he
  simp only at hx hy hx' hy' he
  have hn := congrArg (‖·‖) he
  rcases le_or_gt x (64 / 25) with h | h <;> rcases le_or_gt x' (64 / 25) with h' | h'
  · simp only [norm_bandPlane_of_le h, norm_bandPlane_of_le h'] at hn
    obtain rfl := strictAnti_bandDepth.injective hn
    rw [bandPlane, bandPlane, if_pos h, if_pos h, polarPart, polarPart] at he
    have hD : (bandDepth x : ℂ) ≠ 0 := by
      exact_mod_cast (bandDepth_pos (show x < 13 / 5 by linarith)).ne'
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ hD he)
    have hn' : polarAngle b l x y = polarAngle b l x y' + n * (2 * π) := by
      simpa using congrArg Complex.im hn
    obtain ⟨a0, a1⟩ := abs_lt.1 (abs_polarAngle_add_lt hb x (abs_bandSpeed_mul_lt hω hy))
    obtain ⟨c0, c1⟩ := abs_lt.1 (abs_polarAngle_add_lt hb x (abs_bandSpeed_mul_lt hω hy'))
    have b1 : (n : ℝ) < 1 := by nlinarith [pi_pos]
    have b2 : (-1 : ℝ) < n := by nlinarith [pi_pos]
    have e1 : n < 1 := by exact_mod_cast b1
    have e2 : -1 < n := by exact_mod_cast b2
    rw [show n = 0 by omega, Int.cast_zero, zero_mul, add_zero] at hn'
    rw [polarAngle_strict hb hl x hn']
  · simp only [norm_bandPlane_of_le h] at hn
    exact absurd (hn ▸ norm_bandPlane_lt_join hb h' hx' y')
      (not_lt.2 (strictAnti_bandDepth.antitone h))
  · simp only [norm_bandPlane_of_le h'] at hn
    exact absurd (hn ▸ norm_bandPlane_lt_join hb h hx y)
      (not_lt.2 (strictAnti_bandDepth.antitone h'))
  · rw [bandPlane_eq_middlePart h, bandPlane_eq_middlePart h'] at he
    obtain ⟨rfl, rfl⟩ := bandCore_injective hb hl hx hx' (abs_bandSpeed_mul_lt hω hy)
      (abs_bandSpeed_mul_lt hω hy') (discTwist_injective hb he)
    rfl

/-! ### The middle -/

/-- Negating the twist and the turned ordinate negates the turn of the band. -/
theorem bandSpeed_neg {b l l' y y' : ℝ} (h : l' * y' = -(l * y)) :
    bandSpeed (-b) l' * y' = -(bandSpeed b l * y) := by
  simp only [bandSpeed, abs_neg]
  linear_combination ((1 + |b|) / (1 - |b|)) * h

/-- The absolute speed of the band depends only on the absolute rate, also after negating the
twist. -/
theorem abs_bandSpeed_congr {b l l' : ℝ} (h : |l'| = |l|) :
    |bandSpeed (-b) l'| = |bandSpeed b l| := by
  simp only [bandSpeed, abs_neg, abs_mul, abs_div, h]

/-- **The two halves fit together at the middle.** -/
theorem bandPlane_middle_match {b l l' x y y' p p' : ℝ} (hx : |x - 13 / 5| ≤ 1 / 100)
    (hy : l' * y' = -(l * y)) (hl : |l'| = |l|)
    (hp : Complex.exp (p' * Complex.I) =
      -(Complex.exp (p * Complex.I) * Complex.exp ((-4 * arctan b : ℝ) * Complex.I))) :
    Complex.exp (p' * Complex.I) * bandPlane (-b) l' (26 / 5 - x) y' =
      Complex.exp (p * Complex.I) * bandPlane b l x y := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  rw [bandPlane_eq_middlePart (by linarith), bandPlane_eq_middlePart (by linarith), middlePart,
    middlePart, twistRadius_congr (abs_bandSpeed_congr hl)]
  have e : bandCore (-b) l' (26 / 5 - x, y') = -bandCore b l (x, y) := by
    simp only [bandCore, bandSpeed_neg hy, bandDepth_of_ge (show 259 / 100 ≤ x by linarith),
      bandDepth_of_ge (show 259 / 100 ≤ 26 / 5 - x by linarith), cos_neg, sin_neg,
      bandWidth_of_le (show 13 / 5 - x ≤ 1 / 100 by linarith),
      bandWidth_of_le (show 13 / 5 - (26 / 5 - x) ≤ 1 / 100 by linarith)]
    push_cast
    ring
  simp only [discTwist, e, radialTwist_neg, arctan_neg, hp]
  rw [show ∀ a c d T : ℂ, -(a * c) * (d * -T) = a * ((c * d) * T) from fun a c d T => by ring,
    ← Complex.exp_add]
  congr 3
  push_cast
  ring

/-- Turned back by the twist, half the band is on one side of the middle segment. -/
theorem re_turned_bandPlane {b l : ℝ} (hb : |b| < 1) {x y : ℝ} (hx : x ≤ 13 / 5)
    (hy : |bandSpeed b l * y| < π / 2) :
    0 ≤ (Complex.exp ((2 * arctan b : ℝ) * Complex.I) * bandPlane b l x y).re ∧
      ((Complex.exp ((2 * arctan b : ℝ) * Complex.I) * bandPlane b l x y).re = 0 →
        x = 13 / 5) := by
  rcases le_or_gt x (64 / 25) with h | h
  · have hpos : 0 < (Complex.exp ((2 * arctan b : ℝ) * Complex.I) * bandPlane b l x y).re := by
      rw [bandPlane, if_pos h, polarPart, mul_left_comm, ← Complex.exp_add, ← add_mul,
        ← Complex.ofReal_add, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, add_comm]
      exact mul_pos (bandDepth_pos (by linarith))
        (cos_pos_of_mem_Ioo (abs_lt.1 (abs_polarAngle_add_lt hb x hy)))
    exact ⟨hpos.le, fun e => absurd e hpos.ne'⟩
  · have e : Complex.exp ((2 * arctan b : ℝ) * Complex.I) * bandPlane b l x y =
        radialTwist (twistRadius (bandSpeed b l)) b (bandCore b l (x, y)) := by
      rw [bandPlane_eq_middlePart h, middlePart, discTwist, ← mul_assoc, ← Complex.exp_add]
      simp
    obtain ⟨k, hk, hre⟩ :=
      re_radialTwist (r := twistRadius (bandSpeed b l)) hb (bandCore b l (x, y))
    have hc : (bandCore b l (x, y)).re = bandDepth x * cos (bandSpeed b l * y) := by
      simp only [bandCore]
      generalize cos (bandSpeed b l * y) = c
      generalize sin (bandSpeed b l * y) = s
      simp
    have hcos : 0 < cos (bandSpeed b l * y) := cos_pos_of_mem_Ioo (abs_lt.1 hy)
    rw [e, hre, hc]
    refine ⟨mul_nonneg hk.le (mul_nonneg (bandDepth_nonneg hx) hcos.le), fun h0 => ?_⟩
    simp only [mul_eq_zero, hk.ne', hcos.ne', false_or, or_false] at h0
    exact strictAnti_bandDepth.injective (h0.trans bandDepth_middle.symm)

/-- **The two halves meet in the middle segment only.** -/
theorem eq_middle_of_bandPlane_eq {b l l' x y x' y' p p' : ℝ} (hb : |b| < 1)
    (hω : |bandSpeed b l| * (11 / 5) < π / 2) (hl : |l'| = |l|) (hx : x ≤ 13 / 5)
    (hx' : x' ≤ 13 / 5) (hy : |y| ≤ 11 / 5) (hy' : |y'| ≤ 11 / 5)
    (hp : Complex.exp (p' * Complex.I) =
      -(Complex.exp (p * Complex.I) * Complex.exp ((-4 * arctan b : ℝ) * Complex.I)))
    (he : Complex.exp (p * Complex.I) * bandPlane b l x y =
      Complex.exp (p' * Complex.I) * bandPlane (-b) l' x' y') :
    x = 13 / 5 ∧ x' = 13 / 5 ∧ l' * y' = -(l * y) := by
  have hb' : |-b| < 1 := by rwa [abs_neg]
  have hyω := abs_bandSpeed_mul_lt hω hy
  have hyω' := abs_bandSpeed_mul_lt (b := -b) (l := l') (by rwa [abs_bandSpeed_congr hl]) hy'
  rw [hp, neg_mul, mul_assoc, ← mul_neg] at he
  have he' := mul_left_cancel₀ (Complex.exp_ne_zero _) he
  have hrel : Complex.exp ((2 * arctan b : ℝ) * Complex.I) * bandPlane b l x y =
      -(Complex.exp ((2 * arctan (-b) : ℝ) * Complex.I) * bandPlane (-b) l' x' y') := by
    rw [he', mul_neg, ← mul_assoc, ← Complex.exp_add, arctan_neg]
    push_cast
    ring_nf
  obtain ⟨r1, r2⟩ := re_turned_bandPlane hb hx hyω
  obtain ⟨s1, s2⟩ := re_turned_bandPlane hb' hx' hyω'
  have hR := congrArg Complex.re hrel
  rw [Complex.neg_re] at hR
  obtain rfl := r2 (by linarith)
  obtain rfl := s2 (by linarith)
  refine ⟨rfl, rfl, ?_⟩
  rw [bandPlane_eq_middlePart (by norm_num), bandPlane_eq_middlePart (by norm_num), middlePart,
    middlePart, discTwist, discTwist, twistRadius_congr (abs_bandSpeed_congr hl), ← mul_assoc,
    ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add, arctan_neg] at hrel
  simp only [← add_mul, ← Complex.ofReal_add, neg_mul, mul_neg, neg_neg, add_neg_cancel,
    neg_add_cancel, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at hrel
  rw [← radialTwist_neg, neg_neg] at hrel
  have hc := congrArg Complex.im (radialTwist_injective hb hrel)
  simp only [bandCore, bandDepth_middle, Complex.neg_im] at hc
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, mul_one, zero_add, add_zero, ← mul_neg, ← sin_neg] at hc
  have hs := injOn_sin (Ioo_subset_Icc_self (abs_lt.1 hyω))
    (Ioo_subset_Icc_self (abs_lt.1 (by rwa [mul_neg, abs_neg])))
    (mul_left_cancel₀ (bandWidth_pos _).ne' hc)
  simp only [bandSpeed, abs_neg] at hs
  have hne : (1 + |b|) / (1 - |b|) ≠ 0 :=
    (div_pos (by positivity) (by linarith)).ne'
  refine mul_left_cancel₀ hne ?_
  linear_combination hs

end Manifold3.GraphLink
