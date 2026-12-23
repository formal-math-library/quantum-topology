/-
The plane stadium: a smooth closed band in the plane whose centre line runs along the axis on half
of its period.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The plane stadium

For `0 < δ < 1/2` and `0 < w` the map `Real.stadium δ w : ℝ × ℝ → ℝ × ℝ` is a smooth band of
period `1` around a closed embedded curve of the plane, its centre line `s ↦ stadium δ w (s, 0)`.
On the first half `[0, 1/2]` of the period the centre line runs along the axis, from `(δ/2, 0)` to
`(1 - δ/2, 0)`, and the band is the straight strip `(s, t) ↦ (stadiumLam δ s, w * t / (1 + t ^ 2))`;
on the second half the centre line returns above the axis.  Composing a band over a rectangle
with the stadium gives a closed band inside the rectangle whose centre line follows the centre
line of the rectangle on the first half of the period.

With `u = cos (2 * π * s)`, `v = sin (2 * π * s)` the centre line is the point
`(1/2 - (1 - δ)/2 * u + δ/8 * u * v, w * expNegInvGlue (-v))`, and the band pushes it along its
unit normal by `w * t / (1 + t ^ 2)`.  (The closed curve `Kirby.stadiumX`, `Kirby.stadiumY` of
`Lemmas/Kirby/Stadium.lean` is another curve: it is straight on two quarters of its period and
carries no band.)

## Main results

* `Real.contDiff_stadium`, `Real.stadium_add_one`: the stadium is smooth, of period `1`.
* `Real.stadium_mem`: its values lie in `[δ/4, 1 - δ/4] × [-2w, 2w]` if `w ≤ δ/4`.
* `Real.injective_fderiv_stadium`: it is an immersion along the centre line.
* `Real.exists_int_eq_add_of_stadium_eq`: the centre line is embedded.
* `Real.stadium_of_mem_Icc`: the straight strip on the first half of the period, with
  `Real.deriv_stadiumLam_pos`, `Real.stadiumLam_zero`, `Real.stadiumLam_half`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Real

/-- The first coordinate of the centre line of the stadium. -/
def stadiumLam (δ s : ℝ) : ℝ :=
  1 / 2 - (1 - δ) / 2 * cos (2 * π * s) + δ / 8 * (cos (2 * π * s) * sin (2 * π * s))

/-- The second coordinate of the centre line of the stadium of width `w`. -/
def stadiumHeight (w s : ℝ) : ℝ :=
  w * expNegInvGlue (-sin (2 * π * s))

/-- The stadium: the point of the closed curve `s ↦ (stadiumLam δ s, stadiumHeight w s)` pushed
along the unit normal of the curve by `w * t / (1 + t ^ 2)`. -/
def stadium (δ w : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (stadiumLam δ q.1 - w * q.2 / (1 + q.2 ^ 2) * (deriv (stadiumHeight w) q.1 /
      √(deriv (stadiumLam δ) q.1 ^ 2 + deriv (stadiumHeight w) q.1 ^ 2)),
    stadiumHeight w q.1 + w * q.2 / (1 + q.2 ^ 2) * (deriv (stadiumLam δ) q.1 /
      √(deriv (stadiumLam δ) q.1 ^ 2 + deriv (stadiumHeight w) q.1 ^ 2)))

/-- The first coordinate of the centre line is a smooth function of the parameter. -/
theorem contDiff_stadiumLam (δ : ℝ) : ContDiff ℝ ∞ (stadiumLam δ) := by
  unfold stadiumLam
  fun_prop

/-- The second coordinate of the centre line is a smooth function of the parameter. -/
theorem contDiff_stadiumHeight (w : ℝ) : ContDiff ℝ ∞ (stadiumHeight w) := by
  unfold stadiumHeight
  exact contDiff_const.mul (expNegInvGlue.contDiff.comp (by fun_prop))

/-- The velocity of the first coordinate of the centre line. -/
theorem hasDerivAt_stadiumLam (δ s : ℝ) :
    HasDerivAt (stadiumLam δ) (2 * π * ((1 - δ) / 2 * sin (2 * π * s) +
      δ / 8 * (cos (2 * π * s) ^ 2 - sin (2 * π * s) ^ 2))) s := by
  have h : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * π)
  have hc := h.cos
  have hs := h.sin
  exact (((hasDerivAt_const s (1 / 2 : ℝ)).sub (hc.const_mul ((1 - δ) / 2))).add
    ((hc.mul hs).const_mul (δ / 8))).congr_deriv (by ring)

/-- The velocity of the second coordinate of the centre line. -/
theorem hasDerivAt_stadiumHeight (w s : ℝ) :
    HasDerivAt (stadiumHeight w)
      (-(2 * π * (w * deriv expNegInvGlue (-sin (2 * π * s)) * cos (2 * π * s)))) s := by
  have h : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * π)
  have hs := h.sin.neg
  have hg : HasDerivAt expNegInvGlue (deriv expNegInvGlue (-sin (2 * π * s)))
      (-sin (2 * π * s)) :=
    ((expNegInvGlue.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have := (hg.comp s hs).const_mul w
  exact this.congr_deriv (by ring)

/-- The velocity of the first coordinate of the centre line, as a derivative. -/
theorem deriv_stadiumLam (δ s : ℝ) :
    deriv (stadiumLam δ) s = 2 * π * ((1 - δ) / 2 * sin (2 * π * s) +
      δ / 8 * (cos (2 * π * s) ^ 2 - sin (2 * π * s) ^ 2)) :=
  (hasDerivAt_stadiumLam δ s).deriv

/-- The velocity of the second coordinate of the centre line, as a derivative. -/
theorem deriv_stadiumHeight (w s : ℝ) :
    deriv (stadiumHeight w) s =
      -(2 * π * (w * deriv expNegInvGlue (-sin (2 * π * s)) * cos (2 * π * s))) :=
  (hasDerivAt_stadiumHeight w s).deriv

/-- Where `sin (2 * π * s)` is nonnegative the first coordinate of the centre line moves
forward. -/
theorem deriv_stadiumLam_pos_of_sin_nonneg {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) {s : ℝ}
    (hs : 0 ≤ sin (2 * π * s)) : 0 < deriv (stadiumLam δ) s := by
  rw [deriv_stadiumLam]
  have huv := cos_sq_add_sin_sq (2 * π * s)
  have hv1 : sin (2 * π * s) ≤ 1 := sin_le_one _
  have : 0 < (1 - δ) / 2 * sin (2 * π * s) +
      δ / 8 * (cos (2 * π * s) ^ 2 - sin (2 * π * s) ^ 2) := by
    generalize cos (2 * π * s) = u at *
    generalize sin (2 * π * s) = v at *
    have hu : u ^ 2 = 1 - v ^ 2 := by linarith
    rw [hu]
    nlinarith [mul_nonneg hs (sub_nonneg.2 hv1), mul_nonneg hδ.le (sub_nonneg.2 hv1),
      mul_nonneg hδ.le hs]
  positivity

/-- Where `sin (2 * π * s)` is nonnegative the centre line of the stadium is on the axis. -/
theorem stadiumHeight_of_sin_nonneg (w : ℝ) {s : ℝ} (hs : 0 ≤ sin (2 * π * s)) :
    stadiumHeight w s = 0 := by
  rw [stadiumHeight, expNegInvGlue.zero_of_nonpos (neg_nonpos.2 hs), mul_zero]

/-- Where `sin (2 * π * s)` is nonnegative the centre line of the stadium is tangent to the
axis. -/
theorem deriv_stadiumHeight_of_sin_nonneg (w : ℝ) {s : ℝ} (hs : 0 ≤ sin (2 * π * s)) :
    deriv (stadiumHeight w) s = 0 := by
  have h0 : deriv expNegInvGlue (-sin (2 * π * s)) = 0 := by
    apply IsLocalMin.deriv_eq_zero
    filter_upwards with y
    rw [expNegInvGlue.zero_of_nonpos (neg_nonpos.2 hs)]
    exact expNegInvGlue.nonneg y
  rw [deriv_stadiumHeight, h0]
  ring

/-- The centre line of the stadium has nonzero velocity. -/
theorem stadium_speed_pos {δ w : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hw : 0 < w) (s : ℝ) :
    0 < deriv (stadiumLam δ) s ^ 2 + deriv (stadiumHeight w) s ^ 2 := by
  rcases le_or_gt 0 (sin (2 * π * s)) with hs | hs
  · have := deriv_stadiumLam_pos_of_sin_nonneg hδ hδ' hs
    positivity
  · have hg : 0 < deriv expNegInvGlue (-sin (2 * π * s)) := by
      rw [(expNegInvGlue_hasDerivAt_of_pos (neg_pos.2 hs)).deriv]
      have := expNegInvGlue.pos_of_pos (neg_pos.2 hs)
      have := neg_pos.2 hs
      positivity
    rcases eq_or_ne (cos (2 * π * s)) 0 with hu | hu
    · have huv := cos_sq_add_sin_sq (2 * π * s)
      have hv : sin (2 * π * s) = -1 := by
        rw [hu] at huv
        have : (sin (2 * π * s) + 1) * (sin (2 * π * s) - 1) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h <;> linarith
      have : deriv (stadiumLam δ) s ≠ 0 := by
        rw [deriv_stadiumLam, hu, hv]
        have : 0 < π := pi_pos
        have : (1 - δ) / 2 * (-1 : ℝ) + δ / 8 * (0 ^ 2 - (-1 : ℝ) ^ 2) < 0 := by linarith
        exact (mul_neg_of_pos_of_neg (by positivity) this).ne
      positivity
    · have : deriv (stadiumHeight w) s ≠ 0 := by
        rw [deriv_stadiumHeight]
        have : 0 < π := pi_pos
        exact neg_ne_zero.2 (by positivity)
      positivity

/-- The centre line of the stadium. -/
theorem stadium_apply_zero (δ w s : ℝ) :
    stadium δ w (s, 0) = (stadiumLam δ s, stadiumHeight w s) := by
  simp [stadium]

/-- The stadium is smooth. -/
theorem contDiff_stadium {δ w : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hw : 0 < w) :
    ContDiff ℝ ∞ (stadium δ w) := by
  have hL : ContDiff ℝ ∞ fun q : ℝ × ℝ => deriv (stadiumLam δ) q.1 :=
    (contDiff_infty_iff_deriv.1 (contDiff_stadiumLam δ)).2.comp contDiff_fst
  have hH : ContDiff ℝ ∞ fun q : ℝ × ℝ => deriv (stadiumHeight w) q.1 :=
    (contDiff_infty_iff_deriv.1 (contDiff_stadiumHeight w)).2.comp contDiff_fst
  have hN : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      √(deriv (stadiumLam δ) q.1 ^ 2 + deriv (stadiumHeight w) q.1 ^ 2) :=
    ((hL.pow 2).add (hH.pow 2)).sqrt fun q => (stadium_speed_pos hδ hδ' hw q.1).ne'
  have hN0 : ∀ q : ℝ × ℝ,
      √(deriv (stadiumLam δ) q.1 ^ 2 + deriv (stadiumHeight w) q.1 ^ 2) ≠ 0 := fun q =>
    (sqrt_pos.2 (stadium_speed_pos hδ hδ' hw q.1)).ne'
  have hτ : ContDiff ℝ ∞ fun q : ℝ × ℝ => w * q.2 / (1 + q.2 ^ 2) :=
    (contDiff_const.mul contDiff_snd).div (contDiff_const.add (contDiff_snd.pow 2)) fun q => by
      positivity
  exact (((contDiff_stadiumLam δ).comp contDiff_fst).sub (hτ.mul (hH.div hN hN0))).prodMk
    (((contDiff_stadiumHeight w).comp contDiff_fst).add (hτ.mul (hL.div hN hN0)))

/-- The stadium has period `1` in the first variable. -/
theorem stadium_add_one (δ w s t : ℝ) : stadium δ w (s + 1, t) = stadium δ w (s, t) := by
  have hc : cos (2 * π * (s + 1)) = cos (2 * π * s) := by rw [mul_add, mul_one, cos_add_two_pi]
  have hs : sin (2 * π * (s + 1)) = sin (2 * π * s) := by rw [mul_add, mul_one, sin_add_two_pi]
  simp only [stadium, deriv_stadiumLam, deriv_stadiumHeight]
  simp only [stadiumLam, stadiumHeight, hc, hs]

/-- On the first half of the period the stadium is a straight strip along the axis. -/
theorem stadium_of_mem_Icc {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (w : ℝ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (1 / 2)) (t : ℝ) :
    stadium δ w (s, t) = (stadiumLam δ s, w * t / (1 + t ^ 2)) := by
  have hsin : 0 ≤ sin (2 * π * s) :=
    sin_nonneg_of_nonneg_of_le_pi (by have := hs.1; positivity) (by nlinarith [pi_pos, hs.2])
  have h1 := deriv_stadiumLam_pos_of_sin_nonneg hδ hδ' hsin
  simp only [stadium, stadiumHeight_of_sin_nonneg w hsin, deriv_stadiumHeight_of_sin_nonneg w hsin]
  rw [zero_div, mul_zero, sub_zero, zero_add, show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero,
    sqrt_sq h1.le, div_self h1.ne', mul_one]

/-- The first coordinate of the centre line moves forward on the first half of the period. -/
theorem deriv_stadiumLam_pos {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (1 / 2)) : 0 < deriv (stadiumLam δ) s :=
  deriv_stadiumLam_pos_of_sin_nonneg hδ hδ' (sin_nonneg_of_nonneg_of_le_pi
    (by have := hs.1; positivity) (by nlinarith [pi_pos, hs.2]))

/-- The centre line starts at the point `(δ/2, 0)`. -/
theorem stadiumLam_zero (δ : ℝ) : stadiumLam δ 0 = δ / 2 := by
  simp only [stadiumLam, mul_zero, cos_zero, sin_zero]
  ring

/-- At half of the period the centre line is at the point `(1 - δ/2, 0)`. -/
theorem stadiumLam_half (δ : ℝ) : stadiumLam δ (1 / 2) = 1 - δ / 2 := by
  have h : 2 * π * (1 / 2) = π := by ring
  simp only [stadiumLam, h, cos_pi, sin_pi]
  ring

/-- The stadium lies in the box `[δ/4, 1 - δ/4] × [-2w, 2w]`. -/
theorem stadium_mem {δ w : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hw : 0 < w) (hw' : w ≤ δ / 4)
    (q : ℝ × ℝ) : stadium δ w q ∈ Icc (δ / 4) (1 - δ / 4) ×ˢ Icc (-(2 * w)) (2 * w) := by
  obtain ⟨s, t⟩ := q
  have hN := sqrt_pos.2 (stadium_speed_pos hδ hδ' hw s)
  have hτ : |w * t / (1 + t ^ 2)| ≤ w / 2 := by
    have ht : (0 : ℝ) < 1 + t ^ 2 := by positivity
    rw [abs_le]
    constructor
    · rw [le_div_iff₀ ht]
      nlinarith [mul_nonneg hw.le (sq_nonneg (1 + t))]
    · rw [div_le_iff₀ ht]
      nlinarith [mul_nonneg hw.le (sq_nonneg (1 - t))]
  have h1 : |w * t / (1 + t ^ 2) * (deriv (stadiumHeight w) s /
      √(deriv (stadiumLam δ) s ^ 2 + deriv (stadiumHeight w) s ^ 2))| ≤ w / 2 := by
    have : |deriv (stadiumHeight w) s /
        √(deriv (stadiumLam δ) s ^ 2 + deriv (stadiumHeight w) s ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos hN]
      exact (div_le_one hN).2 (abs_le_sqrt (by nlinarith [sq_nonneg (deriv (stadiumLam δ) s)]))
    rw [abs_mul]
    calc _ ≤ w / 2 * 1 := mul_le_mul hτ this (abs_nonneg _) (by positivity)
      _ = w / 2 := mul_one _
  have h2 : |w * t / (1 + t ^ 2) * (deriv (stadiumLam δ) s /
      √(deriv (stadiumLam δ) s ^ 2 + deriv (stadiumHeight w) s ^ 2))| ≤ w / 2 := by
    have : |deriv (stadiumLam δ) s /
        √(deriv (stadiumLam δ) s ^ 2 + deriv (stadiumHeight w) s ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos hN]
      exact (div_le_one hN).2 (abs_le_sqrt (by nlinarith [sq_nonneg (deriv (stadiumHeight w) s)]))
    rw [abs_mul]
    calc _ ≤ w / 2 * 1 := mul_le_mul hτ this (abs_nonneg _) (by positivity)
      _ = w / 2 := mul_one _
  have h3 : |stadiumLam δ s - 1 / 2| ≤ 1 / 2 - 3 * δ / 8 := by
    have e : stadiumLam δ s - 1 / 2 =
        cos (2 * π * s) * (δ / 8 * sin (2 * π * s) - (1 - δ) / 2) := by
      rw [stadiumLam]
      ring
    have hv : |δ / 8 * sin (2 * π * s) - (1 - δ) / 2| ≤ 1 / 2 - 3 * δ / 8 := by
      rw [abs_le]
      constructor <;> nlinarith [sin_le_one (2 * π * s), neg_one_le_sin (2 * π * s)]
    rw [e, abs_mul]
    calc _ ≤ 1 * (1 / 2 - 3 * δ / 8) :=
          mul_le_mul (abs_cos_le_one _) hv (abs_nonneg _) zero_le_one
      _ = 1 / 2 - 3 * δ / 8 := one_mul _
  have h4 : 0 ≤ stadiumHeight w s ∧ stadiumHeight w s ≤ w := by
    have h0 := expNegInvGlue.nonneg (-sin (2 * π * s))
    have h1 : expNegInvGlue (-sin (2 * π * s)) ≤ 1 := by
      rw [expNegInvGlue]
      split_ifs with h
      · exact zero_le_one
      · exact exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (not_le.1 h).le))
    exact ⟨mul_nonneg hw.le h0, by rw [stadiumHeight]; nlinarith⟩
  rw [abs_le] at h1 h2 h3
  simp only [stadium, mem_prod, mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- The stadium is an immersion at the points of its centre line. -/
theorem injective_fderiv_stadium {δ w : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hw : 0 < w) (s : ℝ) :
    Function.Injective (fderiv ℝ (stadium δ w) (s, 0)) := by
  have hd : HasFDerivAt (stadium δ w) (fderiv ℝ (stadium δ w) (s, 0)) (s, 0) :=
    ((contDiff_stadium hδ hδ' hw).differentiable (by simp) _).hasFDerivAt
  have hp := stadium_speed_pos hδ hδ' hw s
  obtain ⟨N, hN⟩ : ∃ N, N = √(deriv (stadiumLam δ) s ^ 2 + deriv (stadiumHeight w) s ^ 2) :=
    ⟨_, rfl⟩
  have hNpos : 0 < N := hN ▸ sqrt_pos.2 hp
  have hN2 : N ^ 2 = deriv (stadiumLam δ) s ^ 2 + deriv (stadiumHeight w) s ^ 2 := by
    rw [hN, sq_sqrt hp.le]
  generalize fderiv ℝ (stadium δ w) (s, 0) = L at hd ⊢
  have h1 : L (1, 0) = (deriv (stadiumLam δ) s, deriv (stadiumHeight w) s) := by
    have hγ : HasDerivAt (fun r : ℝ => (r, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s 0)
    have h := hd.comp_hasDerivAt s hγ
    have h' : HasDerivAt (stadium δ w ∘ fun r : ℝ => (r, (0 : ℝ)))
        (deriv (stadiumLam δ) s, deriv (stadiumHeight w) s) s := by
      have e : (stadium δ w ∘ fun r : ℝ => (r, (0 : ℝ))) =
          fun r => (stadiumLam δ r, stadiumHeight w r) := by
        funext r
        exact stadium_apply_zero δ w r
      rw [e]
      exact ((contDiff_stadiumLam δ).differentiable (by simp) s).hasDerivAt.prodMk
        ((contDiff_stadiumHeight w).differentiable (by simp) s).hasDerivAt
    exact h.unique h'
  have h2 : L (0, 1) =
      (-(w * (deriv (stadiumHeight w) s / N)), w * (deriv (stadiumLam δ) s / N)) := by
    have hγ : HasDerivAt (fun r : ℝ => (s, r)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id (0 : ℝ))
    have h := hd.comp_hasDerivAt 0 hγ
    have hτ : HasDerivAt (fun r : ℝ => w * r / (1 + r ^ 2)) w 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul w).div
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).pow 2)) (by norm_num)
      exact this.congr_deriv (by simp)
    have h' : HasDerivAt (stadium δ w ∘ fun r : ℝ => (s, r))
        (-(w * (deriv (stadiumHeight w) s / N)), w * (deriv (stadiumLam δ) s / N)) 0 := by
      have e : (stadium δ w ∘ fun r : ℝ => (s, r)) = fun r =>
          (stadiumLam δ s - w * r / (1 + r ^ 2) * (deriv (stadiumHeight w) s / N),
            stadiumHeight w s + w * r / (1 + r ^ 2) * (deriv (stadiumLam δ) s / N)) := by
        funext r
        simp only [Function.comp_apply, stadium, hN]
      rw [e]
      exact (HasDerivAt.prodMk ((hasDerivAt_const (0 : ℝ) (stadiumLam δ s)).sub
        (hτ.mul_const (deriv (stadiumHeight w) s / N)))
          ((hasDerivAt_const (0 : ℝ) (stadiumHeight w s)).add
            (hτ.mul_const (deriv (stadiumLam δ) s / N)))).congr_deriv (by simp)
    exact h.unique h'
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, y⟩ hxy
  have hlin : L (x, y) = x • L (1, 0) + y • L (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  rw [hlin, h1, h2] at hxy
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk_eq_zero] at hxy
  obtain ⟨e1, e2⟩ := hxy
  have hx : x = 0 := by
    have : x * (deriv (stadiumLam δ) s ^ 2 + deriv (stadiumHeight w) s ^ 2) = 0 := by
      linear_combination deriv (stadiumLam δ) s * e1 + deriv (stadiumHeight w) s * e2
    exact (mul_eq_zero.1 this).resolve_right hp.ne'
  have hy : y = 0 := by
    have : y * (w * (deriv (stadiumLam δ) s ^ 2 + deriv (stadiumHeight w) s ^ 2) / N) = 0 := by
      linear_combination -deriv (stadiumHeight w) s * e1 + deriv (stadiumLam δ) s * e2
    exact (mul_eq_zero.1 this).resolve_right (div_pos (mul_pos hw hp) hNpos).ne'
  exact Prod.mk_eq_zero.2 ⟨hx, hy⟩

/-- The centre line of the stadium is embedded: two of its parameters with the same point differ
by an integer. -/
theorem exists_int_eq_add_of_stadium_eq {δ w : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hw : 0 < w)
    {s s' : ℝ} (h : stadium δ w (s, 0) = stadium δ w (s', 0)) : ∃ k : ℤ, s' = s + k := by
  rw [stadium_apply_zero, stadium_apply_zero, Prod.mk.injEq] at h
  obtain ⟨hx, hy⟩ := h
  have hxy : cos (2 * π * s) = cos (2 * π * s') ∧ sin (2 * π * s) = sin (2 * π * s') := by
    have e : ∀ r : ℝ, stadiumLam δ r =
        1 / 2 - cos (2 * π * r) * ((1 - δ) / 2 - δ / 8 * sin (2 * π * r)) := fun r => by
      rw [stadiumLam]
      ring
    rw [e, e] at hx
    rw [stadiumHeight, stadiumHeight] at hy
    have h1 := cos_sq_add_sin_sq (2 * π * s)
    have h2 := cos_sq_add_sin_sq (2 * π * s')
    have hv1 := sin_le_one (2 * π * s)
    have hv2 := sin_le_one (2 * π * s')
    generalize cos (2 * π * s) = u at *
    generalize sin (2 * π * s) = v at *
    generalize cos (2 * π * s') = u' at *
    generalize sin (2 * π * s') = v' at *
    have hg : expNegInvGlue (-v) = expNegInvGlue (-v') := mul_left_cancel₀ hw.ne' hy
    have hx' : u * ((1 - δ) / 2 - δ / 8 * v) = u' * ((1 - δ) / 2 - δ / 8 * v') := by linarith
    have hc : 0 < (1 - δ) / 2 - δ / 8 * v := by nlinarith
    have hc' : 0 < (1 - δ) / 2 - δ / 8 * v' := by nlinarith
    have hvv : v = v' := by
      rcases le_or_gt 0 v with hv | hv
      · have hv' : 0 ≤ v' := by
          by_contra hneg
          have := expNegInvGlue.pos_of_pos (neg_pos.2 (not_le.1 hneg))
          rw [← hg, expNegInvGlue.zero_of_nonpos (neg_nonpos.2 hv)] at this
          exact lt_irrefl _ this
        have hsq : (u * ((1 - δ) / 2 - δ / 8 * v)) ^ 2 = (u' * ((1 - δ) / 2 - δ / 8 * v')) ^ 2 := by
          rw [hx']
        rcases lt_trichotomy v v' with hlt | heq | hlt
        · exfalso
          have hu : u' ^ 2 < u ^ 2 := by nlinarith
          have hcc : (1 - δ) / 2 - δ / 8 * v' ≤ (1 - δ) / 2 - δ / 8 * v := by nlinarith
          have : (u' * ((1 - δ) / 2 - δ / 8 * v')) ^ 2 < (u * ((1 - δ) / 2 - δ / 8 * v)) ^ 2 := by
            rw [mul_pow, mul_pow]
            calc u' ^ 2 * ((1 - δ) / 2 - δ / 8 * v') ^ 2
                ≤ u' ^ 2 * ((1 - δ) / 2 - δ / 8 * v) ^ 2 :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc'.le hcc 2) (sq_nonneg _)
              _ < u ^ 2 * ((1 - δ) / 2 - δ / 8 * v) ^ 2 :=
                  mul_lt_mul_of_pos_right hu (by positivity)
          exact this.ne' hsq
        · exact heq
        · exfalso
          have hu : u ^ 2 < u' ^ 2 := by nlinarith
          have hcc : (1 - δ) / 2 - δ / 8 * v ≤ (1 - δ) / 2 - δ / 8 * v' := by nlinarith
          have : (u * ((1 - δ) / 2 - δ / 8 * v)) ^ 2 < (u' * ((1 - δ) / 2 - δ / 8 * v')) ^ 2 := by
            rw [mul_pow, mul_pow]
            calc u ^ 2 * ((1 - δ) / 2 - δ / 8 * v) ^ 2
                ≤ u ^ 2 * ((1 - δ) / 2 - δ / 8 * v') ^ 2 :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hcc 2) (sq_nonneg _)
              _ < u' ^ 2 * ((1 - δ) / 2 - δ / 8 * v') ^ 2 :=
                  mul_lt_mul_of_pos_right hu (by positivity)
          exact this.ne hsq
      · have hv' : v' < 0 := by
          by_contra hneg
          have := expNegInvGlue.pos_of_pos (neg_pos.2 hv)
          rw [hg, expNegInvGlue.zero_of_nonpos (neg_nonpos.2 (not_lt.1 hneg))] at this
          exact lt_irrefl _ this
        rcases lt_trichotomy v v' with hlt | heq | hlt
        · exact absurd hg (expNegInvGlue_lt_of_pos_of_lt (neg_pos.2 hv') (neg_lt_neg hlt)).ne'
        · exact heq
        · exact absurd hg (expNegInvGlue_lt_of_pos_of_lt (neg_pos.2 hv) (neg_lt_neg hlt)).ne
    subst hvv
    exact ⟨mul_right_cancel₀ hc.ne' hx', rfl⟩
  obtain ⟨k, hk⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.1 (Angle.cos_sin_inj hxy.1.symm hxy.2.symm)
  refine ⟨k, ?_⟩
  have hπ := pi_pos
  have : 2 * π * (s' - s - k) = 0 := by linarith
  have := (mul_eq_zero.1 this).resolve_left (by positivity)
  linarith

end Real
