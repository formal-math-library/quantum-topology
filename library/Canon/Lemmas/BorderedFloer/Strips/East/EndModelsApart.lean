/-
Two sheets near two merging punctures stay apart.
-/
import Canon.Lemmas.RiemannSurface.SectorPuncture
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-!
# Two sheets near two merging punctures

Over the upper half plane the quotient of the values of two sheets near two points of the axis is
the exponential of `i A + ∑ d j log (z - δ j)` up to a nearly real bounded summand.  If the three
angles that the imaginary part takes on the axis are none of them multiples of `2 π`, and their
signs do not change twice, this is not one when the points and the variable are close to the
origin: where the imaginary part is small, the logarithms push the real part to infinity.

## Main results

* `SectorPuncture.exp_sum_log_ne_one`: the two sheets are apart.
-/

open Complex
open scoped Real

noncomputable section

namespace SectorPuncture

variable {z : ℂ} {s α : ℝ}

/-- A point of the upper half-plane from the logarithm. -/
theorem re_im_of_upperLog (hz : z ≠ 0) :
    z.re = ‖z‖ * Real.cos (upperLog z).im ∧ z.im = ‖z‖ * Real.sin (upperLog z).im := by
  have h := exp_upperLog hz
  have hn : Real.exp (upperLog z).re = ‖z‖ := by
    rw [upperLog_re, Real.exp_log (norm_pos_iff.2 hz)]
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← h, exp_re, hn]
  · conv_lhs => rw [← h, exp_im, hn]

/-- Moving to the right lowers the argument. -/
theorem upperLog_im_add_le (hz : 0 ≤ z.im) (hs : 0 < s) (h0 : z ≠ 0) (h1 : z + s ≠ 0) :
    (upperLog (z + s)).im ≤ (upperLog z).im := by
  obtain ⟨hre, him⟩ := re_im_of_upperLog h0
  obtain ⟨hre', him'⟩ := re_im_of_upperLog h1
  obtain ⟨ha, ha'⟩ := upperLog_im_mem hz
  obtain ⟨hb, hb'⟩ := upperLog_im_mem (z := z + s) (by simpa using hz)
  set a := (upperLog z).im
  set b := (upperLog (z + s)).im
  by_contra! hlt
  have hsin : Real.sin (b - a) ≤ 0 := by
    have h : ‖z‖ * ‖z + s‖ * Real.sin (b - a) = -(s * z.im) := by
      rw [Real.sin_sub]
      have e1 : (z + s).re = z.re + s := by simp
      have e2 : (z + s).im = z.im := by simp
      calc _ = (‖z + s‖ * Real.sin b) * (‖z‖ * Real.cos a) -
            (‖z + s‖ * Real.cos b) * (‖z‖ * Real.sin a) := by ring
        _ = _ := by rw [← hre, ← him, ← hre', ← him', e1, e2]; ring
    by_contra! hpos
    have : 0 < ‖z‖ * ‖z + s‖ * Real.sin (b - a) :=
      mul_pos (mul_pos (norm_pos_iff.2 h0) (norm_pos_iff.2 h1)) hpos
    nlinarith
  rcases (show b - a ≤ π by linarith).lt_or_eq with h | h
  · exact absurd (Real.sin_pos_of_pos_of_lt_pi (by linarith) h) (not_lt.2 hsin)
  · have hza : a = 0 := by linarith
    have hzb : b = π := by linarith
    rw [hza, Real.cos_zero, mul_one] at hre
    rw [hzb, Real.cos_pi] at hre'
    simp only [add_re, ofReal_re] at hre'
    linarith [norm_nonneg z, norm_nonneg (z + (s : ℂ))]

/-- A direction away from the positive axis is not much closer to a positive number than to the
origin. -/
theorem sin_mul_norm_le_sub (hs : 0 ≤ s) (hα : 0 ≤ α) (hα' : α ≤ π / 2) (hz : z ≠ 0)
    (hz' : 0 ≤ z.im) (ha : α ≤ (upperLog z).im) : Real.sin α * ‖z‖ ≤ ‖z - s‖ := by
  obtain ⟨hre, him⟩ := re_im_of_upperLog hz
  set a := (upperLog z).im
  have ha' : a ≤ π := (upperLog_im_mem hz').2
  rcases le_total a (π / 2) with h | h
  · calc Real.sin α * ‖z‖ ≤ Real.sin a * ‖z‖ := mul_le_mul_of_nonneg_right
          (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h ha) (norm_nonneg _)
      _ = z.im := by rw [him, mul_comm]
      _ ≤ ‖z - s‖ := by simpa using Complex.im_le_norm (z - s)
  · have hre0 : z.re ≤ 0 := hre ▸ mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _)
      (Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith [Real.pi_pos]))
    calc Real.sin α * ‖z‖ ≤ ‖z‖ := mul_le_of_le_one_left (norm_nonneg _) (Real.sin_le_one _)
      _ ≤ ‖z - s‖ := by
        rw [Complex.norm_def, Complex.norm_def]
        refine Real.sqrt_le_sqrt ?_
        simp only [normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
        nlinarith

/-- A direction away from the negative axis is not much closer to a negative number than to the
origin. -/
theorem sin_mul_norm_le_add (hs : 0 ≤ s) (hα : 0 ≤ α) (hα' : α ≤ π / 2) (hz : z ≠ 0)
    (hz' : 0 ≤ z.im) (ha : (upperLog z).im ≤ π - α) : Real.sin α * ‖z‖ ≤ ‖z + s‖ := by
  obtain ⟨hre, him⟩ := re_im_of_upperLog hz
  set a := (upperLog z).im
  have ha' : 0 ≤ a := (upperLog_im_mem hz').1
  rcases le_total a (π / 2) with h | h
  · have hre0 : 0 ≤ z.re := hre ▸ mul_nonneg (norm_nonneg _)
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h⟩)
    calc Real.sin α * ‖z‖ ≤ ‖z‖ := mul_le_of_le_one_left (norm_nonneg _) (Real.sin_le_one _)
      _ ≤ ‖z + s‖ := by
        rw [Complex.norm_def, Complex.norm_def]
        refine Real.sqrt_le_sqrt ?_
        simp only [normSq_apply, add_re, add_im, ofReal_re, ofReal_im, add_zero]
        nlinarith
  · calc Real.sin α * ‖z‖ ≤ Real.sin a * ‖z‖ := mul_le_mul_of_nonneg_right
          (by rw [← Real.sin_pi_sub a]
              exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith)
                (by linarith)) (norm_nonneg _)
      _ = z.im := by rw [him, mul_comm]
      _ ≤ ‖z + s‖ := by simpa using Complex.im_le_norm (z + s)

/-- Where the imaginary part is small the real part is large, for a positive top angle. -/
private theorem exists_le_re (A : ℝ) (d : Fin 2 → ℝ) {m : ℝ} (hm : 0 < m) (hA : m ≤ A)
    (hmid : m ≤ |A + π * d 1|) (hbot : m ≤ |A + π * (d 0 + d 1)|)
    (hcross : A + π * d 1 < 0 → A + π * (d 0 + d 1) < 0) :
    ∃ μ > (0 : ℝ), ∃ C : ℝ, ∀ (z : ℂ) (s ε : ℝ), 0 < s → 0 ≤ z.im → ε < 1 → ‖z‖ ≤ ε →
      ‖z + s‖ ≤ ε → (d 1 ≠ 0 → z ≠ 0) → (d 0 ≠ 0 → z + s ≠ 0) →
      |A + d 0 * (upperLog (z + s)).im + d 1 * (upperLog z).im| < m / 3 →
        μ * -Real.log ε - C ≤ d 0 * Real.log ‖z + s‖ + d 1 * Real.log ‖z‖ := by
  have hπ := Real.pi_pos
  have hlog : ∀ {w : ℂ} {ε : ℝ}, w ≠ 0 → ‖w‖ ≤ ε → Real.log ‖w‖ ≤ Real.log ε := fun hw h =>
    Real.log_le_log (norm_pos_iff.2 hw) h
  rcases lt_or_ge (A + π * d 1) 0 with hM | hM
  · -- the sign changes between the levels
    have hB := hcross hM
    rw [abs_of_neg hM] at hmid
    rw [abs_of_neg hB] at hbot
    have h1 : d 1 < 0 := by nlinarith
    have hD : d 0 + d 1 < 0 := by nlinarith
    rcases le_or_gt (d 0) 0 with h0 | h0
    · refine ⟨-d 1, neg_pos.2 h1, 0, fun z s ε hs hz hε h h' hz0 hzs him => ?_⟩
      have h2 : 0 ≤ d 0 * Real.log ‖z + s‖ := mul_nonneg_of_nonpos_of_nonpos h0
        (Real.log_nonpos (norm_nonneg _) (h'.trans hε.le))
      nlinarith [hlog (hz0 h1.ne) h]
    refine ⟨-(d 0 + d 1), neg_pos.2 hD, d 0 * -Real.log (Real.sin (min (π / 2) (m / (-3 * (d 0 + d
        1))))),
      fun z s ε hs hz hε h h' hz0 hzs him => ?_⟩
    set α := min (π / 2) (m / (-3 * (d 0 + d 1)))
    have hα : 0 < α := lt_min (by linarith) (div_pos hm (by linarith))
    have hα' : α * (-3 * (d 0 + d 1)) ≤ m :=
      (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
    have hz0' := hz0 h1.ne
    have hzs' := hzs h0.ne'
    have hle := upperLog_im_add_le hz hs hz0' hzs'
    have ha : (upperLog z).im ≤ π - α := by
      by_contra! hlt
      have := (abs_lt.1 him).1
      nlinarith [mul_le_mul_of_nonneg_left hle h0.le]
    have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα
      ((min_le_left _ _).trans_lt (by linarith))
    have hn := Real.log_le_log (mul_pos hsin (norm_pos_iff.2 hz0'))
      (sin_mul_norm_le_add hs.le hα.le (min_le_left _ _) hz0' hz ha)
    rw [Real.log_mul hsin.ne' (norm_ne_zero_iff.2 hz0')] at hn
    nlinarith [hlog hz0' h]
  · -- the sign changes below the levels, or nowhere
    rw [abs_of_nonneg hM] at hmid
    rcases lt_or_ge (A + π * (d 0 + d 1)) 0 with hB | hB
    swap
    · refine ⟨1, one_pos, 0, fun z s ε hs hz hε h h' hz0 hzs him => absurd him (not_lt.2 ?_)⟩
      rw [abs_of_nonneg hB] at hbot
      have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ π → m ≤ A + d 0 * a + d 1 * b := fun a b ha hab hb
          => by
        have : π * (A + d 0 * a + d 1 * b) = (π - b) * A + (b - a) * (A + π * d 1) +
            a * (A + π * (d 0 + d 1)) := by ring
        nlinarith
      have hmem := upperLog_im_mem (z := z + s) (by simpa using hz)
      have hmem' := upperLog_im_mem hz
      refine le_trans ?_ (le_abs_self _)
      by_cases hd : d 1 = 0
      · have := key _ _ hmem.1 hmem.2 le_rfl
        rw [hd] at this ⊢
        linarith
      by_cases hd' : d 0 = 0
      · have := key 0 _ le_rfl hmem'.1 hmem'.2
        rw [hd'] at this ⊢
        linarith
      linarith [key _ _ hmem.1 (upperLog_im_add_le hz hs (hz0 hd) (hzs hd')) hmem'.2]
    rw [abs_of_neg hB] at hbot
    have h0 : d 0 < 0 := by nlinarith
    have hD : d 0 + d 1 < 0 := by nlinarith
    rcases le_or_gt (d 1) 0 with h1 | h1
    · refine ⟨-d 0, neg_pos.2 h0, 0, fun z s ε hs hz hε h h' hz0 hzs him => ?_⟩
      have h2 : 0 ≤ d 1 * Real.log ‖z‖ := mul_nonneg_of_nonpos_of_nonpos h1
        (Real.log_nonpos (norm_nonneg _) (h.trans hε.le))
      nlinarith [hlog (hzs h0.ne) h']
    refine ⟨-(d 0 + d 1), neg_pos.2 hD, d 1 * -Real.log (Real.sin (min (π / 2) (m / (-3 * d 0)))),
      fun z s ε hs hz hε h h' hz0 hzs him => ?_⟩
    set α := min (π / 2) (m / (-3 * d 0))
    have hα : 0 < α := lt_min (by linarith) (div_pos hm (by linarith))
    have hα' : α * (-3 * d 0) ≤ m := (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
    have hz0' := hz0 h1.ne'
    have hzs' := hzs h0.ne
    have ha : α ≤ (upperLog (z + s)).im := by
      by_contra! hlt
      have := (abs_lt.1 him).2
      nlinarith [(upperLog_im_mem hz).1]
    have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα
      ((min_le_left _ _).trans_lt (by linarith))
    have hn := Real.log_le_log (mul_pos hsin (norm_pos_iff.2 hzs'))
      (sin_mul_norm_le_sub hs.le hα.le (min_le_left _ _) hzs' (by simpa using hz) ha)
    rw [Real.log_mul hsin.ne' (norm_ne_zero_iff.2 hzs'), add_sub_cancel_right] at hn
    nlinarith [hlog hzs' h']

/-- **Two sheets near two merging points are apart.**  `A`, `A + π d 1` and `A + π (d 0 + d 1)` are
the differences of the angles above, between and below the points. -/
theorem exp_sum_log_ne_one {A : ℝ} {d : Fin 2 → ℝ}
    (hA : A ≠ 0 ∧ |A| < 2 * π) (hM : A + π * d 1 ≠ 0 ∧ |A + π * d 1| < 2 * π)
    (hB : A + π * (d 0 + d 1) ≠ 0 ∧ |A + π * (d 0 + d 1)| < 2 * π)
    (hpos : ¬ (0 < A ∧ A + π * d 1 < 0 ∧ 0 < A + π * (d 0 + d 1)))
    (hneg : ¬ (A < 0 ∧ 0 < A + π * d 1 ∧ A + π * (d 0 + d 1) < 0)) (K : ℝ) :
    ∃ c > (0 : ℝ), ∃ R > (0 : ℝ), ∀ (δ : Fin 2 → ℝ) (z G : ℂ), δ 0 < δ 1 → (∀ j, |δ j| < R) →
      0 ≤ z.im → ‖z‖ < R → (∀ j, d j ≠ 0 → z ≠ δ j) → ‖G‖ ≤ K → |G.im| < c →
      exp (A * I + ∑ j, (d j : ℂ) * upperLog (z - δ j) + G) ≠ 1 := by
  have hπ := Real.pi_pos
  -- the margin
  obtain ⟨m, hm, hAm, hMm, hBm⟩ : ∃ m > (0 : ℝ), (m ≤ |A| ∧ |A| ≤ 2 * π - m) ∧
      (m ≤ |A + π * d 1| ∧ |A + π * d 1| ≤ 2 * π - m) ∧
      (m ≤ |A + π * (d 0 + d 1)| ∧ |A + π * (d 0 + d 1)| ≤ 2 * π - m) := by
    refine ⟨min (min (min |A| (2 * π - |A|)) (min |A + π * d 1| (2 * π - |A + π * d 1|)))
      (min |A + π * (d 0 + d 1)| (2 * π - |A + π * (d 0 + d 1)|)), ?_, ?_, ?_, ?_⟩
    · simp only [gt_iff_lt, lt_min_iff, abs_pos, sub_pos]
      exact ⟨⟨hA, hM⟩, hB⟩
    all_goals
      constructor <;>
        linarith [min_le_left (min (min |A| (2 * π - |A|)) (min |A + π * d 1| (2 * π - |A + π * d
          1|)))
            (min |A + π * (d 0 + d 1)| (2 * π - |A + π * (d 0 + d 1)|)),
          min_le_right (min (min |A| (2 * π - |A|)) (min |A + π * d 1| (2 * π - |A + π * d 1|)))
            (min |A + π * (d 0 + d 1)| (2 * π - |A + π * (d 0 + d 1)|)),
          min_le_left (min |A| (2 * π - |A|)) (min |A + π * d 1| (2 * π - |A + π * d 1|)),
          min_le_right (min |A| (2 * π - |A|)) (min |A + π * d 1| (2 * π - |A + π * d 1|)),
          min_le_left |A| (2 * π - |A|), min_le_right |A| (2 * π - |A|),
          min_le_left |A + π * d 1| (2 * π - |A + π * d 1|),
          min_le_right |A + π * d 1| (2 * π - |A + π * d 1|),
          min_le_left |A + π * (d 0 + d 1)| (2 * π - |A + π * (d 0 + d 1)|),
          min_le_right |A + π * (d 0 + d 1)| (2 * π - |A + π * (d 0 + d 1)|)]
  -- the growth of the real part, with the sign that makes the top angle positive
  obtain ⟨σ, hσ, μ, hμ, C, hbig⟩ : ∃ σ : ℝ, |σ| = 1 ∧ ∃ μ > (0 : ℝ), ∃ C : ℝ, ∀ (z : ℂ) (s ε : ℝ),
      0 < s → 0 ≤ z.im → ε < 1 → ‖z‖ ≤ ε → ‖z + s‖ ≤ ε → (d 1 ≠ 0 → z ≠ 0) →
      (d 0 ≠ 0 → z + s ≠ 0) →
      |A + d 0 * (upperLog (z + s)).im + d 1 * (upperLog z).im| < m / 3 →
        μ * -Real.log ε - C ≤ σ * (d 0 * Real.log ‖z + s‖ + d 1 * Real.log ‖z‖) := by
    rcases hA.1.lt_or_gt with h | h
    · obtain ⟨μ, hμ, C, hb⟩ := exists_le_re (-A) (-d) hm (abs_of_neg h ▸ hAm.1)
        (by simpa [← abs_neg (A + π * d 1), add_comm] using hMm.1)
        (by rw [← abs_neg]; refine le_of_le_of_eq hBm.1 (congrArg abs ?_); simp; ring)
        (fun h' => by
          simp only [Pi.neg_apply] at h' ⊢
          by_contra h''
          exact hneg ⟨h, by linarith, lt_of_le_of_ne (by linarith) hB.1⟩)
      refine ⟨-1, by simp, μ, hμ, C, fun z s ε hs hz hε h h' hz0 hzs him => ?_⟩
      have := hb z s ε hs hz hε h h' (by simpa using hz0) (by simpa using hzs) (by
        rw [← abs_neg]; refine lt_of_eq_of_lt (congrArg abs ?_) him; simp; ring)
      simp only [Pi.neg_apply] at this
      linarith
    · obtain ⟨μ, hμ, C, hb⟩ := exists_le_re A d hm (abs_of_pos h ▸ hAm.1) hMm.1 hBm.1 fun h' => by
        by_contra h''
        exact hpos ⟨h, h', lt_of_le_of_ne (not_lt.1 h'') (Ne.symm hB.1)⟩
      exact ⟨1, abs_one, μ, hμ, C, fun z s ε hs hz hε h h' hz0 hzs him => by
        simpa using hb z s ε hs hz hε h h' hz0 hzs him⟩
  set ε := min (1 / 2) (Real.exp (-(|K| + C + 1) / μ))
  have hε0 : 0 < ε := lt_min (by norm_num) (Real.exp_pos _)
  have hlogε : |K| + C < μ * -Real.log ε := by
    have h1 := Real.log_le_log hε0 (min_le_right (1 / 2) (Real.exp (-(|K| + C + 1) / μ)))
    rw [Real.log_exp, le_div_iff₀ hμ] at h1
    linarith
  refine ⟨m / 3, by linarith, ε / 2, half_pos hε0, fun δ z G hδ hδR hz hzR hne hG hGim he => ?_⟩
  obtain ⟨N, hN⟩ := Complex.exp_eq_one_iff.1 he
  set w := z - (δ 1 : ℂ)
  set s := δ 1 - δ 0
  have hw : w + s = z - δ 0 := by simp [w, s]
  have hwim : 0 ≤ w.im := by simpa [w] using hz
  have hn : ∀ j, ‖z - (δ j : ℂ)‖ ≤ ε := fun j =>
    (norm_sub_le _ _).trans (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hδR j])
  have hre := congrArg Complex.re hN
  have him := congrArg Complex.im hN
  simp only [Fin.sum_univ_two, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
    upperLog_re, intCast_re, intCast_im] at hre him
  norm_num at hre him
  set a₀ := (upperLog (z - (δ 0 : ℂ))).im
  set a₁ := (upperLog (z - (δ 1 : ℂ))).im
  have hw0 : d 1 ≠ 0 → w ≠ 0 := fun h e => hne 1 h (sub_eq_zero.1 e)
  have hws : d 0 ≠ 0 → w + s ≠ 0 := fun h e => hne 0 h (sub_eq_zero.1 (hw ▸ e))
  -- the imaginary part is within the three angles
  have hrange : |A + d 0 * a₀ + d 1 * a₁| ≤ 2 * π - m := by
    have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ π → |A + d 0 * a + d 1 * b| ≤ 2 * π - m :=
      fun a b ha hab hb => by
        have : π * (A + d 0 * a + d 1 * b) = (π - b) * A + (b - a) * (A + π * d 1) +
            a * (A + π * (d 0 + d 1)) := by ring
        obtain ⟨p1, p2⟩ := abs_le.1 hAm.2
        obtain ⟨q1, q2⟩ := abs_le.1 hMm.2
        obtain ⟨r1, r2⟩ := abs_le.1 hBm.2
        rw [abs_le]
        constructor <;> nlinarith
    have hmem := upperLog_im_mem (z := z - (δ 0 : ℂ)) (by simpa using hz)
    have hmem' := upperLog_im_mem (z := z - (δ 1 : ℂ)) (by simpa using hz)
    by_cases hd : d 1 = 0
    · simpa [hd] using key a₀ a₀ hmem.1 le_rfl hmem.2
    by_cases hd' : d 0 = 0
    · simpa [hd'] using key 0 a₁ le_rfl hmem'.1 hmem'.2
    refine key a₀ a₁ hmem.1 ?_ hmem'.2
    have := upperLog_im_add_le hwim (sub_pos.2 hδ) (hw0 hd) (hws hd')
    rwa [hw] at this
  obtain ⟨g1, g2⟩ := abs_lt.1 hGim
  obtain ⟨i1, i2⟩ := abs_le.1 hrange
  have hN0 : N = 0 := by
    rcases lt_trichotomy N 0 with h | h | h
    · have : (N : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      nlinarith
    · exact h
    · have : (1 : ℝ) ≤ N := by exact_mod_cast h
      nlinarith
  rw [hN0, Int.cast_zero, zero_mul] at him
  have hlarge := hbig w s ε (sub_pos.2 hδ) hwim
    ((min_le_left _ _).trans_lt (by norm_num)) (hn 1) (hw ▸ hn 0) hw0 hws
    (by rw [hw]; exact abs_lt.2 ⟨by linarith, by linarith⟩)
  rw [hw] at hlarge
  have h1 : |σ * (d 0 * Real.log ‖z - (δ 0 : ℂ)‖ + d 1 * Real.log ‖w‖)| ≤ ‖G‖ := by
    rw [abs_mul, hσ, one_mul]
    refine le_trans ?_ (Complex.abs_re_le_norm G)
    rw [← abs_neg G.re]
    exact le_of_eq (congrArg abs (by simp only [w]; linarith))
  linarith [le_abs_self (σ * (d 0 * Real.log ‖z - (δ 0 : ℂ)‖ + d 1 * Real.log ‖w‖)), le_abs_self K]

end SectorPuncture
