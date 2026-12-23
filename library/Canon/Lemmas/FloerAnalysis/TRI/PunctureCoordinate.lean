/-
The coordinate at a puncture and the turned coordinate of the strip.
-/
import Canon.Lemmas.FloerAnalysis.TR.TranslationAction
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEnds
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSplice

/-!
# Two coordinates at a vertex of the side

At the puncture `c i` the end of the strip is the translate of the end at the puncture `0`.  The
vertex `-1` of the latter is also an end of the strip turned by `-i`; deep in the end the two
coordinates differ by the translation by `log 2 / π` up to an error that tends to zero uniformly.

## Main results

* `FloerAnalysis.diskShift_punctureEnd`: the translation.
* `FloerAnalysis.exists_turnedCoordinate`: the turned coordinate in that of the puncture.
-/

open Complex Set Filter Topology
open HeegaardFloer (stripMap diskTranslationFun)
open scoped Real

noncomputable section

namespace FloerAnalysis

/-- A translation moves the points of one puncture to those of another. -/
theorem diskTranslationFun_puncturePoint (c : ℝ) {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) :
    diskTranslationFun (shiftParam c) (puncturePoint 0 w) = puncturePoint c w := by
  set q : ℂ := cexp (π * I * w) with hq
  set b : ℝ := Real.exp (-(π * c)) with hb
  have hb0 : 0 < b := Real.exp_pos _
  have hk : shiftParam c = (b - 1) / (b + 1) := by
    have he : Real.exp (π * c / 2) * Real.exp (π * c / 2) * b = 1 := by
      rw [hb, ← Real.exp_add, ← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    rw [shiftParam, Real.tanh_eq, Real.exp_neg]
    have hp := Real.exp_pos (π * c / 2)
    generalize Real.exp (π * c / 2) = e at he hp ⊢
    rw [neg_div', div_eq_div_iff (by positivity) (by positivity)]
    field_simp
    linear_combination (-2 : ℝ) * he
  have hd0 := puncturePoint_den_ne_zero 0 hw
  have hdc := puncturePoint_den_ne_zero c hw
  simp only [mul_zero, neg_zero, Real.exp_zero, ofReal_one, one_mul, ← hq] at hd0
  rw [← hq, ← hb] at hdc
  have hb1 : ((b : ℂ) + 1) ≠ 0 := by exact_mod_cast (by linarith : b + 1 ≠ 0)
  rw [diskTranslationFun, puncturePoint, puncturePoint, ← hq, ← hb, hk]
  simp only [mul_zero, neg_zero, Real.exp_zero, ofReal_one, one_mul]
  push_cast
  have hden : (1 : ℂ) + I * (((b : ℂ) - 1) / ((b : ℂ) + 1)) *
      (-I * (q - 1 - I * q) / (q - 1 + I * q)) =
        2 * ((b : ℂ) * (q - 1) + I * q) / (((b : ℂ) + 1) * (q - 1 + I * q)) := by
    field_simp
    linear_combination (-((b : ℂ) - 1) * (q - 1 - I * q)) * I_mul_I
  have hnum : -I * (q - 1 - I * q) / (q - 1 + I * q) - I * (((b : ℂ) - 1) / ((b : ℂ) + 1)) =
      2 * (-I * ((b : ℂ) * (q - 1) - I * q)) / (((b : ℂ) + 1) * (q - 1 + I * q)) := by
    field_simp
    ring
  rw [hden, hnum, div_div_div_cancel_right₀ (mul_ne_zero hb1 hd0),
    mul_div_mul_left _ _ (two_ne_zero' ℂ)]

/-- The end at the puncture `c i` is the translated end at the puncture `0`. -/
theorem diskShift_punctureEnd (c τ : ℝ) (p : Icc (0 : ℝ) 1 × ℝ) :
    diskShift c (punctureEnd 0 τ p) = punctureEnd c τ p :=
  Subtype.ext (diskTranslationFun_puncturePoint c (by simp))

/-- A complex number of the closed strip, read off from its exponential. -/
theorem re_mem_of_im_exp_nonneg {z : ℂ} (h : 0 ≤ (cexp (π * I * z)).im)
    (h0 : -1 < z.re) (h1 : z.re < 2) : z.re ∈ Icc (0 : ℝ) 1 := by
  have hs : 0 ≤ Real.sin (π * z.re) := by
    rw [HeegaardFloer.im_exp_pi_I_mul] at h
    exact nonneg_of_mul_nonneg_right h (Real.exp_pos _)
  refine ⟨not_lt.1 fun hlt => ?_, not_lt.1 fun hlt => ?_⟩
  · exact hs.not_gt (Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos]))
  · have := Real.sin_pos_of_pos_of_lt_pi (x := π * z.re - π) (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
    rw [Real.sin_sub_pi] at this
    linarith

/-- Deep in the end at `-1` the turned coordinate of the strip is that of the puncture `0` moved
by a translation, up to an error tending to zero uniformly. -/
theorem exists_turnedCoordinate (τ : ℝ) :
    ∃ (η : Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ) (c T₀ : ℝ),
      (∀ ε > 0, ∃ T, ∀ s t, T ≤ t → dist (η (s, t)).1 s ≤ ε ∧ |(η (s, t)).2 - (t + c)| ≤ ε) ∧
      ∀ s t, T₀ ≤ t → endPoint circleNegI (-1) (s, t) = punctureEnd 0 τ (η (s, t)) := by
  set k : ℂ := Complex.log (1 / 2) / (π * I) with hk
  have hk' : k = ((Real.log 2 / π : ℝ) : ℂ) * I := by
    rw [hk, show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_log (by norm_num), one_div, Real.log_inv]
    push_cast
    field_simp
    linear_combination (-(Real.log 2 : ℂ)) * I_mul_I
  -- the error as a function of the inverse exponential
  set δ : ℂ → ℂ := fun x => Complex.log ((1 + x) / 2) / (π * I) with hδ
  have hδc : ContinuousAt δ 0 := by
    refine ContinuousAt.div_const (ContinuousAt.clog (by fun_prop) ?_) _
    simp [slitPlane]
  have hδ0 : δ 0 = k := by simp [hδ, hk]
  set Q : Icc (0 : ℝ) 1 × ℝ → ℂ := fun p => cexp (π * I * ((p.1 : ℝ) + (-1 * p.2 : ℝ) * I))
    with hQ
  have hQn : ∀ p, ‖(Q p)⁻¹‖ = Real.exp (-(π * p.2)) := fun p => by
    rw [hQ, ← Complex.exp_neg, norm_exp]
    congr 1
    simp
  -- the coordinate at the puncture
  set w : Icc (0 : ℝ) 1 × ℝ → ℂ := fun p =>
    ((p.1 : ℝ) : ℂ) + (-1 * p.2 : ℝ) * I + δ (Q p)⁻¹ with hw
  refine ⟨fun p => (projIcc 0 1 zero_le_one (w p).re, -(w p).im - τ), -(Real.log 2 / π) - τ, ?_⟩
  have hsmall : ∀ ε > 0, ∃ T, ∀ p : Icc (0 : ℝ) 1 × ℝ, T ≤ p.2 →
      ‖δ (Q p)⁻¹ - k‖ ≤ ε ∧ ‖(Q p)⁻¹‖ < 1 := by
    intro ε hε
    obtain ⟨r, hr, hrε⟩ := Metric.continuousAt_iff.1 hδc ε hε
    obtain ⟨T, hT⟩ := eventually_atTop.1
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop Real.pi_pos)).eventually
          (eventually_lt_nhds (lt_min hr one_pos)))
    refine ⟨T, fun p hp => ?_⟩
    have hlt : ‖(Q p)⁻¹‖ < min r 1 := by
      rw [hQn]
      exact hT p.2 hp
    refine ⟨?_, hlt.trans_le (min_le_right _ _)⟩
    rw [← hδ0, ← dist_eq_norm]
    exact (hrε (by rw [dist_zero_right]; exact hlt.trans_le (min_le_left _ _))).le
  obtain ⟨T₁, hT₁⟩ := hsmall (1 / 2) (by norm_num)
  have hexp : ∀ p : Icc (0 : ℝ) 1 × ℝ, T₁ ≤ p.2 →
      cexp (π * I * w p) = (Q p + 1) / 2 ∧ (w p).re ∈ Icc (0 : ℝ) 1 := fun p hp => by
    obtain ⟨h1, h2⟩ := hT₁ p hp
    have hne : (1 + (Q p)⁻¹) / 2 ≠ 0 := by
      intro h
      have : (Q p)⁻¹ = -1 := by linear_combination 2 * h
      rw [this, norm_neg, norm_one] at h2
      exact lt_irrefl _ h2
    have e : cexp (π * I * w p) = (Q p + 1) / 2 := by
      rw [hw]
      simp only [hδ]
      rw [mul_add, mul_div_cancel₀ _ (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero),
        Complex.exp_add, exp_log hne]
      change Q p * ((1 + (Q p)⁻¹) / 2) = (Q p + 1) / 2
      have hQ0 : Q p ≠ 0 := exp_ne_zero _
      field_simp
    refine ⟨e, re_mem_of_im_exp_nonneg ?_ ?_ ?_⟩
    · rw [e]
      have := im_exp_pi_I_mul_nonneg (w := ((p.1 : ℝ) : ℂ) + (-1 * p.2 : ℝ) * I) (by simp)
      simp only [hQ, add_im, one_im, add_zero, div_ofNat_im]
      exact div_nonneg this zero_le_two
    all_goals
      have hre := (abs_re_le_norm _).trans h1
      rw [sub_re, hk'] at hre
      simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero]
        at hre
      simp only [hw, add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_zero]
      linarith [(abs_le.1 hre).1, (abs_le.1 hre).2, p.1.2.1, p.1.2.2]
  refine ⟨T₁, fun ε hε => ?_, fun s t ht => ?_⟩
  · obtain ⟨T, hT⟩ := hsmall ε hε
    refine ⟨max T T₁, fun s t ht => ?_⟩
    obtain ⟨h1, -⟩ := hT (s, t) ((le_max_left _ _).trans ht)
    obtain ⟨-, hre⟩ := hexp (s, t) ((le_max_right _ _).trans ht)
    dsimp only
    constructor
    · rw [Subtype.dist_eq, projIcc_of_mem zero_le_one hre, Real.dist_eq]
      refine le_trans (le_of_eq ?_) ((abs_re_le_norm _).trans h1)
      rw [hk']
      generalize Real.log 2 / π = r
      simp [hw]
    · refine le_trans (le_of_eq ?_) ((abs_im_le_norm _).trans h1)
      rw [abs_sub_comm, hw, hk']
      simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero,
        add_zero, zero_add, sub_im]
      congr 1
      ring
  · obtain ⟨he, hre⟩ := hexp (s, t) ht
    refine Subtype.ext ?_
    change _ = puncturePoint 0 _
    have hW : (((projIcc 0 1 zero_le_one (w (s, t)).re : Icc (0 : ℝ) 1) : ℝ) : ℂ) -
        ((-(w (s, t)).im - τ + τ : ℝ) : ℂ) * I = w (s, t) := by
      rw [projIcc_of_mem zero_le_one hre]
      apply Complex.ext <;> simp
    rw [hW]
    have hE := HeegaardFloer.exp_pi_I_mul_add_I_ne_zero
      (w := ((s : ℝ) : ℂ) + (-1 * t : ℝ) * I) (by simpa using s.2.1) (by simpa using s.2.2)
    have hd := puncturePoint_den_ne_zero 0 hre
    simp only [mul_zero, neg_zero, Real.exp_zero, ofReal_one, one_mul, he] at hd
    simp only [endPoint, puncturePoint, he, mul_zero, neg_zero, Real.exp_zero, ofReal_one,
      one_mul, circleNegI, stripMap]
    change -I * (-I * (Q (s, t) - I) / (Q (s, t) + I)) = _
    change Q (s, t) + I ≠ 0 at hE
    rw [← mul_div_assoc, div_eq_div_iff hE hd]
    linear_combination (((I * Q (s, t) ^ 2) - (I + I * I) * Q (s, t) - I * I) / 2) * I_mul_I

end FloerAnalysis
