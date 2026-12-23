/-
Changes of parameter and cut-offs for folding a descending diagram.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Functions for folding

* `BranchedCover.exists_foldTime`: a change of parameter of the circle fixing `0` and sending the
  opposite point to a prescribed parameter just before `1`.
* `BranchedCover.exists_periodicPlateau`: a periodic plateau away from the integers.
* `BranchedCover.exists_oddPlateau`: an odd function that is `1` beyond `1`.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace BranchedCover

/-- An increasing change of parameter of the circle which fixes `0` and sends `1 / 2` to
`1 - η`. -/
theorem exists_foldTime {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 2) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ t, 0 < deriv τ t) ∧ (∀ t, τ (t + 1) = τ t + 1) ∧
      τ 0 = 0 ∧ τ (1 / 2) = 1 - η := by
  set α := Real.pi / 4 - Real.pi * η / 2 with hα
  have hα0 : 0 < α := by rw [hα]; nlinarith [Real.pi_pos]
  have hα1 : α < Real.pi / 4 := by rw [hα]; nlinarith [Real.pi_pos]
  set r := -Real.tan α with hr
  have ht0 : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα0 (by linarith [Real.pi_pos])
  have ht1 : Real.tan α < 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) hα1
  have hb : ∀ t, 0 < 1 + r * Real.sin (2 * Real.pi * t) := fun t => by
    rw [hr]
    nlinarith [Real.neg_one_le_sin (2 * Real.pi * t), Real.sin_le_one (2 * Real.pi * t)]
  have hat : Real.arctan r = -α := by
    rw [hr, Real.arctan_neg, Real.arctan_tan (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])]
  refine ⟨fun t => t + (1 / Real.pi) *
      (Real.arctan (r * Real.cos (2 * Real.pi * t) / (1 + r * Real.sin (2 * Real.pi * t))) -
        Real.arctan r), ?_, fun t => ?_, fun t => ?_, ?_, ?_⟩
  · refine contDiff_id.add (contDiff_const.mul (ContDiff.sub (Real.contDiff_arctan.comp ?_)
      contDiff_const))
    exact (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).div
      (contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp
        (contDiff_const.mul contDiff_id)))) fun t => (hb t).ne'
  · have hl : HasDerivAt (fun t => 2 * Real.pi * t) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have hq := (hl.cos.const_mul r).div ((hl.sin.const_mul r).const_add 1) (hb t).ne'
    have hd := (((hq.arctan).sub_const (Real.arctan r)).const_mul (1 / Real.pi)).fun_add
      (hasDerivAt_id t)
    have hd' := hd.congr_of_eventuallyEq (f₁ := fun t => t + (1 / Real.pi) *
      (Real.arctan (r * Real.cos (2 * Real.pi * t) / (1 + r * Real.sin (2 * Real.pi * t))) -
        Real.arctan r)) (Filter.Eventually.of_forall fun s => by simp [add_comm])
    rw [hd'.deriv]
    simp only [Pi.div_apply]
    set c := Real.cos (2 * Real.pi * t) with hc
    set s := Real.sin (2 * Real.pi * t) with hs
    have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have hb' : 0 < 1 + r * s := hb t
    have hden : 0 < (1 + r * s) ^ 2 + (r * c) ^ 2 := by positivity
    have hr2 : r ^ 2 < 1 := by rw [hr]; nlinarith
    have key : (1 / Real.pi) * (1 / (1 + (r * c / (1 + r * s)) ^ 2) *
        ((r * (-s * (2 * Real.pi)) * (1 + r * s) - r * c * (r * (c * (2 * Real.pi)))) /
          (1 + r * s) ^ 2)) + 1 = (1 - r ^ 2) / ((1 + r * s) ^ 2 + (r * c) ^ 2) := by
      field_simp
      linear_combination (-r ^ 2) * hcs
    rw [key]
    exact div_pos (by linarith) hden
  · simp only [mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
    ring
  · simp
  · simp only [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi, Real.sin_pi, mul_zero,
      add_zero, div_one, mul_neg, mul_one, Real.arctan_neg, hat]
    rw [hα]
    field_simp
    ring

/-- A periodic function with values in `[0, 1]` which is `1` between `b` and `1 - b` and vanishes
within `a` of the integers. -/
theorem exists_periodicPlateau {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1 / 2) :
    ∃ B : ℝ → ℝ, ContDiff ℝ ∞ B ∧ Periodic B 1 ∧ (∀ s, B s ∈ Icc (0 : ℝ) 1) ∧
      (∀ s ∈ Icc b (1 - b), B s = 1) ∧ ∀ (s : ℝ) (k : ℤ), |s - k| ≤ a → B s = 0 := by
  have hanti : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 / 2 →
      Real.cos (2 * Real.pi * y) ≤ Real.cos (2 * Real.pi * x) := fun x y hx hxy hy =>
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      (by gcongr)
  have hd : Real.cos (2 * Real.pi * b) < Real.cos (2 * Real.pi * a) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      (by gcongr)
  refine ⟨fun s => Real.smoothTransition ((Real.cos (2 * Real.pi * a) -
      Real.cos (2 * Real.pi * s)) / (Real.cos (2 * Real.pi * a) - Real.cos (2 * Real.pi * b))),
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (Real.contDiff_cos.comp
      (contDiff_const.mul contDiff_id))).div_const _), fun s => ?_,
    fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun s hs => ?_,
    fun s k hk => ?_⟩
  · simp only [mul_add, mul_one, Real.cos_add_two_pi]
  · refine Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 ?_)
    have : Real.cos (2 * Real.pi * s) ≤ Real.cos (2 * Real.pi * b) := by
      rcases le_total s (1 / 2) with h | h
      · exact hanti b s (ha.trans hab.le) hs.1 h
      · rw [show Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * (1 - s)) by
          rw [mul_sub, mul_one, Real.cos_two_pi_sub]]
        exact hanti b (1 - s) (ha.trans hab.le) (by linarith [hs.2]) (by linarith)
    linarith
  · refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by linarith))
    have : Real.cos (2 * Real.pi * a) ≤ Real.cos (2 * Real.pi * s) := by
      have e : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * |s - k|) := by
        have h := Real.cos_abs (2 * Real.pi * (s - k))
        rw [abs_mul, abs_of_pos Real.two_pi_pos] at h
        rw [h, mul_sub, show 2 * Real.pi * (k : ℝ) = k * (2 * Real.pi) by ring,
          Real.cos_sub_int_mul_two_pi]
      rw [e]
      exact hanti |s - (k : ℝ)| a (abs_nonneg _) hk (by linarith)
    linarith

/-- An odd smooth function with nonzero derivative at `0`, in `(0, 1]` on the positive numbers
and equal to `1` beyond `1`. -/
theorem exists_oddPlateau :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ σ, g (-σ) = -g σ) ∧ deriv g 0 ≠ 0 ∧
      (∀ σ, 1 ≤ σ → g σ = 1) ∧ ∀ σ, 0 < σ → g σ ∈ Ioc (0 : ℝ) 1 := by
  let χ : ℝ → ℝ := fun σ => Real.smoothTransition (2 * σ - 1)
  have hχ0 : ∀ σ, σ ≤ 1 / 2 → χ σ = 0 := fun σ h =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hχ1 : ∀ σ, 1 ≤ σ → χ σ = 1 := fun σ h =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hχs : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  refine ⟨fun σ => χ σ - χ (-σ) + σ * (1 - χ σ - χ (-σ)), (hχs.sub (hχs.comp contDiff_neg)).add
    (contDiff_id.mul ((contDiff_const.sub hχs).sub (hχs.comp contDiff_neg))), fun σ => ?_, ?_,
    fun σ hσ => ?_, fun σ hσ => ?_⟩
  · simp only [neg_neg]
    ring
  · have h : (fun σ => χ σ - χ (-σ) + σ * (1 - χ σ - χ (-σ))) =ᶠ[nhds 0] id := by
      filter_upwards [Icc_mem_nhds (show (-(1 / 2) : ℝ) < 0 by norm_num)
        (show (0 : ℝ) < 1 / 2 by norm_num)] with σ hσ
      simp [hχ0 σ hσ.2, hχ0 (-σ) (by linarith [hσ.1])]
    rw [h.deriv_eq]
    simp
  · simp [hχ1 σ hσ, hχ0 (-σ) (by linarith)]
  · simp only [hχ0 (-σ) (by linarith), sub_zero]
    rcases le_total 1 σ with h | h
    · simp [hχ1 σ h]
    · have h0 : 0 ≤ χ σ := Real.smoothTransition.nonneg _
      have h1 : χ σ ≤ 1 := Real.smoothTransition.le_one _
      exact ⟨by nlinarith, by nlinarith⟩

end BranchedCover
