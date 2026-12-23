/-
Periodic functions with two simple zeros in a period.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Two simple zeros in a period

Two closed curves which are graphs over a circle cross exactly twice, transversally, when the
difference of the two functions has two simple zeros in a period.  A multiple of the sine which
is large against a periodic function and its derivative gives such a difference.

## Main results

* `FloerAnalysis.Isotopy.IsTwoCrossing φ a b`: `φ` has period `2π`, is positive between `a` and
  `b`, negative between `b` and `a + 2π`, with simple zeros at `a` and `b`.
* `FloerAnalysis.Isotopy.exists_isTwoCrossing_sin_sub`: `K sin - f` for `f` small against `K`.
-/

namespace FloerAnalysis

namespace Isotopy

open Set Function
open scoped ContDiff Real

/-- The function of period `2π` is positive on `(a, b)`, negative on `(b, a + 2π)` and has simple
zeros at `a` and `b`. -/
structure IsTwoCrossing (φ : ℝ → ℝ) (a b : ℝ) : Prop where
  /-- The function is smooth. -/
  contDiff : ContDiff ℝ ∞ φ
  /-- The function has period `2π`. -/
  periodic : Periodic φ (2 * π)
  /-- The first zero comes before the second one. -/
  lt : a < b
  /-- The second zero lies in the same period. -/
  lt_add : b < a + 2 * π
  /-- The first point is a zero. -/
  eq_zero_left : φ a = 0
  /-- The second point is a zero. -/
  eq_zero_right : φ b = 0
  /-- The first zero is simple. -/
  deriv_left : deriv φ a ≠ 0
  /-- The second zero is simple. -/
  deriv_right : deriv φ b ≠ 0
  /-- The function is positive between the zeros. -/
  pos : ∀ θ ∈ Ioo a b, 0 < φ θ
  /-- The function is negative on the rest of the period. -/
  neg : ∀ θ ∈ Ioo b (a + 2 * π), φ θ < 0

/-- The derivative of a periodic function is periodic. -/
theorem periodic_deriv {f : ℝ → ℝ} {T : ℝ} (hf : Periodic f T) : Periodic (deriv f) T := fun θ => by
  rw [← deriv_comp_add_const f T θ]
  simp only [show (fun x => f (x + T)) = f from funext hf]

/-- A zero of such a function is one of the two points, up to the period. -/
theorem IsTwoCrossing.eq_zero_iff {φ : ℝ → ℝ} {a b : ℝ} (h : IsTwoCrossing φ a b) (θ : ℝ) :
    φ θ = 0 ↔ ∃ n : ℤ, θ = a + n * (2 * π) ∨ θ = b + n * (2 * π) := by
  constructor
  · intro h0
    have hmem := toIcoMod_mem_Ico Real.two_pi_pos a θ
    set s := toIcoMod Real.two_pi_pos a θ
    have hθ : θ = s + (toIcoDiv Real.two_pi_pos a θ) * (2 * π) := by
      rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
    have hs : φ s = 0 := by
      rw [← h0, hθ, h.periodic.int_mul _ s]
    refine ⟨toIcoDiv Real.two_pi_pos a θ, ?_⟩
    rcases eq_or_lt_of_le hmem.1 with hsa | hsa
    · exact Or.inl (hθ.trans (by rw [hsa]))
    rcases lt_trichotomy s b with hsb | hsb | hsb
    · exact absurd hs (h.pos s ⟨hsa, hsb⟩).ne'
    · exact Or.inr (hθ.trans (by rw [hsb]))
    · exact absurd hs (h.neg s ⟨hsb, hmem.2⟩).ne
  · rintro ⟨n, rfl | rfl⟩
    · rw [h.periodic.int_mul n a]; exact h.eq_zero_left
    · rw [h.periodic.int_mul n b]; exact h.eq_zero_right

/-- All zeros of such a function are simple. -/
theorem IsTwoCrossing.deriv_ne_zero {φ : ℝ → ℝ} {a b θ : ℝ} (h : IsTwoCrossing φ a b)
    (hθ : φ θ = 0) : deriv φ θ ≠ 0 := by
  obtain ⟨n, rfl | rfl⟩ := (h.eq_zero_iff θ).1 hθ
  · rw [(periodic_deriv h.periodic).int_mul n a]; exact h.deriv_left
  · rw [(periodic_deriv h.periodic).int_mul n b]; exact h.deriv_right

/-- The negative of such a function is one again, with the zeros exchanged. -/
theorem IsTwoCrossing.neg_fun {φ : ℝ → ℝ} {a b : ℝ} (h : IsTwoCrossing φ a b) :
    IsTwoCrossing (fun θ => -φ θ) b (a + 2 * π) where
  contDiff := h.contDiff.neg
  periodic θ := by simp [h.periodic θ]
  lt := h.lt_add
  lt_add := by linarith [h.lt]
  eq_zero_left := by simp [h.eq_zero_right]
  eq_zero_right := by simp [h.periodic a, h.eq_zero_left]
  deriv_left := by simp [h.deriv_right]
  deriv_right := by
    simp [periodic_deriv h.periodic a, h.deriv_left]
  pos θ hθ := by simpa using h.neg θ hθ
  neg θ hθ := by
    have := h.pos (θ - 2 * π) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    rw [h.periodic.sub_eq θ] at this
    simpa using this

/-- The sine is at least one half on `[π/6, 5π/6]`. -/
theorem half_le_sin {θ : ℝ} (h : θ ∈ Icc (π / 6) (5 * π / 6)) : 1 / 2 ≤ Real.sin θ := by
  rw [← Real.sin_pi_div_six]
  rcases le_total θ (π / 2) with h' | h'
  · exact Real.monotoneOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [h.1, Real.pi_pos], h'⟩ h.1
  · rw [← Real.sin_pi_sub θ]
    exact Real.monotoneOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [h.2, Real.pi_pos], by linarith⟩ (by linarith [h.2])

/-- The cosine is above one half on `[-π/6, π/6]`. -/
theorem half_lt_cos {θ : ℝ} (h : θ ∈ Icc (-(π / 6)) (π / 6)) : 1 / 2 < Real.cos θ := by
  have h1 : Real.cos (π / 6) ≤ Real.cos θ := by
    rw [← Real.cos_abs θ]
    exact Real.antitoneOn_cos ⟨abs_nonneg θ, by linarith [abs_le.2 h, Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (abs_le.2 h)
  rw [Real.cos_pi_div_six] at h1
  have : 1 < Real.sqrt 3 := by
    rw [Real.lt_sqrt zero_le_one]; norm_num
  linarith

/-- A multiple of the sine less a periodic function that is small against it in value and
derivative has two simple zeros in a period. -/
theorem exists_isTwoCrossing_sin_sub {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hper : Periodic f (2 * π)) {K : ℝ} (h0 : ∀ θ, |f θ| < K / 2)
    (h1 : ∀ θ, |deriv f θ| < K / 2) :
    ∃ a b, IsTwoCrossing (fun θ => K * Real.sin θ - f θ) a b := by
  set h : ℝ → ℝ := fun θ => K * Real.sin θ - f θ with hh
  have hK : 0 < K := by linarith [h0 0, abs_nonneg (f 0)]
  have hd : ∀ θ, HasDerivAt h (K * Real.cos θ - deriv f θ) θ := fun θ =>
    ((Real.hasDerivAt_sin θ).const_mul K).sub ((hf.differentiable (by simp)) θ).hasDerivAt
  have hsm : ContDiff ℝ ∞ h := (contDiff_const.mul Real.contDiff_sin).sub hf
  have hcont := hsm.continuous
  have hperh : Periodic h (2 * π) := fun θ => by simp [hh, hper θ]
  have pos_mid : ∀ θ ∈ Icc (π / 6) (5 * π / 6), 0 < h θ := fun θ hθ => by
    have hs := mul_le_mul_of_nonneg_left (half_le_sin hθ) hK.le
    simp only [hh]
    linarith [(abs_lt.1 (h0 θ)).2]
  have neg_mid : ∀ θ ∈ Icc (7 * π / 6) (11 * π / 6), h θ < 0 := fun θ hθ => by
    have := mul_le_mul_of_nonneg_left (half_le_sin (θ := θ - π)
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩) hK.le
    rw [Real.sin_sub_pi] at this
    simp only [hh]
    linarith [(abs_lt.1 (h0 θ)).1]
  have inc : StrictMonoOn h (Icc (-(π / 6)) (π / 6)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn fun θ hθ => ?_
    rw [interior_Icc] at hθ
    rw [(hd θ).deriv]
    linarith [mul_lt_mul_of_pos_left (half_lt_cos (Ioo_subset_Icc_self hθ)) hK,
      (abs_lt.1 (h1 θ)).2]
  have dec : StrictAntiOn h (Icc (5 * π / 6) (7 * π / 6)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn fun θ hθ => ?_
    rw [interior_Icc] at hθ
    rw [(hd θ).deriv]
    have := mul_lt_mul_of_pos_left (half_lt_cos (θ := θ - π)
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩) hK
    rw [Real.cos_sub_pi] at this
    linarith [(abs_lt.1 (h1 θ)).1]
  have hpi := Real.pi_pos
  have e1 : h (-(π / 6)) < 0 := by
    have := neg_mid (11 * π / 6) ⟨by linarith, le_rfl⟩
    rwa [show 11 * π / 6 = -(π / 6) + 2 * π by ring, hperh] at this
  obtain ⟨a, ha, ha0⟩ : ∃ a ∈ Ioo (-(π / 6)) (π / 6), h a = 0 :=
    intermediate_value_Ioo (by linarith) hcont.continuousOn
      ⟨e1, pos_mid _ ⟨le_rfl, by linarith⟩⟩
  obtain ⟨b, hb, hb0⟩ : ∃ b ∈ Ioo (5 * π / 6) (7 * π / 6), h b = 0 :=
    intermediate_value_Ioo' (by linarith) hcont.continuousOn
      ⟨neg_mid _ ⟨le_rfl, by linarith⟩, pos_mid _ ⟨by linarith, le_rfl⟩⟩
  refine ⟨a, b, hsm, hperh, by linarith [ha.2, hb.1], by linarith [ha.1, hb.2], ha0, hb0, ?_, ?_,
    fun θ hθ => ?_, fun θ hθ => ?_⟩
  · rw [(hd a).deriv]
    linarith [mul_lt_mul_of_pos_left (half_lt_cos (Ioo_subset_Icc_self ha)) hK,
      (abs_lt.1 (h1 a)).2]
  · rw [(hd b).deriv]
    have := mul_lt_mul_of_pos_left (half_lt_cos (θ := b - π)
      ⟨by linarith [hb.1], by linarith [hb.2]⟩) hK
    rw [Real.cos_sub_pi] at this
    linarith [(abs_lt.1 (h1 b)).1]
  · rcases le_or_gt θ (π / 6) with h' | h'
    · rw [← ha0]
      exact inc (Ioo_subset_Icc_self ha) ⟨by linarith [ha.1, hθ.1], h'⟩ hθ.1
    rcases le_or_gt θ (5 * π / 6) with h'' | h''
    · exact pos_mid θ ⟨h'.le, h''⟩
    · rw [← hb0]
      exact dec ⟨h''.le, by linarith [hb.2, hθ.2]⟩ (Ioo_subset_Icc_self hb) hθ.2
  · rcases le_or_gt θ (7 * π / 6) with h' | h'
    · rw [← hb0]
      exact dec (Ioo_subset_Icc_self hb) ⟨by linarith [hb.1, hθ.1], h'⟩ hθ.1
    rcases le_or_gt θ (11 * π / 6) with h'' | h''
    · exact neg_mid θ ⟨h'.le, h''⟩
    · rw [← ha0]
      show h θ < h a
      rw [← hperh.sub_eq θ]
      exact inc ⟨by linarith, by linarith [ha.2, hθ.2]⟩ (Ioo_subset_Icc_self ha)
        (by linarith [hθ.2])

end Isotopy

end FloerAnalysis
