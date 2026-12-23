/-
A function on the line with two wells, quadratic at its critical points and far out.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Two wells on the line

The square of the coordinate is lowered near the origin to a function with the minima `2` and `-2`
and one maximum between them, at the origin.  It is quadratic near these three points and is the
square again far out.

## Main result

* `Checks.MorseDiagrams.exists_wells`: the change of the square.
-/

noncomputable section

open Set Real
open scoped ContDiff Topology

namespace Checks.MorseDiagrams

/-- A quarter of the slope by which the square is lowered. -/
private def pull (z : ℝ) : ℝ :=
  (z + (1 - z) * smoothTransition (2 * z - 1) - (1 + z) * smoothTransition (-2 * z - 1)) *
    (smoothTransition (4 - z) * smoothTransition (4 + z))

private theorem contDiff_pull : ContDiff ℝ ∞ pull := by
  have h : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → ContDiff ℝ ∞ fun z => smoothTransition (g z) := fun hg =>
    smoothTransition.contDiff.comp hg
  unfold pull
  have h1 := h (g := fun z => 2 * z - 1) (by fun_prop)
  have h2 := h (g := fun z => -2 * z - 1) (by fun_prop)
  have h3 := h (g := fun z => 4 - z) (by fun_prop)
  have h4 := h (g := fun z => 4 + z) (by fun_prop)
  fun_prop

private theorem pull_neg (z : ℝ) : pull (-z) = -pull z := by
  simp only [pull, show 2 * -z - 1 = -2 * z - 1 by ring, show -2 * -z - 1 = 2 * z - 1 by ring,
    show 4 - -z = 4 + z by ring, show 4 + -z = 4 - z by ring]
  ring

private theorem pull_of_abs_le {z : ℝ} (hz : |z| ≤ 1 / 2) : pull z = z := by
  obtain ⟨h1, h2⟩ := abs_le.1 hz
  rw [pull, smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.zero_of_nonpos (by linarith), smoothTransition.one_of_one_le (by linarith),
    smoothTransition.one_of_one_le (by linarith)]
  ring

private theorem pull_of_mem {z : ℝ} (h1 : 1 ≤ z) (h2 : z ≤ 3) : pull z = 1 := by
  rw [pull, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.zero_of_nonpos (by linarith), smoothTransition.one_of_one_le (by linarith),
    smoothTransition.one_of_one_le (by linarith)]
  ring

private theorem pull_of_near {z : ℝ} (hz : |z - 2| ≤ 1) : pull z = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hz
  exact pull_of_mem (by linarith) (by linarith)

private theorem pull_of_near' {z : ℝ} (hz : |z + 2| ≤ 1) : pull z = -1 := by
  have h := pull_of_near (z := -z) (by rwa [← abs_neg, neg_sub, sub_neg_eq_add, add_comm])
  rw [pull_neg] at h
  linarith

private theorem pull_of_le {z : ℝ} (hz : 4 ≤ |z|) : pull z = 0 := by
  rcases le_abs'.1 hz with h | h
  · rw [pull, smoothTransition.zero_of_nonpos (x := 4 + z) (by linarith), mul_zero, mul_zero]
  · rw [pull, smoothTransition.zero_of_nonpos (x := 4 - z) (by linarith), zero_mul, mul_zero]

private theorem eq_two_of_pull {z : ℝ} (h0 : 0 < z) (hz : z = 2 * pull z) : z = 2 := by
  rcases le_or_gt z (1 / 2) with h1 | h1
  · rw [pull_of_abs_le (abs_le.2 ⟨by linarith, h1⟩)] at hz
    linarith
  rcases le_or_gt z 1 with h2 | h2
  · have hs := smoothTransition.nonneg (2 * z - 1)
    rw [pull, smoothTransition.zero_of_nonpos (x := -2 * z - 1) (by linarith),
      smoothTransition.one_of_one_le (x := 4 - z) (by linarith),
      smoothTransition.one_of_one_le (x := 4 + z) (by linarith)] at hz
    nlinarith [mul_nonneg (sub_nonneg.2 h2) hs]
  rcases le_or_gt z 3 with h3 | h3
  · rw [pull_of_mem h2.le h3] at hz
    linarith
  · rw [pull, smoothTransition.one_of_one_le (x := 2 * z - 1) (by linarith),
      smoothTransition.zero_of_nonpos (x := -2 * z - 1) (by linarith),
      smoothTransition.one_of_one_le (x := 4 + z) (by linarith)] at hz
    have := smoothTransition.le_one (4 - z)
    linarith

private theorem of_eq_two_mul_pull {z : ℝ} (hz : z = 2 * pull z) : z = 0 ∨ z = 2 ∨ z = -2 := by
  rcases lt_trichotomy z 0 with h | h | h
  · refine .inr (.inr ?_)
    have := eq_two_of_pull (neg_pos.2 h) (by rw [pull_neg]; linarith)
    linarith
  · exact .inl h
  · exact .inr (.inl (eq_two_of_pull h hz))

/-- **Two wells**: with the function `d` the square `z ^ 2 + d z` has the slope `2 * (z - 2 * p z)`
and the critical points `0` and `±2`, near which it is quadratic. -/
theorem exists_wells : ∃ d p : ℝ → ℝ, ContDiff ℝ ∞ d ∧ ContDiff ℝ ∞ p ∧
    (∀ z, HasDerivAt d (-4 * p z) z) ∧ (∀ z, 4 ≤ |z| → d z = 0 ∧ p z = 0) ∧
    (∀ z, z = 2 * p z → z = 0 ∨ z = 2 ∨ z = -2) ∧
    (∀ z, |z| ≤ 1 / 2 → p z = z ∧ d z = d 0 - 2 * z ^ 2) ∧
    (∀ z, |z - 2| ≤ 1 → p z = 1 ∧ d z = d 2 - 4 * (z - 2)) ∧
    ∀ z, |z + 2| ≤ 1 → p z = -1 ∧ d z = d (-2) + 4 * (z + 2) := by
  have hc : Continuous pull := contDiff_pull.continuous
  have hi : ∀ a b, IntervalIntegrable pull MeasureTheory.volume a b := fun a b =>
    hc.intervalIntegrable a b
  set d : ℝ → ℝ := fun z => 4 * ∫ t in z..4, pull t with hd
  have hdd : ∀ z, HasDerivAt d (-4 * pull z) z := fun z => by
    have h := (intervalIntegral.integral_hasDerivAt_left (hi z 4)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_mul 4
    exact h.congr_deriv (by ring)
  have hsub : ∀ a b, d b - d a = -(4 * ∫ t in a..b, pull t) := fun a b => by
    have := intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b 4)
    simp only [hd]
    linarith
  have hder : deriv d = fun z => -4 * pull z := funext fun z => (hdd z).deriv
  refine ⟨d, pull, ?_, contDiff_pull, hdd, fun z hz => ⟨?_, pull_of_le hz⟩,
    fun z => of_eq_two_mul_pull, fun z hz => ⟨pull_of_abs_le hz, ?_⟩, fun z hz => ⟨?_, ?_⟩,
    fun z hz => ⟨?_, ?_⟩⟩
  · refine contDiff_infty_iff_deriv.2 ⟨fun z => (hdd z).differentiableAt, ?_⟩
    rw [hder]
    exact contDiff_const.mul contDiff_pull
  · have h0 : ∀ a b, (∀ t ∈ uIcc a b, 4 ≤ |t|) → ∫ t in a..b, pull t = 0 := fun a b h => by
      rw [intervalIntegral.integral_congr fun t ht => pull_of_le (h t ht)]
      simp
    have h4 : d 4 = 0 := by simp [hd]
    have h4' : d (-4) = 0 := by
      have h := intervalIntegral.integral_comp_neg (a := -4) (b := 4) pull
      simp only [pull_neg, intervalIntegral.integral_neg, neg_neg] at h
      show 4 * ∫ t in (-4)..4, pull t = 0
      linarith
    rcases le_abs'.1 hz with h | h
    · have := hsub z (-4)
      rw [h0 z (-4) fun t ht => ?_, h4'] at this
      · linarith
      · rw [uIcc_of_le h] at ht
        exact le_abs'.2 (.inl ht.2)
    · have := hsub 4 z
      rw [h0 4 z fun t ht => ?_, h4] at this
      · linarith
      · rw [uIcc_of_le h] at ht
        exact le_abs'.2 (.inr ht.1)
  · have h := hsub 0 z
    rw [intervalIntegral.integral_congr fun t ht => pull_of_abs_le ?_, integral_id] at h
    · linarith
    · have := abs_sub_left_of_mem_uIcc ht
      rw [sub_zero, sub_zero] at this
      exact this.trans hz
  · exact pull_of_near hz
  · have h := hsub 2 z
    rw [intervalIntegral.integral_congr fun t ht => pull_of_near
      ((abs_sub_left_of_mem_uIcc ht).trans hz), intervalIntegral.integral_const] at h
    simp only [smul_eq_mul, mul_one] at h
    linarith
  · exact pull_of_near' hz
  · have h := hsub (-2) z
    rw [intervalIntegral.integral_congr fun t ht => pull_of_near' ?_,
      intervalIntegral.integral_const] at h
    · simp only [smul_eq_mul] at h
      linarith
    · have := abs_sub_left_of_mem_uIcc ht
      rw [sub_neg_eq_add, sub_neg_eq_add] at this
      exact this.trans hz

end Checks.MorseDiagrams
