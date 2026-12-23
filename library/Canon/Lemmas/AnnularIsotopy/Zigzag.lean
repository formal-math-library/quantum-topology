/-
A smooth function on the real line with one maximum and one minimum that is the identity far out.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The height of a string with a zigzag

Along a string with a zigzag the height first grows, then falls and grows again.  Here is such a
height, which far from the zigzag is the parameter of the string.

## Main results

* `ComparisonTheorems.AnnularIsotopy.exists_zigzag`: the height and its critical points.
-/

open Set Filter Topology
open scoped ContDiff

namespace ComparisonTheorems.AnnularIsotopy

/-- A smooth function `ζ` that is the identity off the interval from `-1` to `1` has a maximum at
`-1 / 4` and a minimum at `1 / 4`, both non-degenerate, and no other critical points; it takes the
minimal value once more, at `-1 / 2`. -/
structure IsZigzag (ζ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ ζ
  odd : ∀ t, ζ (-t) = -ζ t
  eq_self : ∀ t, 1 ≤ |t| → ζ t = t
  abs_apply_le : ∀ t, |t| ≤ 1 → |ζ t| ≤ 1
  neg_one_le_deriv : ∀ t, -1 ≤ deriv ζ t
  one_le_deriv : ∀ t, 1 ≤ |t| → 1 ≤ deriv ζ t
  deriv_eq_zero : ∀ t, deriv ζ t = 0 → t = 1 / 4 ∨ t = -(1 / 4)
  deriv_min : deriv ζ (1 / 4) = 0
  deriv_deriv_pos : 0 < deriv (deriv ζ) (1 / 4)
  eq_min_iff : ∀ t, ζ t = -(1 / 6) ↔ t = 1 / 4 ∨ t = -(1 / 2)

/-- There is a function with one maximum and one minimum that is the identity far out. -/
theorem exists_zigzag : ∃ ζ, IsZigzag ζ := by
  let S : ℝ → ℝ := Real.smoothTransition
  have hS : ContDiff ℝ ∞ S := Real.smoothTransition.contDiff
  have hS0 : ∀ u ≤ 0, S u = 0 := fun u hu => Real.smoothTransition.zero_of_nonpos hu
  have hS1 : ∀ u, 1 ≤ u → S u = 1 := fun u hu => Real.smoothTransition.one_of_one_le hu
  have hSI : ∀ u, 0 ≤ S u ∧ S u ≤ 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  let q : ℝ → ℝ := fun t => t * (2 - 16 / 3 * t ^ 2)
  let ζ : ℝ → ℝ := fun t => t - (1 - S (24 * t ^ 2 - 8)) * q t
  have hζ : ContDiff ℝ ∞ ζ := by
    have h1 : ContDiff ℝ ∞ fun t : ℝ => S (24 * t ^ 2 - 8) := hS.comp (by fun_prop)
    exact contDiff_id.sub ((contDiff_const.sub h1).mul (by fun_prop))
  -- the two parts
  have hin : ∀ t : ℝ, t ^ 2 ≤ 1 / 3 → ζ t = 16 / 3 * t ^ 3 - t := fun t ht => by
    simp only [ζ, q, hS0 (24 * t ^ 2 - 8) (by linarith)]
    ring
  have hout : ∀ t : ℝ, 3 / 8 ≤ t ^ 2 → ζ t = t := fun t ht => by
    simp only [ζ, hS1 (24 * t ^ 2 - 8) (by linarith)]
    ring
  have hd : ∀ t, HasDerivAt ζ (1 + 48 * deriv S (24 * t ^ 2 - 8) * (t * q t) -
      (1 - S (24 * t ^ 2 - 8)) * (2 - 16 * t ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => 24 * t ^ 2 - 8) (48 * t) t :=
      (((hasDerivAt_pow 2 t).const_mul 24).sub_const 8).congr_deriv (by norm_num; ring)
    have h2 : HasDerivAt q (2 - 16 * t ^ 2) t :=
      ((hasDerivAt_id t).mul ((((hasDerivAt_pow 2 t).const_mul (16 / 3)).const_sub 2))).congr_deriv
        (by simp only [id]; norm_num; ring)
    have h3 : HasDerivAt S (deriv S (24 * t ^ 2 - 8)) (24 * t ^ 2 - 8) :=
      (hS.differentiable (by simp) _).hasDerivAt
    have h4 := (hasDerivAt_id t).sub (((h3.comp t h1).const_sub 1).mul h2)
    refine h4.congr_deriv ?_
    simp only [Function.comp_apply]
    ring
  have hdin : ∀ t : ℝ, t ^ 2 < 1 / 3 → deriv ζ t = 16 * t ^ 2 - 1 := fun t ht => by
    have h1 : ζ =ᶠ[𝓝 t] fun t => 16 / 3 * t ^ 3 - t := by
      filter_upwards [(continuous_pow 2).continuousAt.eventually_lt_const ht] with s hs
      exact hin s hs.le
    rw [h1.deriv_eq]
    exact ((((hasDerivAt_pow 3 t).const_mul (16 / 3)).sub (hasDerivAt_id t)).congr_deriv
      (by norm_num; ring)).deriv
  have hdout : ∀ t : ℝ, 1 / 3 ≤ t ^ 2 → 1 ≤ deriv ζ t := fun t ht => by
    rw [(hd t).deriv]
    have h1 : 0 ≤ deriv S (24 * t ^ 2 - 8) * (t * q t) := by
      rcases le_or_gt (t ^ 2) (3 / 8) with h | h
      · refine mul_nonneg Real.smoothTransition.monotone.deriv_nonneg ?_
        simp only [q]
        nlinarith [sq_nonneg t]
      · have h2 : S =ᶠ[𝓝 (24 * t ^ 2 - 8)] fun _ => 1 := by
          filter_upwards [lt_mem_nhds (show 1 < 24 * t ^ 2 - 8 by linarith)] with u hu
          exact hS1 u hu.le
        rw [h2.deriv_eq, deriv_const, zero_mul]
    nlinarith [hSI (24 * t ^ 2 - 8)]
  -- the value is a fraction of the argument
  have hfrac : ∀ t, ∃ r : ℝ, ζ t = r * t ∧ -1 ≤ r ∧ r ≤ 1 ∧ (1 / 3 ≤ t ^ 2 → 1 / 2 ≤ r) := by
    intro t
    refine ⟨1 - (1 - S (24 * t ^ 2 - 8)) * (2 - 16 / 3 * t ^ 2), by simp only [ζ, q]; ring, ?_⟩
    obtain ⟨h1, h2⟩ := hSI (24 * t ^ 2 - 8)
    rcases le_or_gt (t ^ 2) (3 / 8) with h | h
    · refine ⟨?_, ?_, fun h3 => ?_⟩ <;> nlinarith [sq_nonneg t]
    · rw [hS1 _ (by linarith)]
      norm_num
  have habs : ∀ t : ℝ, |ζ t| ≤ |t| := fun t => by
    obtain ⟨r, hr, h1, h2, -⟩ := hfrac t
    rw [hr, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg t) (abs_le.2 ⟨h1, h2⟩)
  have hsq : ∀ t : ℝ, 1 ≤ |t| → 1 ≤ t ^ 2 := fun t ht => (one_le_sq_iff_one_le_abs t).2 ht
  refine ⟨ζ, hζ, fun t => ?_, fun t ht => hout t (by linarith [hsq t ht]),
    fun t ht => (habs t).trans ht, fun t => ?_, fun t ht => hdout t (by linarith [hsq t ht]),
    fun t ht => ?_, ?_, ?_, fun t => ?_⟩
  · simp only [ζ, q, neg_sq]
    ring
  · rcases lt_or_ge (t ^ 2) (1 / 3) with h | h
    · rw [hdin t h]
      nlinarith [sq_nonneg t]
    · linarith [hdout t h]
  · rcases lt_or_ge (t ^ 2) (1 / 3) with h | h
    · rw [hdin t h] at ht
      have h1 : (t - 1 / 4) * (t + 1 / 4) = 0 := by linarith
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · linarith [hdout t h]
  · rw [hdin _ (by norm_num)]
    norm_num
  · have h1 : deriv ζ =ᶠ[𝓝 (1 / 4)] fun t => 16 * t ^ 2 - 1 := by
      filter_upwards [(continuous_pow 2).continuousAt.eventually_lt_const
        (show (1 / 4 : ℝ) ^ 2 < 1 / 3 by norm_num)] with s hs
      exact hdin s hs
    rw [h1.deriv_eq]
    have h2 : HasDerivAt (fun t : ℝ => 16 * t ^ 2 - 1) 8 (1 / 4) :=
      (((hasDerivAt_pow 2 (1 / 4 : ℝ)).const_mul 16).sub_const 1).congr_deriv (by norm_num)
    rw [h2.deriv]
    norm_num
  · rcases le_or_gt (t ^ 2) (1 / 3) with h | h
    · have h1 : 16 / 3 * t ^ 3 - t + 1 / 6 = 16 / 3 * ((t - 1 / 4) ^ 2 * (t + 1 / 2)) := by ring
      rw [hin t h]
      constructor
      · intro h2
        have h3 : (t - 1 / 4) ^ 2 * (t + 1 / 2) = 0 := by linarith
        rcases mul_eq_zero.1 h3 with h4 | h4
        · exact Or.inl (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4))
        · exact Or.inr (by linarith)
      · rintro (rfl | rfl) <;> norm_num
    · obtain ⟨r, hr, -, -, h1⟩ := hfrac t
      refine iff_of_false (fun h2 => ?_) ?_
      · rw [hr] at h2
        have h3 : r ^ 2 * t ^ 2 = 1 / 36 := by rw [← mul_pow, h2]; norm_num
        have h4 : 1 / 4 ≤ r ^ 2 := by nlinarith [h1 h.le]
        nlinarith
      · rintro (rfl | rfl) <;> norm_num at h

end ComparisonTheorems.AnnularIsotopy
