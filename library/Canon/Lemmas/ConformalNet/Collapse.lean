/-
Existence of the diffeomorphisms that collapse the gap between two defect points.
-/
import Canon.ConformalNet.Adjunction
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Collapsing diffeomorphisms

A left collapse is the primitive of `1 - c b`, for a bump function `b` inside `(-2/3, 1/3)` of
integral `I` and `c = 2 / (3 I)`.

## Main results

* `ConformalNet.Sector.exists_isLeftCollapse`, `ConformalNet.Sector.exists_isRightCollapse`.
-/

open MeasureTheory intervalIntegral
open scoped ContDiff

noncomputable section

namespace ConformalNet.Sector

/-- A left collapse exists. -/
theorem exists_isLeftCollapse : ∃ Φ, IsLeftCollapse Φ := by
  let b : ContDiffBump (-(1 / 6) : ℝ) := ⟨9 / 20, 49 / 100, by norm_num, by norm_num⟩
  have hc : Continuous fun t => b t := b.continuous
  set I : ℝ := ∫ t in (-(2 / 3) : ℝ)..(1 / 3), b t with hI
  have hII : (9 / 10 : ℝ) ≤ I := by
    have h := intervalIntegral.integral_mono_interval (μ := volume)
      (a := (-(37 / 60) : ℝ)) (b := (17 / 60 : ℝ)) (c := (-(2 / 3) : ℝ)) (d := (1 / 3 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (Filter.Eventually.of_forall fun t => b.nonneg) (hc.intervalIntegrable _ _)
    have hone : ∫ t in (-(37 / 60) : ℝ)..(17 / 60), b t = 9 / 10 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun t ht => ?_]
      · norm_num
      · rw [Set.uIcc_of_le (by norm_num)] at ht
        refine b.one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        constructor <;> linarith [ht.1, ht.2]
    rw [hone] at h
    exact h
  set c : ℝ := 2 / (3 * I) with hcdef
  have hzero : ∀ t : ℝ, t ≤ -(197 / 300) ∨ 97 / 300 ≤ t → b t = 0 := fun t ht => by
    refine b.zero_of_le_dist ?_
    rw [Real.dist_eq]
    rcases ht with h | h
    · exact le_trans (by show (49 / 100 : ℝ) ≤ -(t - -(1 / 6)); linarith) (neg_le_abs _)
    · exact le_trans (by show (49 / 100 : ℝ) ≤ t - -(1 / 6); linarith) (le_abs_self _)
  let P : ℝ → ℝ := fun s => ∫ t in (-(2 / 3) : ℝ)..s, b t
  have hP : ∀ s, HasDerivAt P (b s) s := fun s => hc.integral_hasStrictDerivAt _ s |>.hasDerivAt
  let Φ : ℝ → ℝ := fun s => s + 1 / 3 - c * P s
  have hΦ : ∀ s, HasDerivAt Φ (1 - c * b s) s := fun s =>
    ((hasDerivAt_id s).add_const _).sub ((hP s).const_mul c)
  refine ⟨Φ, ?_, fun s => ?_, 1 / 100, by norm_num, fun s hs => ?_, fun s hs => ?_⟩
  · refine contDiff_infty_iff_deriv.2 ⟨fun s => (hΦ s).differentiableAt, ?_⟩
    rw [funext fun s => (hΦ s).deriv]
    exact contDiff_const.sub (contDiff_const.mul b.contDiff)
  · rw [(hΦ s).deriv]
    have h1 : c * b s ≤ c := mul_le_of_le_one_right (by positivity) b.le_one
    have h2 : c < 1 := by
      rw [hcdef, div_lt_one (by positivity)]
      linarith
    linarith
  · have h0 : P s = 0 := by
      refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
      refine hzero t (Or.inl ?_)
      rcases Set.mem_uIcc.1 ht with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
    show s + 1 / 3 - c * P s = s + 1 / 3
    rw [h0, mul_zero, sub_zero]
  · have h0 : P s = I := by
      have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hc.intervalIntegrable (-(2 / 3)) (1 / 3)) (hc.intervalIntegrable (1 / 3) s)
      have hz : ∫ t in (1 / 3 : ℝ)..s, b t = 0 := by
        refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
        refine hzero t (Or.inr ?_)
        rcases Set.mem_uIcc.1 ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
      rw [hz, add_zero, ← hI] at h
      exact h.symm
    show s + 1 / 3 - c * P s = s - 1 / 3
    rw [h0, hcdef]
    field_simp
    ring

/-- A right collapse exists. -/
theorem exists_isRightCollapse : ∃ Φ, IsRightCollapse Φ := by
  obtain ⟨Φ, hΦ⟩ := exists_isLeftCollapse
  refine ⟨fun s => -Φ (-s), ?_⟩
  show IsLeftCollapse fun s => -(-Φ (- -s))
  simpa using hΦ

end ConformalNet.Sector

end
