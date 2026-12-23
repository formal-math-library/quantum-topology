import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A diffeomorphism of the line that halves an interval

There is a diffeomorphism of the real line which is the identity near and below `0` and the
translation by `-1/2` near and above `1`: it fits the unit interval into its own first half, with
unit speed at both ends.

## Main results

* `ComplementaryLemmas.exists_halving`: the diffeomorphism.
-/

open Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology

namespace ComplementaryLemmas

/-- A diffeomorphism of the line that fits the unit interval into its own first half, with unit
speed at both ends: it is the identity up to `1/8` and subtracts `1/2` from `7/8` on. -/
theorem exists_halving : ∃ g : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞,
    StrictMono g ∧ (∀ x ≤ 1 / 8, g x = x) ∧ ∀ x, 7 / 8 ≤ x → g x = x - 1 / 2 := by
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨5 / 16, 3 / 8, by norm_num, by norm_num⟩
  have hbc : Continuous b := b.continuous
  have hbi (u v : ℝ) : IntervalIntegrable b volume u v := hbc.intervalIntegrable u v
  have hb0 (x : ℝ) (hx : 3 / 8 ≤ |x - 1 / 2|) : b x = 0 :=
    b.zero_of_le_dist (by simpa [Real.dist_eq] using hx)
  let G : ℝ → ℝ := fun x ↦ ∫ t in (1 / 8 : ℝ)..x, b t
  have hG (x : ℝ) : HasDerivAt G (b x) x :=
    intervalIntegral.integral_hasDerivAt_right (hbi _ _)
      hbc.stronglyMeasurable.stronglyMeasurableAtFilter hbc.continuousAt
  have hGs : ContDiff ℝ ∞ G := contDiff_infty_iff_deriv.2
    ⟨fun x ↦ (hG x).differentiableAt, by rw [funext fun x ↦ (hG x).deriv]; exact b.contDiff⟩
  have hlow (x : ℝ) (hx : x ≤ 1 / 8) : G x = 0 := by
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans
      (intervalIntegral.integral_zero (a := 1 / 8) (b := x))
    rw [uIcc_of_ge hx] at ht
    exact hb0 t (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])
  have hhigh (x : ℝ) (hx : 7 / 8 ≤ x) : G x = G (7 / 8) := by
    refine (intervalIntegral.integral_add_adjacent_intervals (hbi (1 / 8) (7 / 8))
      (hbi (7 / 8) x)).symm.trans ?_
    have : ∫ t in (7 / 8 : ℝ)..x, b t = 0 := by
      refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans
        (intervalIntegral.integral_zero (a := 7 / 8) (b := x))
      rw [uIcc_of_le hx] at ht
      exact hb0 t (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1])
    rw [this, add_zero]
  -- the bump equals one on an interval of length `5 / 8`
  have hA : 5 / 8 ≤ G (7 / 8) := by
    have h₁ : ∫ t in (3 / 16 : ℝ)..(13 / 16), b t = 5 / 8 := by
      refine (intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun t ht ↦ ?_).trans
        (by rw [intervalIntegral.integral_const]; norm_num)
      rw [uIcc_of_le (by norm_num)] at ht
      refine b.one_of_mem_closedBall ?_
      rw [mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    rw [← h₁]
    exact intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num)
      (.of_forall fun t ↦ b.nonneg) (hbi _ _)
  set A := G (7 / 8)
  have hA0 : 0 < A := by linarith
  let g : ℝ → ℝ := fun x ↦ x - (2 * A)⁻¹ * G x
  have hg (x : ℝ) : HasDerivAt g (1 - (2 * A)⁻¹ * b x) x :=
    (hasDerivAt_id x).sub ((hG x).const_mul _)
  have hpos (x : ℝ) : 0 < 1 - (2 * A)⁻¹ * b x := by
    have h₁ : (2 * A)⁻¹ * b x ≤ (2 * A)⁻¹ :=
      mul_le_of_le_one_right (by positivity) b.le_one
    have h₂ : (2 * A)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have hgs : ContDiff ℝ ∞ g := contDiff_id.sub (contDiff_const.mul hGs)
  have hmono : StrictMono g := strictMono_of_deriv_pos fun x ↦ by rw [(hg x).deriv]; exact hpos x
  have hglow (x : ℝ) (hx : x ≤ 1 / 8) : g x = x := by simp only [g, hlow x hx, mul_zero, sub_zero]
  have hghigh (x : ℝ) (hx : 7 / 8 ≤ x) : g x = x - 1 / 2 := by
    simp only [g, hhigh x hx]
    congr 1
    field_simp
  have hsurj : Function.Surjective g := hgs.continuous.surjective
    (tendsto_atTop.2 fun c ↦ by
      filter_upwards [eventually_ge_atTop (max (7 / 8) (c + 1 / 2))] with x hx
      rw [hghigh x (le_of_max_le_left hx)]
      linarith [le_of_max_le_right hx])
    (tendsto_atBot.2 fun c ↦ by
      filter_upwards [eventually_le_atBot (min (1 / 8) c)] with x hx
      rw [hglow x (le_min_iff.1 hx).1]
      exact (le_min_iff.1 hx).2)
  let e : ℝ ≃ₜ ℝ := (hmono.orderIsoOfSurjective g hsurj).toHomeomorph
  have he : ContDiff ℝ ∞ e.symm :=
    e.contDiff_symm_deriv (fun x ↦ (hpos x).ne') hg hgs
  exact ⟨⟨e.toEquiv, hgs.contMDiff, he.contMDiff⟩, hmono, hglow, hghigh⟩

end ComplementaryLemmas
