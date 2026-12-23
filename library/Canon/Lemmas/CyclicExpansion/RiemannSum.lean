/-
Riemann sums over the points `n / p` of a continuous map with compact support.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Analysis.Complex.Basic

/-!
# Riemann sums over the integers

For a continuous map `g : ℝ → ℂ` with compact support the averages `(1/p) ∑_{n ∈ ℤ} g (n/p)` tend
to the integral of `g`.  With `g x = f x e^{2πiσx}` these are the sums over `ℤ` of a cyclic
expansion at the primitive `2p`-th roots of unity next to a `2β`-th root of unity, as in
Proposition 1.4 (3) of Marché and Santharoubane.

## Main result

* `CyclicExpansion.tendsto_smul_finsum_div`: the limit.
-/

open Filter Topology MeasureTheory Set

namespace CyclicExpansion

/-- The averages `(1/p) ∑_{n ∈ ℤ} g (n/p)` of a continuous map with compact support tend to its
integral. -/
theorem tendsto_smul_finsum_div {g : ℝ → ℂ} (hc : Continuous g) (hs : HasCompactSupport g) :
    Tendsto (fun p : ℕ => (1 / (p : ℝ)) • ∑ᶠ n : ℤ, g ((n : ℝ) / p)) atTop
      (𝓝 (∫ x, g x)) := by
  obtain ⟨R₀, hR₀⟩ := hs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨R, hR⟩ := exists_nat_gt R₀
  have hzero : ∀ x : ℝ, (R : ℝ) ≤ |x| → g x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport
    fun h => by
      have := hR₀ h
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
      linarith
  have hint : ∫ x, g x = ∫ x in (-(R : ℝ))..R, g x :=
    (intervalIntegral.integral_eq_integral_of_support_subset fun x hx => by
      by_contra h
      refine hx (hzero x ?_)
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at h
      rcases h with h | h
      · exact le_trans (by linarith) (neg_le_abs x)
      · exact le_trans h.le (le_abs_self x)).symm
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hgδ⟩ := Metric.uniformContinuous_iff.1 (hs.uniformContinuous_of_continuous hc)
    (ε / (2 * R + 1)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N + 1, fun p hp => ?_⟩
  have hpR : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hpδ : 1 / (p : ℝ) < δ := by
    have hNp : (N : ℝ) < p := by exact_mod_cast (by omega : N < p)
    rw [div_lt_iff₀ hpR]
    have h1 := (div_lt_iff₀ hδ).1 (hN.trans hNp)
    linarith
  set a : ℕ → ℝ := fun k => -(R : ℝ) + k / p with ha
  have hsum : ∑ᶠ n : ℤ, g ((n : ℝ) / p) = ∑ k ∈ Finset.range (2 * R * p), g (a k) := by
    have hsupp : (Function.support fun n : ℤ => g ((n : ℝ) / p)) ⊆
        ((Finset.range (2 * R * p)).image fun k : ℕ => (k : ℤ) - R * p : Finset ℤ) := by
      intro n hn
      rw [Finset.coe_image, Set.mem_image]
      have habs : |(n : ℝ) / p| < R := lt_of_not_ge fun h => hn (hzero _ h)
      rw [abs_div, abs_of_pos hpR, div_lt_iff₀ hpR] at habs
      have hnat : |n| < (R : ℤ) * p := by exact_mod_cast habs
      rw [abs_lt] at hnat
      refine ⟨(n + R * p).toNat, ?_, by omega⟩
      rw [Finset.coe_range, Set.mem_Iio, Int.toNat_lt (by omega)]
      push_cast
      linarith
    rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_image fun x _ y _ h => by
      simpa using h]
    refine Finset.sum_congr rfl fun k _ => congrArg g ?_
    simp only [ha]
    push_cast
    field_simp
    ring
  have hsplit : ∫ x in (-(R : ℝ))..R, g x =
      ∑ k ∈ Finset.range (2 * R * p), ∫ x in a k..a (k + 1), g x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun k _ => hc.intervalIntegrable _ _]
    congr 1
    · simp [ha]
    · simp only [ha]
      push_cast
      field_simp
      ring
  have hstep : ∀ k, a (k + 1) - a k = 1 / (p : ℝ) := fun k => by
    simp only [ha]
    push_cast
    field_simp
    ring
  have hterm : ∀ k, ‖(∫ x in a k..a (k + 1), g x) - (1 / (p : ℝ)) • g (a k)‖ ≤
      ε / (2 * R + 1) * (1 / p) := by
    intro k
    rw [← hstep, ← intervalIntegral.integral_const, ← intervalIntegral.integral_sub
      (hc.intervalIntegrable _ _) intervalIntegrable_const]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_).trans
      (by rw [abs_of_pos (by rw [hstep]; positivity)])
    rw [← dist_eq_norm]
    refine (hgδ ?_).le
    rw [uIoc_of_le (by linarith [hstep k, (by positivity : (0 : ℝ) < 1 / p)]), Set.mem_Ioc] at hx
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]
    linarith [hstep k, hx.2]
  rw [hint, hsplit, hsum, Finset.smul_sum, dist_eq_norm, ← Finset.sum_sub_distrib]
  calc ‖∑ k ∈ Finset.range (2 * R * p), ((1 / (p : ℝ)) • g (a k) - ∫ x in a k..a (k + 1), g x)‖
      ≤ ∑ _k ∈ Finset.range (2 * R * p), ε / (2 * R + 1) * (1 / p) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by rw [norm_sub_rev]; exact hterm k)
    _ = ε * (2 * R / (2 * R + 1)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        field_simp
    _ < ε := by
        refine mul_lt_of_lt_one_right hε ?_
        rw [div_lt_one (by positivity)]
        linarith

end CyclicExpansion
