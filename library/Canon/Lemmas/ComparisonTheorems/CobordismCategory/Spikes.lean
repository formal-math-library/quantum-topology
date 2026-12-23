import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Curves
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Curves that tend to a line with finitely many derivatives

The curves `y = (t - 1/2) ^ k`, cut off at a distance from `1/2` that tends to zero, tend to the
line `y = 0` with all derivatives of order less than `k`, but not with the derivative of order `k`.

## Main definitions

* `ComparisonTheorems.CobordismCategory.spike k n`, `ComparisonTheorems.CobordismCategory.flat`: the functions.

## Main results

* `ComparisonTheorems.CobordismCategory.iteratedDeriv_spike`: the derivatives at `1/2`.
* `ComparisonTheorems.CobordismCategory.tendstoUniformly_iteratedDeriv_spike`
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.CobordismCategory

/-- A smooth function that is `1` near `0` and vanishes outside of `(-2, 2)`. -/
def cutoff : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The power `t ^ k`, cut off. -/
def cutPower (k : ℕ) (t : ℝ) : ℝ := t ^ k * cutoff t

/-- The power `t ^ k`, cut off, is smooth. -/
theorem contDiff_cutPower (k : ℕ) : ContDiff ℝ ∞ (cutPower k) :=
  (contDiff_id.pow k).mul cutoff.contDiff

/-- The power `t ^ k`, cut off, vanishes outside of `(-2, 2)`. -/
theorem cutPower_eq_zero {k : ℕ} {t : ℝ} (ht : 2 ≤ abs t) : cutPower k t = 0 := by
  have h : cutoff t = 0 := cutoff.zero_of_le_dist (by rwa [dist_zero_right])
  rw [cutPower, h, mul_zero]

/-- The power `t ^ k`, cut off, has compact support. -/
theorem hasCompactSupport_cutPower (k : ℕ) : HasCompactSupport (cutPower k) :=
  cutoff.hasCompactSupport.mul_left

/-- Moved to `1/2` and shrunk by a factor of at least `5`, the power vanishes near `0` and `1`. -/
theorem cutPower_scale_eq_zero (k n : ℕ) {t : ℝ} (ht : t ∉ Icc (1 / 10 : ℝ) (1 - 1 / 10)) :
    cutPower k ((n + 5) * (t - 1 / 2)) = 0 := by
  have h : 2 / 5 ≤ abs (t - 1 / 2) := by
    by_contra! h
    rw [abs_lt] at h
    exact ht ⟨by linarith, by linarith⟩
  refine cutPower_eq_zero ?_
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have : (5 : ℝ) ≤ n + 5 := by linarith [n.cast_nonneg (α := ℝ)]
  nlinarith

/-- The **spike** `t ↦ (n + 5)⁻ᵏ f ((n + 5) (t - 1/2))`, where `f` is the power `t ^ k`, cut off: it
is `(t - 1/2) ^ k` near `1/2`, and its support shrinks to this point. -/
def spike (k n : ℕ) : Profile where
  toFun t := ((n + 5 : ℝ) ^ k)⁻¹ * cutPower k ((n + 5) * (t - 1 / 2))
  contDiff := contDiff_const.mul ((contDiff_cutPower k).comp (by fun_prop))
  exists_eq_zero :=
    ⟨1 / 10, by norm_num, fun t ht ↦ by rw [cutPower_scale_eq_zero k n ht, mul_zero]⟩

/-- Near `1/2` a spike is `(t - 1/2) ^ k`. -/
theorem spike_eventuallyEq (k n : ℕ) : (spike k n).toFun =ᶠ[𝓝 (1 / 2)] fun t ↦ (t - 1 / 2) ^ k := by
  have h : ∀ᶠ t : ℝ in 𝓝 (1 / 2), cutoff ((n + 5) * (t - 1 / 2)) = 1 := by
    have hc : Tendsto (fun t : ℝ ↦ (n + 5) * (t - 1 / 2)) (𝓝 (1 / 2)) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by ring)
    exact hc.eventually cutoff.eventuallyEq_one
  filter_upwards [h] with t ht
  have h₀ : (n + 5 : ℝ) ^ k ≠ 0 := by positivity
  change ((n + 5 : ℝ) ^ k)⁻¹ * (((n + 5) * (t - 1 / 2)) ^ k * cutoff ((n + 5) * (t - 1 / 2))) = _
  rw [ht, mul_one, mul_pow, inv_mul_cancel_left₀ h₀]

/-- At `1/2` a spike has one derivative that is not zero, the one of order `k`. -/
theorem iteratedDeriv_spike (k n i : ℕ) :
    iteratedDeriv i (spike k n).toFun (1 / 2) = ↑(if i = k then k.factorial else 0) := by
  rw [(spike_eventuallyEq k n).iteratedDeriv_eq, iteratedDeriv_comp_sub_const i (· ^ k)]
  exact (congrArg _ (sub_self _)).trans iteratedDeriv_fun_pow_zero

/-- The derivatives of order less than `k` of the spikes tend to zero. -/
theorem tendstoUniformly_iteratedDeriv_spike {i k : ℕ} (h : i < k) :
    TendstoUniformly (fun n ↦ iteratedDeriv i (spike k n).toFun) 0 atTop := by
  obtain ⟨C, hC⟩ := ((contDiff_cutPower k).continuous_iteratedFDeriv (m := i) (mod_cast le_top))
    |>.bounded_above_of_compact_support ((hasCompactSupport_cutPower k).iteratedFDeriv i)
  have key (n : ℕ) (t : ℝ) : ‖iteratedDeriv i (spike k n).toFun t‖ ≤ C / (n + 5) := by
    have h₁ : iteratedDeriv i (spike k n).toFun t = ((n + 5 : ℝ) ^ k)⁻¹ *
        ((n + 5) ^ i * iteratedDeriv i (cutPower k) ((n + 5) * (t - 1 / 2))) := by
      change iteratedDeriv i (fun t ↦ ((n + 5 : ℝ) ^ k)⁻¹ *
        cutPower k ((n + 5) * (t - 1 / 2))) t = _
      rw [iteratedDeriv_const_mul_field,
        iteratedDeriv_comp_sub_const i (fun t ↦ cutPower k ((n + 5) * t)),
        iteratedDeriv_comp_const_mul ((contDiff_cutPower k).of_le (mod_cast le_top))]
    have h₂ : (1 : ℝ) ≤ n + 5 := by linarith [n.cast_nonneg (α := ℝ)]
    have h₃ : (n + 5 : ℝ) ^ i * (n + 5) ≤ (n + 5) ^ k := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ h₂ h
    have h₄ := hC ((n + 5) * (t - 1 / 2))
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h₄
    rw [h₁, norm_mul, norm_mul, norm_inv,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n + 5) ^ k),
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n + 5) ^ i), inv_mul_le_iff₀ (by positivity),
      mul_div_assoc', le_div_iff₀ (by positivity)]
    calc
      _ = (n + 5 : ℝ) ^ i * (n + 5) *
          ‖iteratedDeriv i (cutPower k) ((n + 5) * (t - 1 / 2))‖ := by ring
      _ ≤ (n + 5) ^ k * C := mul_le_mul h₃ h₄ (norm_nonneg _) (by positivity)
  refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
  have h₅ : Tendsto (fun n : ℕ ↦ C / (n + 5 : ℝ)) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_div_atTop C
  filter_upwards [h₅.eventually_lt_const hε] with n hn t
  rw [Pi.zero_apply, dist_zero_left]
  exact (key n t).trans_lt hn

/-- The straight line. -/
def flat : Profile := ⟨0, contDiff_const, 1, one_pos, fun _ _ ↦ rfl⟩

end ComparisonTheorems.CobordismCategory
