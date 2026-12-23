/-
Integrals of products of functions that converge in the mean.
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Convergence in the mean

The product of real functions that converge in the mean and bounded complex functions that converge
almost everywhere has a convergent integral.

## Main result

* `tendsto_integral_mul_of_mean`
-/

open Filter MeasureTheory
open scoped Topology

/-- **Products** of functions that converge in the mean and bounded functions that converge
almost everywhere. -/
theorem tendsto_integral_mul_of_mean {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {f' : X → ℝ} {g : ℕ → X → ℂ} {g' : X → ℂ} {C : ℝ}
    (h : Tendsto (fun n => ∫ x, |f n x - f' x| ∂μ) atTop (𝓝 0))
    (hf : ∀ᶠ n in atTop, Integrable (f n) μ) (hf' : Integrable f' μ)
    (hg : ∀ᶠ n in atTop, AEStronglyMeasurable (g n) μ) (hC : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖g n x‖ ≤ C)
    (hg' : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (g' x))) :
    Tendsto (fun n => ∫ x, f n x * g n x ∂μ) atTop (𝓝 (∫ x, f' x * g' x ∂μ)) := by
  have h1 : Tendsto (fun n => ∫ x, f' x * g n x ∂μ) atTop (𝓝 (∫ x, f' x * g' x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => |f' x| * C) ?_ ?_
      (hf'.abs.mul_const C) (hg'.mono fun x hx => hx.const_mul _)
    · exact hg.mono fun n hn => hf'.ofReal.aestronglyMeasurable.mul hn
    · filter_upwards [hC] with n hn
      filter_upwards [hn] with x hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have h2 : Tendsto (fun n => ∫ x, (f n x - f' x : ℝ) * g n x ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n => (∫ x, |f n x - f' x| ∂μ) * C) ?_
      (by simpa using h.mul_const C)
    filter_upwards [hf, hC] with n hn hn'
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le ((hn.sub hf').abs.mul_const C) ?_
    filter_upwards [hn'] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [hf, hg, hC] with n hn hn' hn''
  have i1 : Integrable (fun x => (f' x : ℂ) * g n x) μ := hf'.ofReal.mul_bdd hn' hn''
  have i2 : Integrable (fun x => ((f n x - f' x : ℝ) : ℂ) * g n x) μ :=
    (hn.sub hf').ofReal.mul_bdd hn' hn''
  rw [← integral_add i1 i2]
  congr with x
  push_cast
  ring
