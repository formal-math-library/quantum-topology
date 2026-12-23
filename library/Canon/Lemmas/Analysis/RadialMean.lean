/-
Means over rays of functions that tend to zero in the mean.
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Means over rays

If bounded functions on a ball tend to zero in the mean, then so do their means over the segments
from the centre, and all functions that are bounded by these means.

## Main result

* `tendsto_setIntegral_of_le_integral_smul`
-/

open Filter MeasureTheory Metric Set
open scoped Pointwise Topology

/-- **Means over rays** of functions that tend to zero in the mean on a ball. -/
theorem tendsto_setIntegral_of_le_integral_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {f g : ℕ → E → ℝ} {B C : ℝ} (hg : ∀ᶠ n in atTop, ContinuousOn (g n) (closedBall 0 B))
    (h0 : ∀ n p, 0 ≤ g n p) (hC : ∀ᶠ n in atTop, ∀ p ∈ closedBall 0 B, g n p ≤ C)
    (h : Tendsto (fun n => ∫ p in ball 0 B, g n p ∂μ) atTop (𝓝 0)) (hf0 : ∀ n p, 0 ≤ f n p)
    (hf : ∀ᶠ n in atTop, ∀ p ∈ ball 0 B, f n p ≤ ∫ t in (0 : ℝ)..1, g n (t • p)) :
    Tendsto (fun n => ∫ p in ball 0 B, f n p ∂μ) atTop (𝓝 0) := by
  have hm {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {p : E} {r : ℝ} (hp : ‖p‖ ≤ r) : ‖t • p‖ ≤ r := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg p) ht.2).trans hp
  have hi : ∀ᶠ n in atTop, Integrable (Function.uncurry fun (p : E) (t : ℝ) => g n (t • p))
      ((μ.restrict (ball 0 B)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    filter_upwards [hg] with n hn
    rw [Measure.prod_restrict]
    have h1 : ContinuousOn (Function.uncurry fun (p : E) (t : ℝ) => g n (t • p))
        (closedBall 0 B ×ˢ Icc 0 1) :=
      hn.comp (f := fun x : E × ℝ => x.2 • x.1) (by fun_prop) fun x hx =>
        mem_closedBall_zero_iff.2 (hm hx.2 (mem_closedBall_zero_iff.1 hx.1))
    exact (h1.integrableOn_compact ((isCompact_closedBall 0 B).prod isCompact_Icc)).mono_set
      (prod_mono ball_subset_closedBall Ioc_subset_Icc_self)
  have key : Tendsto (fun n => ∫ t in Ioc (0 : ℝ) 1, ∫ p in ball 0 B, g n (t • p) ∂μ) atTop
      (𝓝 (∫ t in Ioc (0 : ℝ) 1, 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C * μ.real (ball 0 B))
      (hi.mono fun n hn => hn.integral_prod_right.aestronglyMeasurable) ?_
      (integrableOn_const measure_Ioc_lt_top.ne) (ae_restrict_of_forall_mem measurableSet_Ioc
        fun t ht => ?_)
    · filter_upwards [hC] with n hn
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
      refine norm_setIntegral_le_of_norm_le_const measure_ball_lt_top fun p hp => ?_
      rw [Real.norm_of_nonneg (h0 _ _)]
      exact hn _ (mem_closedBall_zero_iff.2
        (hm (Ioc_subset_Icc_self ht) (mem_ball_zero_iff.1 hp).le))
    · simp only [Measure.setIntegral_comp_smul_of_pos μ _ _ ht.1]
      have h1 := h.const_mul ((t ^ Module.finrank ℝ E)⁻¹)
      rw [mul_zero] at h1
      refine squeeze_zero' (.of_forall fun n => smul_nonneg (inv_nonneg.2 (pow_nonneg ht.1.le _))
        (integral_nonneg (h0 n))) ?_ h1
      filter_upwards [hg] with n hn
      refine mul_le_mul_of_nonneg_left (setIntegral_mono_set ?_ (.of_forall (h0 n))
        (.of_forall ?_)) (inv_nonneg.2 (pow_nonneg ht.1.le _))
      · exact (hn.integrableOn_compact (isCompact_closedBall 0 B)).mono_set ball_subset_closedBall
      · rintro _ ⟨p, hp, rfl⟩
        exact mem_ball_zero_iff.2
          ((hm (Ioc_subset_Icc_self ht) le_rfl).trans_lt (mem_ball_zero_iff.1 hp))
  rw [integral_zero] at key
  refine squeeze_zero' (.of_forall fun n => integral_nonneg (hf0 n)) ?_ key
  filter_upwards [hi, hf] with n hn hn'
  rw [← integral_integral_swap hn]
  simp only [intervalIntegral.integral_of_le zero_le_one] at hn'
  exact integral_mono_of_nonneg (.of_forall (hf0 n)) hn.integral_prod_left
    (ae_restrict_of_forall_mem measurableSet_ball hn')
