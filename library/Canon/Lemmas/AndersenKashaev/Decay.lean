import Canon.Lemmas.AndersenKashaev.Weight
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exponential decay of products of tetrahedral weights

A product of weight functions of linear forms on a finite-dimensional space, times phases, decays
exponentially as soon as the sum of their piecewise linear rates is positive off the origin, and
is then integrable for every Haar measure.
-/

open MeasureTheory Filter Topology
open scoped Real

noncomputable section

namespace AndersenKashaev

/-- The rate is homogeneous of degree one under non-negative scalars. -/
theorem rate_mul {r : ℝ} (hr : 0 ≤ r) (α β u : ℝ) : rate α β (r * u) = r * rate α β u := by
  rcases hr.eq_or_lt with rfl | hr'
  · simp [rate]
  · have h : r * u ≤ 0 ↔ u ≤ 0 := by
      constructor <;> intro h <;> nlinarith
    unfold rate
    rw [if_congr h rfl rfl]
    split_ifs <;> ring

/-- The rate is continuous. -/
theorem continuous_rate (α β : ℝ) : Continuous (rate α β) :=
  Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun u hu => by
    simp [show u = 0 from hu]

/-- A continuous positively homogeneous function which is positive off the origin dominates a
multiple of the norm. -/
theorem exists_mul_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Φ : E → ℝ} (hΦ : Continuous Φ)
    (hom : ∀ r : ℝ, 0 ≤ r → ∀ x, Φ (r • x) = r * Φ x) (hpos : ∀ x, x ≠ 0 → 0 < Φ x) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x, κ * ‖x‖ ≤ Φ x := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have h0 : Φ 0 = 0 := by simpa using hom 0 le_rfl 0
  rcases (Metric.sphere (0 : E) 1).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp [h0]
    · exact absurd (show ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 by simp [norm_smul, hx]) (by simp [he])
  · obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne hΦ.continuousOn
    refine ⟨Φ x₀, hpos _ (ne_zero_of_mem_unit_sphere ⟨x₀, hx₀⟩), fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp [h0]
    · have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
      have h : Φ x₀ ≤ Φ (‖x‖⁻¹ • x) := hmin (by simp [norm_smul, hx])
      rw [hom _ (by positivity), ← div_eq_inv_mul, le_div_iff₀ hn] at h
      exact h

/-- An exponentially decaying function of the norm is integrable for a Haar measure. -/
theorem integrable_exp_neg_mul_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {κ : ℝ} (hκ : 0 < κ) :
    Integrable (fun x : E => Real.exp (-κ * ‖x‖)) μ := by
  set n : ℕ := Module.finrank ℝ E + 1 with hn
  have hint : Integrable (fun x : E => (1 + ‖x‖) ^ (-(n : ℝ))) μ :=
    integrable_one_add_norm (by rw [hn]; push_cast; linarith)
  refine (hint.const_mul ((Real.exp κ * n.factorial / κ ^ n))).mono'
    (by fun_prop : Continuous fun x : E => Real.exp (-κ * ‖x‖)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have hs : 0 < 1 + ‖x‖ := by positivity
  have h := Real.pow_div_factorial_le_exp (κ * (1 + ‖x‖)) (by positivity) n
  rw [Real.norm_eq_abs, Real.abs_exp, Real.rpow_neg hs.le, Real.rpow_natCast, ← div_eq_mul_inv,
    div_div, le_div_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  have e : Real.exp (-κ * ‖x‖) * Real.exp (κ * (1 + ‖x‖)) = Real.exp κ := by
    rw [← Real.exp_add]; ring_nf
  calc Real.exp (-κ * ‖x‖) * (κ ^ n * (1 + ‖x‖) ^ n)
      ≤ Real.exp (-κ * ‖x‖) * (Real.exp (κ * (1 + ‖x‖)) * n.factorial) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = Real.exp κ * n.factorial := by rw [← mul_assoc, e]

/-- A product of exponentially bounded functions of linear forms decays exponentially when the
total rate is positive off the origin. -/
theorem exists_norm_prod_le {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] {f : ι → E → ℂ} (L : ι → E →ₗ[ℝ] ℝ) (α β C : ι → ℝ)
    (hf : ∀ i x, ‖f i x‖ ≤ C i * Real.exp (-rate (α i) (β i) (L i x)))
    (hpos : ∀ x : E, x ≠ 0 → 0 < ∑ i, rate (α i) (β i) (L i x)) :
    ∃ K κ : ℝ, 0 < K ∧ 0 < κ ∧ ∀ x : E, ‖∏ i, f i x‖ ≤ K * Real.exp (-κ * ‖x‖) := by
  obtain ⟨κ, hκ, hle⟩ := exists_mul_norm_le (Φ := fun x : E => ∑ i, rate (α i) (β i) (L i x))
    (continuous_finsetSum _ fun i _ =>
      (continuous_rate _ _).comp (L i).continuous_of_finiteDimensional)
    (fun r hr x => by simp [Finset.mul_sum, rate_mul hr]) hpos
  refine ⟨∏ i, max (C i) 1, κ, Finset.prod_pos fun i _ => by positivity, hκ, fun x => ?_⟩
  calc ‖∏ i, f i x‖ = ∏ i, ‖f i x‖ := norm_prod _ _
    _ ≤ ∏ i, max (C i) 1 * Real.exp (-rate (α i) (β i) (L i x)) :=
        Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ =>
          (hf i x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    _ ≤ _ := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
          (Finset.prod_nonneg fun i _ => by positivity)
        linarith [hle x]

/-- A continuous exponentially decaying function is integrable for a Haar measure. -/
theorem integrable_of_norm_le_exp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → F} (hf : Continuous f) {K κ : ℝ} (hκ : 0 < κ)
    (h : ∀ x, ‖f x‖ ≤ K * Real.exp (-κ * ‖x‖)) : Integrable f μ :=
  ((integrable_exp_neg_mul_norm μ hκ).const_mul K).mono' hf.aestronglyMeasurable
    (Eventually.of_forall h)

end AndersenKashaev
