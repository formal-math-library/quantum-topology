import Canon.Lemmas.ComplementaryLemmas.EichlerShimura.Unfolding
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Integrals over the upper half plane and local convergence in the mean

## Main results

* `ComplementaryLemmas.EichlerShimura.integral_eq_setIntegral`: an integral for the hyperbolic measure as
  an integral for the Lebesgue measure.
* `ComplementaryLemmas.EichlerShimura.IsQuotientMeasure.tendsto_integral_mul`: convergence in the mean over
  a quotient implies convergence of integrals against continuous functions with compact support.
-/

open UpperHalfPlane hiding I
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace ComplementaryLemmas.EichlerShimura

/-- The image of the upper half plane in the plane. -/
theorem range_coe_eq : range UpperHalfPlane.coe = upperHalfPlaneSet := by
  ext z
  exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ v.im_pos, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩

/-- An integral for the hyperbolic measure as an integral for the Lebesgue measure. -/
theorem integral_eq_setIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℂ → E) :
    ∫ z : ℍ, F z = ∫ z in upperHalfPlaneSet, (z.im ^ 2)⁻¹ • F z := by
  have h1 : Measurable fun z : ℍ ↦ NNReal.mk z.im z.im_pos.le := continuous_im.measurable.subtype_mk
  have hm : Measurable fun z : ℍ ↦ (1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2 :=
    (measurable_const.div h1).pow_const 2
  rw [volume_def, integral_withDensity_eq_integral_smul hm, ← range_coe_eq,
    ← measurableEmbedding_coe.map_comap, measurableEmbedding_coe.integral_map]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp [NNReal.smul_def]

/-- What holds almost everywhere in the plane holds almost everywhere for the hyperbolic measure. -/
theorem ae_of_ae_restrict {p : ℂ → Prop} (h : ∀ᵐ z ∂volume.restrict upperHalfPlaneSet, p z) :
    ∀ᵐ z : ℍ, p z := by
  rw [← range_coe_eq, ← measurableEmbedding_coe.map_comap,
    measurableEmbedding_coe.ae_map_iff] at h
  exact (withDensity_absolutelyContinuous _ _).ae_le h

/-- The square of the norm for the exponent two is the integral of the square. -/
theorem eLpNorm_two_sq {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] (f : X → E)
    (μ : Measure X) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have h : eLpNorm f 2 μ ^ 2 = _ :=
    (ENNReal.rpow_natCast _ 2).symm.trans (eLpNorm_nnreal_pow_eq_lintegral two_ne_zero)
  rw [h]
  exact lintegral_congr fun x ↦ ENNReal.rpow_natCast _ 2

/-- Convergence in the quadratic mean implies convergence of the integrals against square integrable
functions. -/
theorem tendsto_integral_mul {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : ℕ → X → ℂ}
    {f h : X → ℂ} (hF : ∀ n, MemLp (F n) 2 μ) (hf : MemLp f 2 μ)
    (hlim : Tendsto (fun n ↦ eLpNorm (F n - f) 2 μ) atTop (𝓝 0)) (hh : MemLp h 2 μ) :
    Tendsto (fun n ↦ ∫ x, F n x * h x ∂μ) atTop (𝓝 (∫ x, f x * h x ∂μ)) := by
  refine tendsto_integral_of_L1' _ (hf.integrable_mul (p := 2) (q := 2) hh).1
    (Eventually.of_forall fun n ↦ (hF n).integrable_mul (p := 2) (q := 2) hh) ?_
  have hle (n : ℕ) : eLpNorm ((fun x ↦ F n x * h x) - fun x ↦ f x * h x) 1 μ ≤
      eLpNorm (F n - f) 2 μ * eLpNorm h 2 μ := by
    have h1 : ((fun x ↦ F n x * h x) - fun x ↦ f x * h x) = (F n - f) • h := by
      ext x
      simp [sub_mul]
    rw [h1]
    exact eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) hh.1 ((hF n).sub hf).1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) hle
  have h3 := ENNReal.Tendsto.mul_const (b := eLpNorm h 2 μ) hlim (Or.inr hh.2.ne)
  rwa [zero_mul] at h3

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X] [TopologicalSpace X]
  {μ ν : Measure X} {f h : X → ℂ}

/-- A function that is square integrable over the quotient is so on compact sets. -/
theorem IsQuotientMeasure.memLp_restrict (hν : IsQuotientMeasure G μ ν) {K : Set X}
    (hK : IsCompact K) (hf : MemLp f 2 ν) : MemLp f 2 (μ.restrict K) := by
  obtain ⟨C, hC⟩ := hν.exists_restrict_le K hK
  exact (hf.smul_measure (c := (C : ℝ≥0∞)) ENNReal.coe_ne_top).mono_measure hC

/-- Convergence in the quadratic mean over the quotient implies convergence on compact sets. -/
theorem IsQuotientMeasure.tendsto_eLpNorm_restrict (hν : IsQuotientMeasure G μ ν) {K : Set X}
    (hK : IsCompact K) {F : ℕ → X → ℂ} (hlim : Tendsto (fun n ↦ eLpNorm (F n) 2 ν) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (F n) 2 (μ.restrict K)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hν.exists_restrict_le K hK
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le)
    fun n ↦ eLpNorm_mono_measure (F n) hC
  have hC' : (C : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.coe_ne_top
  have h := ENNReal.Tendsto.const_mul hlim (Or.inr hC')
  rw [mul_zero] at h
  exact h.congr fun n ↦ (eLpNorm_smul_measure_of_ne_top ENNReal.ofNat_ne_top _ _).symm

/-- Convergence in the quadratic mean over a quotient implies convergence of the integrals against
continuous functions with compact support. -/
theorem IsQuotientMeasure.tendsto_integral_mul [OpensMeasurableSpace X]
    [IsFiniteMeasureOnCompacts μ] (hν : IsQuotientMeasure G μ ν) {F : ℕ → X → ℂ}
    (hF : ∀ n, MemLp (F n) 2 ν) (hf : MemLp f 2 ν)
    (hlim : Tendsto (fun n ↦ eLpNorm (F n - f) 2 ν) atTop (𝓝 0)) (hh : Continuous h)
    (hc : HasCompactSupport h) :
    Tendsto (fun n ↦ ∫ x, F n x * h x ∂μ) atTop (𝓝 (∫ x, f x * h x ∂μ)) := by
  have h1 (g : X → ℂ) : ∫ x, g x * h x ∂μ = ∫ x in tsupport h, g x * h x ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]).symm
  simp only [h1]
  exact EichlerShimura.tendsto_integral_mul (fun n ↦ hν.memLp_restrict hc (hF n))
    (hν.memLp_restrict hc hf) (hν.tendsto_eLpNorm_restrict hc hlim)
    ((hh.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self)

end ComplementaryLemmas.EichlerShimura
