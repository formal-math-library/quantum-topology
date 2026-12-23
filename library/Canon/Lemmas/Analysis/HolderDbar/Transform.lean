/-
The Cauchy transform near a point where the function has a zero of order one half.
-/
import Canon.Lemmas.RiemannSurface.Similarity.CauchyTransform
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The Cauchy transform at a zero of order one half

If `|τ ζ| ≤ κ |ζ - z₀|^(1/2)`, the Cauchy transform of `τ` has a derivative at `z₀` with an error of
the order `κ |z - z₀|^(3/2)`.  It comes from the identity
`1 / (z - ζ) - 1 / (z₀ - ζ) + (z - z₀) / (z₀ - ζ)² = (z - z₀)² / ((z - ζ) (z₀ - ζ)²)`.

## Main definition

* `HolderDbar.transform`: the Cauchy transform of a vector-valued function.

## Main result

* `HolderDbar.exists_taylor`
-/

open Bornology CauchyTransform Complex MeasureTheory Metric Set
open scoped Real

noncomputable section

namespace HolderDbar

/-- The weight of the remainder, for points at the distance `d`. -/
def weight (d ζ : ℂ) : ℝ :=
  (‖ζ‖ * √‖ζ‖ * ‖ζ - d‖)⁻¹

theorem weight_nonneg (d ζ : ℂ) : 0 ≤ weight d ζ := by
  unfold weight
  positivity

theorem measurable_weight (d : ℂ) : Measurable (weight d) := by
  unfold weight
  fun_prop

/-- The powers of order `-3/2`. -/
theorem norm_mul_sqrt_inv (ζ : ℂ) : (‖ζ‖ * √‖ζ‖)⁻¹ = ‖ζ‖ ^ (-(3 / 2 : ℝ)) := by
  rcases eq_or_ne ζ 0 with rfl | h
  · rw [norm_zero, zero_mul, inv_zero, Real.zero_rpow (by norm_num)]
  · have h0 : 0 < ‖ζ‖ := norm_pos_iff.2 h
    rw [Real.rpow_neg h0.le, Real.sqrt_eq_rpow, ← Real.rpow_one_add' h0.le (by norm_num)]
    norm_num

theorem integrableOn_norm_mul_sqrt_inv (r : ℝ) :
    IntegrableOn (fun ζ : ℂ => (‖ζ‖ * √‖ζ‖)⁻¹) (ball 0 r) :=
  integrableOn_ball_of_norm_le_rpow (by simp [Complex.finrank_real_complex]) (C := 1) (α := 3 / 2)
    (by rw [Complex.finrank_real_complex]; norm_num)
    (Filter.Eventually.of_forall fun ζ => by
      rw [Real.norm_of_nonneg (by positivity), norm_mul_sqrt_inv, one_mul])
    (Measurable.aestronglyMeasurable (by fun_prop))

/-- The weight is integrable for points at the distance one. -/
theorem integrable_weight_one : Integrable (weight 1) := by
  have h1 : IntegrableOn (weight 1) (ball 0 (1 / 2)) := by
    refine Integrable.mono' ((integrableOn_norm_mul_sqrt_inv (1 / 2)).const_mul 2)
      (measurable_weight 1).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
    rw [Real.norm_of_nonneg (weight_nonneg _ _), weight, mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [mem_ball_zero_iff] at hζ
    have h2 : 1 / 2 ≤ ‖ζ - 1‖ := by
      have := norm_sub_norm_le (1 : ℂ) ζ
      rw [norm_one, norm_sub_rev] at this
      linarith
    exact (inv_anti₀ (by norm_num) h2).trans (by norm_num)
  have h2 : IntegrableOn (weight 1) (ball 1 (1 / 2)) := by
    have h3 : IntegrableOn (fun ζ : ℂ => ‖ζ‖⁻¹) (ball 0 (1 / 2)) :=
      integrableOn_ball_of_norm_le_rpow (by simp [Complex.finrank_real_complex]) (C := 1) (α := 1)
        (by rw [Complex.finrank_real_complex]; norm_num)
        (Filter.Eventually.of_forall fun ζ => by
          rw [Real.norm_of_nonneg (by positivity), one_mul, Real.rpow_neg_one])
        (Measurable.aestronglyMeasurable (by fun_prop))
    have h4 := ((measurePreserving_sub_right (volume : Measure ℂ) 1).integrableOn_comp_preimage
      (Homeomorph.subRight 1).measurableEmbedding (f := fun ζ : ℂ => ‖ζ‖⁻¹)
      (s := ball 0 (1 / 2))).2 h3
    have h5 : (fun x : ℂ => x - 1) ⁻¹' ball 0 (1 / 2) = ball 1 (1 / 2) := by
      ext ζ
      simp [dist_eq_norm]
    rw [h5] at h4
    refine Integrable.mono' (Integrable.const_mul h4 4)
      (measurable_weight 1).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
    rw [Real.norm_of_nonneg (weight_nonneg _ _), weight, mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [mem_ball_iff_norm] at hζ
    have h6 : 1 / 2 ≤ ‖ζ‖ := by
      have := norm_sub_norm_le (1 : ℂ) (1 - ζ)
      rw [norm_one, sub_sub_cancel, norm_sub_rev] at this
      linarith
    have h7 : 1 / 2 ≤ √‖ζ‖ := Real.le_sqrt_of_sq_le (by linarith)
    exact (inv_anti₀ (by norm_num) (mul_le_mul h6 h7 (by norm_num) (by positivity))).trans
      (by norm_num)
  have h3 : IntegrableOn (weight 1) (ball 0 (1 / 2) ∪ ball 1 (1 / 2))ᶜ := by
    have h4 : Integrable fun ζ : ℂ => (1 + ‖ζ‖) ^ (-(5 / 2 : ℝ)) :=
      integrable_one_add_norm (by rw [Complex.finrank_real_complex]; norm_num)
    refine Integrable.mono' ((h4.const_mul 45).integrableOn)
      (measurable_weight 1).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_ball.union measurableSet_ball).compl] with ζ hζ
    rw [mem_compl_iff, mem_union, not_or, mem_ball_zero_iff, mem_ball_iff_norm, not_lt,
      not_lt] at hζ
    rw [Real.norm_of_nonneg (weight_nonneg _ _), weight]
    have h5 : (1 + ‖ζ‖) / 3 ≤ ‖ζ‖ := by linarith [hζ.1]
    have h6 : (1 + ‖ζ‖) / 5 ≤ ‖ζ - 1‖ := by
      have := norm_sub_norm_le ζ 1
      rw [norm_one] at this
      linarith [hζ.2]
    have h7 : √(1 + ‖ζ‖) / 3 ≤ √‖ζ‖ := by
      refine (div_le_iff₀ (by norm_num)).2 (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
      rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      linarith
    have h8 : ((1 + ‖ζ‖) * √(1 + ‖ζ‖) * (1 + ‖ζ‖)) = (1 + ‖ζ‖) ^ (5 / 2 : ℝ) := by
      have h0 : 0 ≤ 1 + ‖ζ‖ := by positivity
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' h0 (by norm_num),
        ← Real.rpow_add_one' h0 (by norm_num)]
      norm_num
    rw [Real.rpow_neg (by positivity), ← h8]
    have h9 : (1 + ‖ζ‖) * √(1 + ‖ζ‖) * (1 + ‖ζ‖) / 45 ≤ ‖ζ‖ * √‖ζ‖ * ‖ζ - 1‖ := by
      refine le_trans (le_of_eq ?_) (mul_le_mul (mul_le_mul h5 h7 (by positivity)
        (by positivity)) h6 (by positivity) (by positivity))
      ring
    refine (inv_anti₀ (by positivity) h9).trans (le_of_eq ?_)
    rw [inv_div, div_eq_mul_inv]
  have h4 := (h1.union h2).union h3
  rwa [union_compl_self, integrableOn_univ] at h4

/-- The integral of the weight for points at the distance one. -/
def constant : ℝ :=
  ∫ ζ, weight 1 ζ

theorem constant_nonneg : 0 ≤ constant :=
  integral_nonneg fun ζ => weight_nonneg 1 ζ

/-- The weight scales. -/
theorem weight_mul (d ζ : ℂ) : weight d (d * ζ) = (‖d‖ ^ 2 * √‖d‖)⁻¹ * weight 1 ζ := by
  have h : d * ζ - d = d * (ζ - 1) := by ring
  rw [weight, weight, h, norm_mul, norm_mul, Real.sqrt_mul (norm_nonneg _), ← mul_inv]
  congr 1
  ring

/-- The multiplication by a number scales the area. -/
theorem integral_comp_mul {d : ℂ} (hd : d ≠ 0) (f : ℂ → ℝ) :
    ∫ ζ, f ζ = ‖d‖ ^ 2 * ∫ ζ, f (d * ζ) ∧
      (Integrable (fun ζ => f (d * ζ)) → Integrable f) := by
  have h0 : ‖d‖ ≠ 0 := norm_ne_zero_iff.2 hd
  let u : Circle := ⟨d / ‖d‖, by simp [Submonoid.unitSphere, hd]⟩
  have h1 := Measure.integral_comp_smul_of_nonneg volume f ‖d‖ (hR := norm_nonneg d)
  have h3 : (fun ζ => f (d * ζ)) = (fun ζ => f (‖d‖ • ζ)) ∘ rotation u := funext fun ζ => by
    rw [Function.comp_apply, rotation_apply, Complex.real_smul, ← mul_assoc]
    congr 2
    exact (mul_div_cancel₀ d (ofReal_ne_zero.2 h0)).symm
  have h4 := LinearIsometryEquiv.measurePreserving (rotation u)
  have h5 : MeasurableEmbedding (rotation u) := (rotation u).toHomeomorph.measurableEmbedding
  constructor
  · rw [h3, ← one_mul (∫ ζ, f ζ), ← mul_inv_cancel₀ (a := ‖d‖ ^ 2) (by positivity), mul_assoc]
    rw [Complex.finrank_real_complex, smul_eq_mul] at h1
    rw [← h1]
    exact congrArg _ (h4.integral_comp h5 fun ζ => f (‖d‖ • ζ)).symm
  · intro h
    rw [h3, h4.integrable_comp_emb h5] at h
    exact (integrable_comp_smul_iff volume f h0).1 h

/-- The weight is integrable. -/
theorem integrable_weight {d : ℂ} (hd : d ≠ 0) : Integrable (weight d) := by
  refine (integral_comp_mul hd _).2 ?_
  simp_rw [weight_mul]
  exact integrable_weight_one.const_mul _

/-- The integral of the weight. -/
theorem integral_weight {d : ℂ} (hd : d ≠ 0) : ∫ ζ, weight d ζ = (√‖d‖)⁻¹ * constant := by
  have h0 : 0 < ‖d‖ := norm_pos_iff.2 hd
  rw [(integral_comp_mul hd _).1]
  simp_rw [weight_mul]
  rw [integral_const_mul, ← mul_assoc, mul_inv, mul_inv_cancel_left₀ (by positivity)]
  rfl

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {σ : ℂ → F} {κ R : ℝ} {c z₀ : ℂ}
  {S : Set ℂ}

/-- The Cauchy transform of a vector-valued function. -/
def transform (σ : ℂ → F) (z : ℂ) : F :=
  ∫ ζ, kernel (z - ζ) • σ ζ

/-- The size of the derivative of the Cauchy transform of a function that vanishes off `S`. -/
def bound (S : Set ℂ) : ℝ :=
  (∫ ζ : ℂ in ball 0 1, (‖ζ‖ * √‖ζ‖)⁻¹) + volume.real S

theorem bound_nonneg (S : Set ℂ) : 0 ≤ bound S :=
  add_nonneg (integral_nonneg fun ζ => by positivity) measureReal_nonneg

/-- The integrand of the Cauchy transform. -/
theorem integrable_kernel_smul (hσ : AEStronglyMeasurable σ) {M : ℝ} (hM : ∀ ζ, ‖σ ζ‖ ≤ M)
    (hR : ∀ ζ, R ≤ ‖ζ - c‖ → σ ζ = 0) (z : ℂ) : Integrable fun ζ => kernel (z - ζ) • σ ζ := by
  have h1 : IntegrableOn kernel (closedBall 0 (R + ‖z - c‖)) :=
    locallyIntegrable_kernel.integrableOn_isCompact (isCompact_closedBall _ _)
  have h2 := ((Measure.measurePreserving_sub_left (volume : Measure ℂ) z).integrableOn_comp_preimage
    (Homeomorph.subLeft z).measurableEmbedding (f := kernel) (s := closedBall 0 (R + ‖z - c‖))).2 h1
  have h3 : IntegrableOn (fun ζ => kernel (z - ζ) • σ ζ)
      ((fun ζ => z - ζ) ⁻¹' closedBall 0 (R + ‖z - c‖)) := by
    refine Integrable.mono' (h2.norm.const_mul M) (h2.aestronglyMeasurable.smul hσ.restrict)
      (Filter.Eventually.of_forall fun ζ => ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM ζ) (norm_nonneg _)
  refine h3.integrable_of_forall_notMem_eq_zero fun ζ hζ => ?_
  rw [hR ζ, smul_zero]
  rw [mem_preimage, mem_closedBall_zero_iff, not_le] at hζ
  have h4 := norm_sub_le (z - c) (ζ - c)
  rw [sub_sub_sub_cancel_right] at h4
  linarith

/-- The integrand of the derivative of the Cauchy transform, with a bound of its integral. -/
theorem integrable_sq_smul (hσ : AEStronglyMeasurable σ) (hκ : ∀ ζ, ‖σ ζ‖ ≤ κ * √‖ζ - z₀‖)
    (hκ0 : 0 ≤ κ) (hS : IsBounded S) (hSm : MeasurableSet S) (hσS : ∀ ζ ∉ S, σ ζ = 0) :
    Integrable (fun ζ => ((z₀ - ζ) ^ 2)⁻¹ • σ ζ) ∧
      ∫ ζ, ‖((z₀ - ζ) ^ 2)⁻¹ • σ ζ‖ ≤ κ * bound S := by
  have hm : AEStronglyMeasurable (fun ζ => ((z₀ - ζ) ^ 2)⁻¹ • σ ζ) :=
    (Measurable.aestronglyMeasurable (by fun_prop)).smul hσ
  have hle (ζ : ℂ) : ‖((z₀ - ζ) ^ 2)⁻¹ • σ ζ‖ ≤ κ * (‖ζ - z₀‖ * √‖ζ - z₀‖)⁻¹ := by
    rw [norm_smul, norm_inv, norm_pow, norm_sub_rev]
    rcases eq_or_ne ζ z₀ with rfl | h
    · simp
    have h0 : 0 < ‖ζ - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
    refine (mul_le_mul_of_nonneg_left (hκ ζ) (by positivity)).trans (le_of_eq ?_)
    have h1 := Real.sq_sqrt h0.le
    have h2 : 0 < √‖ζ - z₀‖ := Real.sqrt_pos.2 h0
    field_simp
    rw [h1, mul_comm]
  have h1 : IntegrableOn (fun ζ : ℂ => (‖ζ - z₀‖ * √‖ζ - z₀‖)⁻¹) (ball z₀ 1) ∧
      ∫ ζ in ball z₀ 1, (‖ζ - z₀‖ * √‖ζ - z₀‖)⁻¹ = ∫ ζ : ℂ in ball 0 1, (‖ζ‖ * √‖ζ‖)⁻¹ := by
    have h2 := measurePreserving_sub_right (volume : Measure ℂ) z₀
    have h3 : MeasurableEmbedding fun ζ : ℂ => ζ - z₀ :=
      (Homeomorph.subRight z₀).measurableEmbedding
    have h4 : (fun ζ : ℂ => ζ - z₀) ⁻¹' ball 0 1 = ball z₀ 1 := by
      ext ζ
      simp [dist_eq_norm]
    rw [← h4]
    exact ⟨(h2.integrableOn_comp_preimage h3).2 (integrableOn_norm_mul_sqrt_inv 1),
      h2.setIntegral_preimage_emb h3 (fun ζ => (‖ζ‖ * √‖ζ‖)⁻¹) (ball 0 1)⟩
  have h2 (ζ : ℂ) : ‖((z₀ - ζ) ^ 2)⁻¹ • σ ζ‖ ≤
      κ * ((ball z₀ 1).indicator (fun ζ => (‖ζ - z₀‖ * √‖ζ - z₀‖)⁻¹) ζ +
        S.indicator (fun _ => 1) ζ) := by
    by_cases h3 : ζ ∈ ball z₀ 1
    · rw [indicator_of_mem h3, mul_add]
      exact (hle ζ).trans (le_add_of_nonneg_right
        (mul_nonneg hκ0 (indicator_nonneg (fun _ _ => zero_le_one) ζ)))
    · rw [indicator_of_notMem h3, zero_add]
      by_cases h4 : ζ ∈ S
      · rw [indicator_of_mem h4, mul_one]
        refine (hle ζ).trans (mul_le_of_le_one_right hκ0 (inv_le_one_of_one_le₀ ?_))
        rw [mem_ball_iff_norm, not_lt] at h3
        exact one_le_mul_of_one_le_of_one_le h3 (Real.one_le_sqrt.2 h3)
      · rw [indicator_of_notMem h4, mul_zero, hσS ζ h4, smul_zero, norm_zero]
  have h3 : Integrable fun ζ => κ * ((ball z₀ 1).indicator
      (fun ζ => (‖ζ - z₀‖ * √‖ζ - z₀‖)⁻¹) ζ + S.indicator (fun _ => (1 : ℝ)) ζ) :=
    ((h1.1.integrable_indicator measurableSet_ball).add
      ((integrable_indicator_iff hSm).2
        (integrableOn_const hS.measure_lt_top.ne))).const_mul κ
  refine ⟨h3.mono' hm (Filter.Eventually.of_forall h2), ?_⟩
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) h3
    (Filter.Eventually.of_forall h2)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_add (h1.1.integrable_indicator measurableSet_ball)
    ((integrable_indicator_iff hSm).2 (integrableOn_const hS.measure_lt_top.ne)),
    integral_indicator measurableSet_ball, integral_indicator hSm, h1.2, bound,
    setIntegral_const, smul_eq_mul, mul_one]

/-- **The Cauchy transform at a zero of order one half.** -/
theorem exists_taylor (hσ : AEStronglyMeasurable σ) (hκ : ∀ ζ, ‖σ ζ‖ ≤ κ * √‖ζ - z₀‖)
    (hκ0 : 0 ≤ κ) (hS : IsBounded S) (hSm : MeasurableSet S) (hσS : ∀ ζ ∉ S, σ ζ = 0) :
    ∃ p : F, ‖p‖ ≤ κ * bound S ∧ ∀ z, ‖transform σ z - transform σ z₀ - (z - z₀) • p‖ ≤
      κ * constant * (‖z - z₀‖ * √‖z - z₀‖) := by
  obtain ⟨h1, h2⟩ := integrable_sq_smul hσ hκ hκ0 hS hSm hσS
  obtain ⟨R, hSR⟩ := hS.subset_ball z₀
  have hR (ζ : ℂ) (hζ : R ≤ ‖ζ - z₀‖) : σ ζ = 0 :=
    hσS ζ fun h => (mem_ball_iff_norm.1 (hSR h)).not_ge hζ
  have hM (ζ : ℂ) : ‖σ ζ‖ ≤ κ * √|R| := by
    by_cases h : R ≤ ‖ζ - z₀‖
    · rw [hR ζ h, norm_zero]
      positivity
    · exact (hκ ζ).trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt ((not_le.1 h).le.trans (le_abs_self R))) hκ0)
  have hk := integrable_kernel_smul hσ hM hR
  have hπ : ‖((2 * π : ℝ) : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  refine ⟨-(((2 * π : ℝ) : ℂ)⁻¹ • ∫ ζ, ((z₀ - ζ) ^ 2)⁻¹ • σ ζ), ?_, fun z => ?_⟩
  · rw [norm_neg, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hπ).trans
      ((norm_integral_le_integral_norm _).trans h2)
  rcases eq_or_ne z z₀ with rfl | hz
  · simp
  have hd : z - z₀ ≠ 0 := sub_ne_zero.2 hz
  have hd0 : 0 < ‖z - z₀‖ := norm_pos_iff.2 hd
  have h3 (c : ℂ) : transform σ z - transform σ z₀ -
      c • -(((2 * π : ℝ) : ℂ)⁻¹ • ∫ ζ, ((z₀ - ζ) ^ 2)⁻¹ • σ ζ) =
      ∫ ζ, (kernel (z - ζ) - kernel (z₀ - ζ) +
        c * (((2 * π : ℝ) : ℂ)⁻¹ * ((z₀ - ζ) ^ 2)⁻¹)) • σ ζ := by
    simp only [add_smul, sub_smul, mul_smul]
    have e1 : Integrable fun ζ => kernel (z - ζ) • σ ζ - kernel (z₀ - ζ) • σ ζ :=
      (hk z).sub (hk z₀)
    have e2 : Integrable fun ζ => c • ((2 * π : ℝ) : ℂ)⁻¹ • ((z₀ - ζ) ^ 2)⁻¹ • σ ζ :=
      (h1.smul _).smul _
    rw [integral_add e1 e2, integral_sub (hk z) (hk z₀), integral_smul, integral_smul, smul_neg,
      sub_neg_eq_add]
    rfl
  have h4 : Integrable fun ζ => κ * (‖z - z₀‖ ^ 2 * weight (z - z₀) (ζ - z₀)) :=
    (((integrable_weight hd).comp_sub_right z₀).const_mul _).const_mul _
  rw [h3]
  refine (norm_integral_le_of_norm_le h4 ?_).trans (le_of_eq ?_)
  · have h5 : ∀ᵐ ζ : ℂ, ζ ∉ ({z, z₀} : Set ℂ) :=
      measure_eq_zero_iff_ae_notMem.1 ((toFinite _).measure_zero _)
    filter_upwards [h5] with ζ hζ
    rw [mem_insert_iff, mem_singleton_iff, not_or] at hζ
    have h6 : z - ζ ≠ 0 := sub_ne_zero.2 (Ne.symm hζ.1)
    have h7 : z₀ - ζ ≠ 0 := sub_ne_zero.2 (Ne.symm hζ.2)
    have h8 : kernel (z - ζ) - kernel (z₀ - ζ) +
        (z - z₀) * (((2 * π : ℝ) : ℂ)⁻¹ * ((z₀ - ζ) ^ 2)⁻¹) =
          ((2 * π : ℝ) : ℂ)⁻¹ * ((z - z₀) ^ 2 * ((z - ζ) * (z₀ - ζ) ^ 2)⁻¹) := by
      rw [kernel, kernel]
      have h9 : ((2 * π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
      field_simp
      ring
    rw [h8, norm_smul, norm_mul]
    have h9 : 0 < ‖ζ - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hζ.2)
    have h10 : 0 < ‖z - ζ‖ := norm_pos_iff.2 h6
    have h11 : 0 < √‖ζ - z₀‖ := Real.sqrt_pos.2 h9
    have h12 := Real.sq_sqrt h9.le
    have h13 : ζ - z₀ - (z - z₀) = -(z - ζ) := by ring
    calc ‖((2 * π : ℝ) : ℂ)⁻¹‖ * ‖(z - z₀) ^ 2 * ((z - ζ) * (z₀ - ζ) ^ 2)⁻¹‖ * ‖σ ζ‖
        ≤ 1 * ‖(z - z₀) ^ 2 * ((z - ζ) * (z₀ - ζ) ^ 2)⁻¹‖ * (κ * √‖ζ - z₀‖) := by
          gcongr
          exact hκ ζ
      _ = κ * (‖z - z₀‖ ^ 2 * weight (z - z₀) (ζ - z₀)) := by
          rw [weight, h13, norm_neg, norm_mul, norm_inv, norm_mul, norm_pow, norm_pow,
            norm_sub_rev z₀ ζ]
          field_simp
          rw [h12, mul_comm]
  · rw [integral_const_mul, integral_const_mul,
      integral_sub_right_eq_self (fun ζ => weight (z - z₀) ζ), integral_weight hd]
    have h5 : 0 < √‖z - z₀‖ := Real.sqrt_pos.2 hd0
    have h6 := Real.sq_sqrt hd0.le
    field_simp
    rw [h6]

end HolderDbar
