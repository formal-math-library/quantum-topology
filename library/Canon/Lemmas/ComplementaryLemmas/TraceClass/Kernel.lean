/-
Integral operators with square-integrable kernels.
-/
import Canon.Lemmas.ComplementaryLemmas.TraceClass.HilbertSchmidt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integral operators

The integral operator of a square-integrable kernel is Hilbert–Schmidt, and its Hilbert–Schmidt norm
is the `L²` norm of the kernel.

## Main statements

* `ComplementaryLemmas.TraceClass.exists_integralOperator`.
* `ComplementaryLemmas.TraceClass.isHilbertSchmidt_of_kernel`.
* `ComplementaryLemmas.TraceClass.sqrt_tsum_eq_eLpNorm_kernel`.
-/

open scoped InnerProductSpace ENNReal ComplexConjugate
open MeasureTheory

namespace ComplementaryLemmas.TraceClass

open ContinuousLinearMap

variable {𝕜 X Y : Type*} [RCLike 𝕜] [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
  {ν : Measure Y} [SFinite ν] {K : X × Y → 𝕜}

/-- An orthonormal family in a separable space is countable. -/
theorem countable_of_orthonormal {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [TopologicalSpace.SeparableSpace E] {v : ι → E} (hv : Orthonormal 𝕜 v) : Countable ι := by
  rw [← Set.countable_univ_iff]
  refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun i => Metric.ball (v i) 2⁻¹) ?_
    (fun i _ => Metric.isOpen_ball) fun i _ => ⟨v i, by simp⟩
  intro i _ j _ hij
  refine Metric.ball_disjoint_ball ?_
  have h : ‖v i - v j‖ ^ 2 = 2 := by
    rw [norm_sub_sq (𝕜 := 𝕜), hv.1, hv.1, hv.2 hij]
    norm_num
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (v i - v j)]

/-- The square of the `L²` norm. -/
theorem eLpNorm_two_sq {E : Type*} [NormedAddCommGroup E] (f : X → E) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) two_ne_zero
  simpa using this

/-- Almost every section of a square-integrable kernel is square-integrable. -/
theorem ae_memLp_section (hK : MemLp K 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => K (x, y)) 2 ν := by
  have h2 : eLpNorm K 2 (μ.prod ν) ^ 2 ≠ ∞ := ENNReal.pow_ne_top hK.2.ne
  rw [eLpNorm_two_sq, lintegral_prod _ (hK.1.enorm.pow_const 2)] at h2
  filter_upwards [hK.1.prodMk_left,
    ae_lt_top' (hK.1.enorm.pow_const 2).lintegral_prod_right' h2] with x hx h
  refine ⟨hx, ?_⟩
  rw [← eLpNorm_two_sq] at h
  exact (ENNReal.pow_lt_top_iff.1 h).resolve_right two_ne_zero

/-- The integral against almost every section of a square-integrable kernel is an inner product. -/
theorem ae_exists_inner_eq_integral (hK : MemLp K 2 (μ.prod ν)) : ∀ᵐ x ∂μ, ∃ k : Lp 𝕜 2 ν,
    ‖k‖ₑ ^ 2 = ∫⁻ y, ‖K (x, y)‖ₑ ^ 2 ∂ν ∧
      ∀ f : Lp 𝕜 2 ν, ∫ y, K (x, y) * f y ∂ν = ⟪k, f⟫_𝕜 := by
  filter_upwards [ae_memLp_section hK] with x hx
  refine ⟨hx.star.toLp _, ?_, fun f => ?_⟩
  · rw [Lp.enorm_toLp, eLpNorm_two_sq]
    simp
  · rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hx.star.coeFn_toLp] with y hy
    rw [hy]
    simp [mul_comm]

/-- **The integral operator of a square-integrable kernel.** -/
theorem exists_integralOperator (hK : MemLp K 2 (μ.prod ν)) :
    ∃ T : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ, ∀ f, T f =ᵐ[μ] fun x => ∫ y, K (x, y) * f y ∂ν := by
  have hb : ∀ f : Lp 𝕜 2 ν, eLpNorm (fun x => ∫ y, K (x, y) * f y ∂ν) 2 μ ≤
      eLpNorm K 2 (μ.prod ν) * ‖f‖ₑ := fun f => by
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    rw [mul_pow, eLpNorm_two_sq, eLpNorm_two_sq, lintegral_prod _ (hK.1.enorm.pow_const 2),
      ← lintegral_mul_const' _ _ (by simp)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_exists_inner_eq_integral hK] with x ⟨k, hk, h⟩
    rw [h, ← hk, ← mul_pow]
    gcongr
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm k f)
  have hm : ∀ f : Lp 𝕜 2 ν, MemLp (fun x => ∫ y, K (x, y) * f y ∂ν) 2 μ := fun f =>
    ⟨(hK.1.mul (Lp.aestronglyMeasurable f).comp_snd).integral_prod_right',
      (hb f).trans_lt (ENNReal.mul_lt_top hK.2 (by simp))⟩
  let A : Lp 𝕜 2 ν →ₗ[𝕜] Lp 𝕜 2 μ :=
    { toFun f := (hm f).toLp
      map_add' f g := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_exists_inner_eq_integral hK] with x ⟨k, _, h⟩
        simp only [h, Pi.add_apply, inner_add_right]
      map_smul' c f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_exists_inner_eq_integral hK] with x ⟨k, _, h⟩
        simp only [h, Pi.smul_apply, inner_smul_right, smul_eq_mul] }
  refine ⟨A.mkContinuous (eLpNorm K 2 (μ.prod ν)).toReal fun f => ?_, fun f => (hm f).coeFn_toLp⟩
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hK.2.ne (by simp)) (hb f)
  rw [ENNReal.toReal_mul, toReal_enorm] at h
  exact (Lp.norm_toLp _ (hm f)).trans_le h

variable {ι : Type*} [TopologicalSpace.SeparableSpace (Lp 𝕜 2 ν)] (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 ν))
  (hK : MemLp K 2 (μ.prod ν)) {T : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ}
  (hT : ∀ f, T f =ᵐ[μ] fun x => ∫ y, K (x, y) * f y ∂ν)
include hK hT

/-- The Hilbert–Schmidt sum of an integral operator is the integral of the square of the absolute
value of the kernel. -/
theorem tsum_enorm_sq_eq_lintegral_kernel :
    ∑' i, ‖T (b i)‖ₑ ^ 2 = ∫⁻ p, ‖K p‖ₑ ^ 2 ∂μ.prod ν := by
  have := countable_of_orthonormal b.orthonormal
  have h1 : ∀ i, ‖T (b i)‖ₑ ^ 2 = ∫⁻ x, ‖T (b i) x‖ₑ ^ 2 ∂μ := fun i => by
    rw [Lp.enorm_def, eLpNorm_two_sq]
  simp_rw [h1]
  rw [← lintegral_tsum fun i => (Lp.aestronglyMeasurable _).enorm.pow_const 2,
    lintegral_prod _ (hK.1.enorm.pow_const 2)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_exists_inner_eq_integral hK, ae_all_iff.2 fun i => hT (b i)]
    with x ⟨k, hk, h⟩ hx
  simp only [hx, h]
  rw [← hk, ← tsum_enorm_inner_sq b]
  refine tsum_congr fun i => ?_
  rw [← inner_conj_symm]
  simp only [← ofReal_norm, RCLike.norm_conj]

/-- **The integral operator of a square-integrable kernel is Hilbert–Schmidt.** -/
theorem isHilbertSchmidt_of_kernel : IsHilbertSchmidt T := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 ν)
  rw [isHilbertSchmidt_iff_summable b, summable_norm_sq_iff,
    tsum_enorm_sq_eq_lintegral_kernel b hK hT, ← eLpNorm_two_sq]
  exact ENNReal.pow_ne_top hK.2.ne

/-- **The Hilbert–Schmidt norm of an integral operator is the `L²` norm of the kernel.** -/
theorem sqrt_tsum_eq_eLpNorm_kernel :
    √(∑' i, ‖T (b i)‖ ^ 2) = (eLpNorm K 2 (μ.prod ν)).toReal := by
  have h := tsum_enorm_sq_eq_lintegral_kernel b hK hT
  rw [← eLpNorm_two_sq, tsum_enorm_sq_eq_ofReal
    ((isHilbertSchmidt_iff_summable b).1 (isHilbertSchmidt_of_kernel hK hT))] at h
  rw [← Real.sqrt_sq ENNReal.toReal_nonneg, ← ENNReal.toReal_pow, ← h,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ => by positivity)]

end ComplementaryLemmas.TraceClass
