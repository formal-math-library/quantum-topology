import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.Strip
import Canon.NumberTheory.ModularForms.HeckeAlgebra.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.ModularForms.Bounds

/-!
# The Petersson product as an integral over the upper half plane

Let `Γ` be a subgroup of finite index in `SL(2, ℤ)`.  The translates of the standard fundamental
domain by representatives of `SL(2, ℤ) / Γ` give a function `weight Γ` on the upper half plane whose
translates by `Γ` have the sum `2` almost everywhere.

## Main results

* `ComplementaryLemmas.Unfolding.hasSum_weight`
* `ComplementaryLemmas.Unfolding.hasSum_integral_weight`
* `ComplementaryLemmas.Unfolding.peterssonProduct_eq_integral`
-/

open MeasureTheory Set ComplementaryLemmas.Haberland
open UpperHalfPlane hiding I
open Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm NNReal ENNReal

noncomputable section

namespace ComplementaryLemmas.Unfolding

/-- The modular group is countable. -/
theorem countable_specialLinearGroup : Countable SL(2, ℤ) :=
  Function.Injective.countable (β := Fin 2 → Fin 2 → ℤ) (f := fun σ i j ↦ σ i j) fun _ _ h ↦
    Subtype.ext h

attribute [local instance] countable_specialLinearGroup

/-- The volume of a part of the fundamental domain in coordinates. -/
theorem volume_eq_lintegral_arcPoint (s : Set ℍ) : volume s =
    ∫⁻ p in (fun p : ℝ × ℝ ↦ arcPoint p.1 p.2) ⁻¹' (UpperHalfPlane.coe '' s),
      ((1 / ‖(arcPoint p.1 p.2).im‖₊) ^ 2 : ℝ≥0) := by
  rw [volume_eq_lintegral, ← measurePreserving_arcPoint.setLIntegral_comp_preimage_emb
    measurableEmbedding_arcPoint]

/-- The boundary of the standard fundamental domain is a null set. -/
theorem ae_mem_fdo : ∀ᵐ τ : ℍ, τ ∈ ModularGroup.fd → τ ∈ ModularGroup.fdo := by
  have h0 (c : ℝ) : volume {p : ℝ × ℝ | p.1 = c} = 0 := by
    have h1 : {p : ℝ × ℝ | p.1 = c} = {c} ×ˢ univ := by ext; simp
    rw [h1, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have h1 : volume {p : ℝ × ℝ | p.2 = 0} = 0 := by
    have h1 : {p : ℝ × ℝ | p.2 = 0} = univ ×ˢ {0} := by ext; simp
    rw [h1, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  rw [ae_iff, volume_eq_lintegral_arcPoint]
  refine setLIntegral_measure_zero _ _ (measure_mono_null ?_
    (measure_union_null (measure_union_null (h0 (1 / 2)) (h0 (-(1 / 2)))) h1))
  rintro p ⟨τ, hτ, hp⟩
  obtain ⟨hτ, hτ'⟩ := Classical.not_imp.1 hτ
  have hp' : p ∈ Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ici (0 : ℝ) := by
    rw [← arcPoint_preimage_fd]
    exact ⟨τ, hτ, hp⟩
  have hre : τ.re = p.1 := by rw [← coe_re, hp, arcPoint_re]
  rcases eq_or_ne |p.1| (1 / 2) with h2 | h2
  · exact Or.inl (eq_or_eq_neg_of_abs_eq h2)
  refine Or.inr (le_antisymm (not_lt.1 fun h3 ↦ hτ' ⟨?_, ?_⟩) hp'.2)
  · have h4 : √(1 - p.1 ^ 2) ^ 2 = 1 - p.1 ^ 2 := Real.sq_sqrt (by nlinarith [hp'.1.1, hp'.1.2])
    rw [hp, Complex.normSq_apply, arcPoint_re, arcPoint_im]
    nlinarith [half_le_sqrt hp'.1]
  · rw [hre]
    exact (abs_le.2 hp'.1).lt_of_ne h2

/-- The standard fundamental domain has finite volume. -/
theorem volume_fd_lt_top : volume ModularGroup.fd < ∞ := by
  rw [volume_eq_lintegral_arcPoint, arcPoint_preimage_fd]
  have h : IntegrableOn (fun p : ℝ × ℝ ↦ 4 * (1 + p.2 ^ 2)⁻¹)
      (Icc (-(1 / 2)) (1 / 2) ×ˢ Ici 0) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Integrable.mul_prod (f := fun _ ↦ 4) (g := fun t ↦ (1 + t ^ 2)⁻¹) (integrable_const _)
      integrable_inv_one_add_sq.restrict
  refine (setLIntegral_mono' (measurableSet_Icc.prod measurableSet_Ici) fun p hp ↦ ?_).trans_lt
    h.lintegral_lt_top
  obtain ⟨hx, ht⟩ := hp
  have h1 := half_add_le_arcPoint_im hx p.2
  have ht : 0 ≤ p.2 := ht
  have hi : 0 < (arcPoint p.1 p.2).im := by linarith
  rw [ENNReal.ofReal, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
  push_cast
  rw [Real.norm_of_nonneg hi.le, one_div, inv_pow, ← div_eq_mul_inv, inv_le_comm₀ (by positivity)
    (by positivity), inv_div]
  nlinarith

/-- Almost every point has exactly two translates in the standard fundamental domain, by a matrix
and its negative. -/
theorem hasSum_indicator_fd : ∀ᵐ τ : ℍ, HasSum
    (fun σ : SL(2, ℤ) ↦ ModularGroup.fd.indicator (1 : ℍ → ℝ) (σ • τ)) 2 := by
  have h : ∀ᵐ τ : ℍ, ∀ σ : SL(2, ℤ), σ • τ ∈ ModularGroup.fd → σ • τ ∈ ModularGroup.fdo :=
    ae_all_iff.2 fun σ ↦ (measurePreserving_smul (mapGL ℝ σ) volume).quasiMeasurePreserving.ae
      ae_mem_fdo
  filter_upwards [h] with τ h
  obtain ⟨σ, hσ⟩ := ModularGroup.exists_smul_mem_fd τ
  have hne : σ ≠ -σ := fun h0 ↦ by
    have h1 := congrArg (fun s : SL(2, ℤ) ↦ s 0 0) h0
    have h2 := congrArg (fun s : SL(2, ℤ) ↦ s 0 1) h0
    have h3 := σ.det_coe
    rw [Matrix.det_fin_two] at h3
    simp only [coe_neg, Matrix.neg_apply] at h1 h2
    have h1' : σ 0 0 = 0 := by omega
    have h2' : σ 0 1 = 0 := by omega
    simp [h1', h2'] at h3
  have h2 : (2 : ℝ) = ∑ s ∈ {σ, -σ}, ModularGroup.fd.indicator (1 : ℍ → ℝ) (s • τ) := by
    rw [Finset.sum_pair hne, ModularGroup.SL_neg_smul, indicator_of_mem hσ, Pi.one_apply]
    norm_num
  rw [h2]
  refine hasSum_sum_of_ne_finset_zero fun s hs ↦ indicator_of_notMem (fun hs' ↦ hs ?_) _
  have h3 : (s * σ⁻¹) • σ • τ ∈ ModularGroup.fd := by rwa [smul_smul, inv_mul_cancel_right]
  rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fd (h σ hσ) h3 with h4 | h4
  · simp [mul_inv_eq_one.1 h4]
  · simp [mul_inv_eq_iff_eq_mul.1 h4]

variable (Γ : Subgroup SL(2, ℤ)) [Finite (SL(2, ℤ) ⧸ Γ)]

/-- The number of the representatives of `SL(2, ℤ) / Γ` that carry a point to the standard
fundamental domain. -/
def weight (τ : ℍ) : ℝ :=
  ∑ᶠ q : SL(2, ℤ) ⧸ Γ, ModularGroup.fd.indicator (1 : ℍ → ℝ) (q.out • τ)

/-- The weight is a measurable function. -/
theorem measurable_weight : Measurable (weight Γ) := by
  let := Fintype.ofFinite (SL(2, ℤ) ⧸ Γ)
  have h : weight Γ = fun τ ↦ ∑ q : SL(2, ℤ) ⧸ Γ,
      ModularGroup.fd.indicator (1 : ℍ → ℝ) (mapGL ℝ q.out • τ) :=
    funext fun τ ↦ finsum_eq_sum_of_fintype _
  rw [h]
  exact Finset.measurable_fun_sum _ fun q _ ↦
    (measurable_one.indicator ModularGroup.isClosed_fd.measurableSet).comp
      (continuous_const_smul _).measurable

omit [Finite (SL(2, ℤ) ⧸ Γ)] in
/-- The weight is not negative. -/
theorem weight_nonneg (τ : ℍ) : 0 ≤ weight Γ τ :=
  finsum_nonneg fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _

/-- The weight is integrable. -/
theorem integrable_weight : Integrable (weight Γ) := by
  let := Fintype.ofFinite (SL(2, ℤ) ⧸ Γ)
  have h : weight Γ = fun τ ↦ ∑ q : SL(2, ℤ) ⧸ Γ,
      ModularGroup.fd.indicator (1 : ℍ → ℝ) (mapGL ℝ q.out • τ) :=
    funext fun τ ↦ finsum_eq_sum_of_fintype _
  rw [h]
  have h1 : Integrable (ModularGroup.fd.indicator (1 : ℍ → ℝ)) :=
    (integrable_indicator_iff ModularGroup.isClosed_fd.measurableSet).2
      (integrableOn_const (C := (1 : ℝ)) volume_fd_lt_top.ne)
  have h2 (σ : GL (Fin 2) ℝ) :
      Integrable fun τ : ℍ ↦ ModularGroup.fd.indicator (1 : ℍ → ℝ) (σ • τ) := by
    have h3 := measurePreserving_smul σ (volume : Measure ℍ)
    have h4 := h3.integrable_comp_of_integrable h1
    exact h4
  exact integrable_finsetSum _ fun q _ ↦ h2 _

/-- **The translates of the weight** by `Γ` have the sum `2` almost everywhere. -/
theorem hasSum_weight : ∀ᵐ τ : ℍ, HasSum (fun γ : Γ ↦ weight Γ ((γ : SL(2, ℤ)) • τ)) 2 := by
  let := Fintype.ofFinite (SL(2, ℤ) ⧸ Γ)
  filter_upwards [hasSum_indicator_fd] with τ h
  let e : Γ × (SL(2, ℤ) ⧸ Γ) ≃ SL(2, ℤ) := Equiv.ofBijective (fun x ↦ x.2.out * x.1) (by
    refine ⟨fun x y hxy ↦ ?_, fun σ ↦ ?_⟩
    · have h1 : x.2 = y.2 := by
        rw [← x.2.out_eq, ← y.2.out_eq]
        exact (QuotientGroup.mk_mul_of_mem _ x.1.2).symm.trans
          ((congrArg QuotientGroup.mk hxy).trans (QuotientGroup.mk_mul_of_mem _ y.1.2))
      refine Prod.ext (Subtype.ext ?_) h1
      dsimp only at hxy
      rwa [h1, mul_right_inj] at hxy
    · have h1 : (QuotientGroup.mk σ : SL(2, ℤ) ⧸ Γ).out⁻¹ * σ ∈ Γ :=
        QuotientGroup.eq.1 (Quotient.out_eq _)
      exact ⟨(⟨_, h1⟩, QuotientGroup.mk σ), mul_inv_cancel_left _ _⟩)
  refine (e.hasSum_iff.2 h).prod_fiberwise fun γ ↦ ?_
  rw [weight, finsum_eq_sum_of_fintype]
  simp_rw [smul_smul]
  exact hasSum_fintype _

/-- **Unfolding**: the integrals of an integrable function against the translates of the weight have
the sum twice its integral. -/
theorem hasSum_integral_weight {φ : ℍ → ℂ} (hφ : Integrable φ) :
    HasSum (fun γ : Γ ↦ ∫ τ, (weight Γ ((γ : SL(2, ℤ)) • τ) : ℂ) * φ τ) (2 * ∫ τ, φ τ) := by
  have hm (γ : Γ) : Measurable fun τ : ℍ ↦ weight Γ ((γ : SL(2, ℤ)) • τ) :=
    (measurable_weight Γ).comp (continuous_const_smul (mapGL ℝ (γ : SL(2, ℤ)))).measurable
  rw [← integral_const_mul]
  refine hasSum_integral_of_dominated_convergence
    (fun γ τ ↦ weight Γ ((γ : SL(2, ℤ)) • τ) * ‖φ τ‖) (fun γ ↦ ?_) (fun γ ↦ ae_of_all _ fun τ ↦ ?_)
    ?_ ?_ ?_
  · exact (Complex.measurable_ofReal.comp (hm γ)).aestronglyMeasurable.mul hφ.aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg Γ _)]
  · filter_upwards [hasSum_weight Γ] with τ h using (h.mul_right _).summable
  · refine (hφ.norm.const_mul 2).congr ?_
    filter_upwards [hasSum_weight Γ] with τ h using (h.mul_right _).tsum_eq.symm
  · filter_upwards [hasSum_weight Γ] with τ h
    exact (Complex.hasSum_ofReal.2 h).mul_right _

variable {Γ}

/-- The integral over the standard fundamental domain of the sum over `SL(2, ℤ) / Γ`, as an integral
over the upper half plane. -/
theorem setIntegral_fd_finsum {h : ℍ → ℂ} (hm : Continuous h) {C : ℝ} (hC : ∀ τ, ‖h τ‖ ≤ C) :
    ∫ τ in ModularGroup.fd, ∑ᶠ q : SL(2, ℤ) ⧸ Γ, h (q.out⁻¹ • τ) = ∫ τ, (weight Γ τ : ℂ) * h τ := by
  let := Fintype.ofFinite (SL(2, ℤ) ⧸ Γ)
  have hfd : MeasurableSet ModularGroup.fd := ModularGroup.isClosed_fd.measurableSet
  have hi (σ : SL(2, ℤ)) : IntegrableOn (fun τ : ℍ ↦ h (σ • τ)) ModularGroup.fd :=
    Measure.integrableOn_of_bounded volume_fd_lt_top.ne
      (hm.comp (continuous_const_smul (mapGL ℝ σ))).aestronglyMeasurable (ae_of_all _ fun _ ↦ hC _)
  have h1 (σ : SL(2, ℤ)) : (fun τ : ℍ ↦ ModularGroup.fd.indicator (1 : ℍ → ℂ) (σ • τ) * h τ) =
      ModularGroup.fd.indicator (fun τ ↦ h (σ⁻¹ • τ)) ∘ fun τ ↦ mapGL ℝ σ • τ := by
    ext τ
    by_cases hτ : σ • τ ∈ ModularGroup.fd
    · rw [indicator_of_mem hτ, Function.comp_apply, indicator_of_mem (by exact hτ), Pi.one_apply,
        one_mul]
      exact congrArg h (inv_smul_smul σ τ).symm
    · rw [indicator_of_notMem hτ, Function.comp_apply, indicator_of_notMem (by exact hτ), zero_mul]
  have h2 (σ : SL(2, ℤ)) := measurePreserving_smul (mapGL ℝ σ) (volume : Measure ℍ)
  have h3 (σ : SL(2, ℤ)) :
      Integrable fun τ : ℍ ↦ ModularGroup.fd.indicator (1 : ℍ → ℂ) (σ • τ) * h τ := by
    have h4 := (h2 σ).integrable_comp_of_integrable ((hi σ⁻¹).integrable_indicator hfd)
    rwa [← h1] at h4
  have h5 (σ : SL(2, ℤ)) : ∫ τ in ModularGroup.fd, h (σ⁻¹ • τ) =
      ∫ τ, ModularGroup.fd.indicator (1 : ℍ → ℂ) (σ • τ) * h τ := by
    rw [← integral_indicator hfd, h1]
    exact (integral_smul_eq_self _).symm
  simp_rw [finsum_eq_sum_of_fintype]
  refine ((integral_finsetSum _ fun q _ ↦ hi _).trans (Finset.sum_congr rfl fun q _ ↦ h5 _)).trans
    ((integral_finsetSum _ fun q _ ↦ h3 _).symm.trans (integral_congr_ae (ae_of_all _ fun τ ↦ ?_)))
  simp only [weight, finsum_eq_sum_of_fintype, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hτ : q.out • τ ∈ ModularGroup.fd
  · rw [indicator_of_mem hτ, indicator_of_mem hτ, Pi.one_apply, Pi.one_apply, Complex.ofReal_one]
  · rw [indicator_of_notMem hτ, indicator_of_notMem hτ, Complex.ofReal_zero]

/-- **The Petersson product** as an integral over the upper half plane. -/
theorem peterssonProduct_eq_integral {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] [Γ.HasDetOne]
    {k : ℤ} (f g : CuspForm Γ k) : CuspForm.peterssonProduct Γ k f g =
      ∫ τ, (weight (Γ.comap (mapGL ℝ)) τ : ℂ) * petersson k g f τ := by
  obtain ⟨C, hC⟩ := CuspFormClass.petersson_bounded_left k Γ g f
  exact setIntegral_fd_finsum (by fun_prop) hC

end ComplementaryLemmas.Unfolding
