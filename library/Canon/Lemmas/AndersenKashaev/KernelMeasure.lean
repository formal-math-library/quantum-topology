import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The measure on the kernel of a surjective linear map of coordinate spaces

For a surjective linear map `ℓ : ℝ^ι → ℝ^κ` there is exactly one Haar measure on the kernel whose
product with Lebesgue measure, transported by a linear section of `ℓ`, is Lebesgue measure; it
does not depend on the section.
-/

open MeasureTheory MeasureTheory.Measure

noncomputable section

namespace AndersenKashaev

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A linear section splits the space into the kernel and the target. -/
def splitEquiv (ℓ : (ι → ℝ) →ₗ[ℝ] κ → ℝ) (s : (κ → ℝ) →ₗ[ℝ] ι → ℝ) (hs : ℓ ∘ₗ s = LinearMap.id) :
    (LinearMap.ker ℓ × (κ → ℝ)) ≃L[ℝ] (ι → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (p.1 : ι → ℝ) + s p.2
      map_add' := fun p q => by
        rw [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add]
        exact add_add_add_comm _ _ _ _
      map_smul' := fun r p => by simp
      invFun := fun v =>
        (⟨v - s (ℓ v), by simp [show ∀ w, ℓ (s w) = w from LinearMap.congr_fun hs]⟩,
        ℓ v)
      left_inv := fun p => by
        have h1 : ℓ ((p.1 : ι → ℝ) + s p.2) = p.2 := by
          rw [map_add, LinearMap.mem_ker.1 p.1.2, zero_add]
          exact LinearMap.congr_fun hs p.2
        refine Prod.ext (Subtype.ext ?_) h1
        simp [h1]
      right_inv := fun v => by simp }

/-- The splitting adds the section to the kernel. -/
theorem splitEquiv_apply (ℓ : (ι → ℝ) →ₗ[ℝ] κ → ℝ) (s : (κ → ℝ) →ₗ[ℝ] ι → ℝ)
    (hs : ℓ ∘ₗ s = LinearMap.id) (p : LinearMap.ker ℓ × (κ → ℝ)) :
    splitEquiv ℓ s hs p = (p.1 : ι → ℝ) + s p.2 :=
  rfl

/-- The transported product measure does not depend on the section. -/
theorem map_splitEquiv_eq (ℓ : (ι → ℝ) →ₗ[ℝ] κ → ℝ) {s s' : (κ → ℝ) →ₗ[ℝ] ι → ℝ}
    (hs : ℓ ∘ₗ s = LinearMap.id) (hs' : ℓ ∘ₗ s' = LinearMap.id) (μ : Measure (LinearMap.ker ℓ))
    [SFinite μ] [μ.IsAddRightInvariant] :
    (μ.prod volume).map (splitEquiv ℓ s hs) = (μ.prod volume).map (splitEquiv ℓ s' hs') := by
  set T : (κ → ℝ) →ₗ[ℝ] LinearMap.ker ℓ := (s - s').codRestrict _ fun w => by
    simp [show ∀ w, ℓ (s w) = w from LinearMap.congr_fun hs,
      show ∀ w, ℓ (s' w) = w from LinearMap.congr_fun hs']
  have hT : Continuous T := T.continuous_of_finiteDimensional
  have hshear : MeasurePreserving (fun p : LinearMap.ker ℓ × (κ → ℝ) => (p.1 + T p.2, p.2))
      (μ.prod volume) (μ.prod volume) :=
    measurePreserving_swap.comp
      (((MeasurePreserving.id volume).skew_product (g := fun w k => k + T w)
        (measurable_snd.add (hT.measurable.comp measurable_fst))
        (ae_of_all _ fun w => (measurePreserving_add_right μ (T w)).map_eq)).comp
          measurePreserving_swap)
  conv_rhs => rw [← hshear.map_eq]
  rw [Measure.map_map (splitEquiv ℓ s' hs').continuous.measurable hshear.measurable]
  congr 1
  funext p
  simp [T, splitEquiv_apply, add_assoc]

/-- There is exactly one Haar measure on the kernel that splits Lebesgue measure. -/
theorem existsUnique_kernelMeasure (ℓ : (ι → ℝ) →ₗ[ℝ] κ → ℝ) (hℓ : Function.Surjective ℓ) :
    ∃! μ : Measure (LinearMap.ker ℓ), μ.IsAddHaarMeasure ∧
      ∀ s : (κ → ℝ) →ₗ[ℝ] (ι → ℝ), ℓ ∘ₗ s = LinearMap.id →
        (μ.prod volume).map (fun p => (p.1 : ι → ℝ) + s p.2) = volume := by
  obtain ⟨s₀, hs₀⟩ := LinearMap.exists_rightInverse_of_surjective ℓ (LinearMap.range_eq_top.2 hℓ)
  set e := splitEquiv ℓ s₀ hs₀
  set m : Measure (LinearMap.ker ℓ) := addHaar
  have hm : ((m.prod volume).map e).IsAddHaarMeasure :=
    e.toContinuousAddEquiv.isAddHaarMeasure_map _
  set c : NNReal := addHaarScalarFactor ((m.prod volume).map e) (volume : Measure (ι → ℝ))
  have hc : c ≠ 0 := (addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'
  have hmc : (m.prod volume).map e = (c : ENNReal) • volume :=
    isAddLeftInvariant_eq_smul _ _
  refine ⟨((c⁻¹ : NNReal) : ENNReal) • m, ?_, fun μ hμ => ?_⟩
  · have hH : (((c⁻¹ : NNReal) : ENNReal) • m).IsAddHaarMeasure :=
      IsAddHaarMeasure.smul m (by simpa using hc) ENNReal.coe_ne_top
    refine ⟨hH, fun s hs => ?_⟩
    refine (map_splitEquiv_eq ℓ hs hs₀ (((c⁻¹ : NNReal) : ENNReal) • m)).trans ?_
    rw [prod_smul_left, Measure.map_smul, hmc, smul_smul, ← ENNReal.coe_mul, inv_mul_cancel₀ hc,
      ENNReal.coe_one, one_smul]
  · obtain ⟨hH, hs⟩ := hμ
    have h1 : (μ.prod volume).map e = volume := hs s₀ hs₀
    set K : TopologicalSpace.PositiveCompacts (κ → ℝ) := Classical.arbitrary _
    have hK0 : volume (K : Set (κ → ℝ)) ≠ 0 :=
      (measure_pos_of_nonempty_interior _ K.interior_nonempty).ne'
    have hKt : volume (K : Set (κ → ℝ)) ≠ ⊤ := K.isCompact.measure_ne_top
    have h2 : μ.prod (volume : Measure (κ → ℝ)) = (((c⁻¹ : NNReal) : ENNReal) • m).prod volume := by
      refine e.toHomeomorph.toMeasurableEquiv.map_measurableEquiv_injective ?_
      refine h1.trans ?_
      rw [prod_smul_left, Measure.map_smul]
      change volume = ((c⁻¹ : NNReal) : ENNReal) • (m.prod volume).map e
      rw [hmc, smul_smul, ← ENNReal.coe_mul, inv_mul_cancel₀ hc, ENNReal.coe_one, one_smul]
    ext A hA
    have h3 := congrArg (fun ν : Measure _ => ν (A ×ˢ (K : Set (κ → ℝ)))) h2
    simp only [prod_prod] at h3
    exact (ENNReal.mul_left_inj hK0 hKt).1 h3

end AndersenKashaev
