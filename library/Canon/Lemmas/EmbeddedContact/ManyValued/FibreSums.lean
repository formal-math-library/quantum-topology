/-
Sums over the fibres of weak limits of thick curves.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.Fibres

/-!
# Sums over the fibres

The fibres of the limit of thick curves over a disc are sums of point masses. So integrals over the
limit are integrals of sums over these points.

## Main results

* `EmbeddedContact.IsFibre.ae_of_ae`: properties of almost all points.
* `EmbeddedContact.IsFibre.integral_sum`: integrals of sums.
-/

open Complex MeasureTheory Metric Set Filter Topology ProbabilityTheory
open scoped ContDiff ENNReal ComplexConjugate

noncomputable section

namespace EmbeddedContact

variable {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K R : ℝ} {N : ℕ} {ε : ℕ → ℝ} {Z : ℕ → Set (ℂ × ℂ)}
  {τ : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {ρ : Measure (ℂ × ℂ)}
  {T : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {κ : Kernel ℂ ℂ} {y : ℂ → Fin N → ℂ}

namespace IsFibre

/-- Almost every fibre consists of points with a property that almost all points have. -/
theorem ae_mem (hκ : IsFibre R ρ T κ y) {P : ℂ × ℂ → Prop}
    (hP : ∀ᵐ p ∂verticalMeasure R ρ T, P p) : ∀ᵐ x, x ∈ ball (0 : ℂ) 2 → ∀ i, P (x, y x i) := by
  rcases N.eq_zero_or_pos with rfl | hN
  · exact .of_forall fun x _ i => i.elim0
  have := hκ.isMarkovKernel
  rw [← hκ.compProd_eq, hκ.fst_eq] at hP
  have h₁ := Measure.ae_ae_of_ae_compProd hP
  have h₂ : ∀ᵐ x ∂volume.restrict (ball 0 2), ∀ᵐ z ∂κ x, P (x, z) :=
    (Measure.absolutelyContinuous_smul (by simpa using hN.ne')).ae_le h₁
  filter_upwards [(ae_restrict_iff' measurableSet_ball).1 h₂, hκ.ae_eq] with x hx hx' hx2 i
  have h₃ : ∀ᵐ z ∂(N : ℝ≥0∞) • κ x, P (x, z) := Measure.ae_smul_measure (hx hx2) _
  rw [hx' hx2, ae_finsetSum_measure_iff] at h₃
  simpa [ae_dirac_eq] using h₃ i (Finset.mem_univ i)

/-- Almost every fibre consists of points with a property that holds where the vertical component is
not zero. -/
theorem ae_of_ae (hκ : IsFibre R ρ T κ y) (hw : IsWeakLimit R τ ρ T) {P : ℂ × ℂ → Prop}
    (hP : ∀ᵐ p ∂ρ, p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R → T p ![(0, 1), (0, I)] ≠ 0 → P p) :
    ∀ᵐ x, x ∈ ball (0 : ℂ) 2 → ∀ i, P (x, y x i) := by
  refine hκ.ae_mem ?_
  have h₁ : StronglyMeasurable fun p => T p ![(0, 1), (0, I)] :=
    (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ
      ![(0, 1), (0, I)]).continuous.comp_stronglyMeasurable hw.stronglyMeasurable
  rw [verticalMeasure, ae_withDensity_iff h₁.measurable.ennreal_ofReal,
    ae_restrict_iff' isOpen_bidisc.measurableSet]
  filter_upwards [hP] with p hp hpU hp0
  exact hp hpU fun h => hp0 (by rw [h, ENNReal.ofReal_zero])

/-- Sums over the fibres are integrals. -/
theorem ae_sum_eq (hκ : IsFibre R ρ T κ y) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : ℂ × ℂ → F) : ∀ᵐ x, x ∈ ball (0 : ℂ) 2 →
      ∑ i, f (x, y x i) = (N : ℝ) • ∫ z, f (x, z) ∂κ x := by
  filter_upwards [hκ.ae_eq] with x hx hx2
  have h₁ : ∫ z, f (x, z) ∂((N : ℝ≥0∞) • κ x) = (N : ℝ) • ∫ z, f (x, z) ∂κ x := by
    simp [integral_smul_measure]
  rw [← h₁, hx hx2, integral_finsetSum_measure fun i _ => integrable_dirac (by simp)]
  simp

/-- Sums over the fibres are measurable. -/
theorem aestronglyMeasurable_sum (hκ : IsFibre R ρ T κ y) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : ℂ × ℂ → F} (hf : StronglyMeasurable f) :
    AEStronglyMeasurable (fun x => ∑ i, f (x, y x i)) (volume.restrict (ball 0 2)) := by
  have := hκ.isMarkovKernel
  refine ((hf.integral_kernel_prod_right' (κ := κ)).const_smul (N : ℝ)).aestronglyMeasurable.congr
    ((ae_restrict_iff' measurableSet_ball).2 ?_)
  filter_upwards [hκ.ae_sum_eq f] with x hx hx2
  exact (hx hx2).symm

/-- Integrals of sums over the fibres. -/
theorem integral_sum (hκ : IsFibre R ρ T κ y) (hw : IsWeakLimit R τ ρ T)
    (h : IsThickSequence J K R N ε Z τ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : ℂ × ℂ → F} (hf : StronglyMeasurable f)
    (hi : IntegrableOn (fun p => T p ![(0, 1), (0, I)] • f p) (ball 0 2 ×ˢ ball 0 R) ρ) :
    IntegrableOn (fun x => ∑ i, f (x, y x i)) (ball 0 2) ∧
      ∫ x in ball 0 2, ∑ i, f (x, y x i) =
        ∫ p in ball 0 2 ×ˢ ball 0 R, T p ![(0, 1), (0, I)] • f p ∂ρ := by
  have := hκ.isMarkovKernel
  have hUm : MeasurableSet (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R) :=
    isOpen_bidisc.measurableSet
  have h₁ : Integrable f (verticalMeasure R ρ T) := by
    rw [verticalMeasure, integrable_withDensity_iff_integrable_smul₀'
      (hw.integrable_apply _ _).integrableOn.1.aemeasurable.ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine hi.congr ((ae_restrict_iff' hUm).2 ?_)
    filter_upwards [hw.ae_nonneg_vertical h] with p hp hpU
    rw [ENNReal.toReal_ofReal (hp hpU)]
  have h₂ := h₁
  rw [← hκ.compProd_eq, hκ.fst_eq] at h₂
  have h₃ := ((Measure.integrable_compProd_iff h₂.1).1 h₂).2
  have h₄ : Integrable (fun x => (N : ℝ) • ∫ z, f (x, z) ∂κ x) (volume.restrict (ball 0 2)) := by
    rcases N.eq_zero_or_pos with rfl | hN
    · simp
    · rw [integrable_smul_measure (by simpa using hN.ne') (by simp)] at h₃
      exact (h₃.mono' hf.integral_kernel_prod_right'.aestronglyMeasurable
        (.of_forall fun x => norm_integral_le_integral_norm _)).smul (N : ℝ)
  have h₅ : (fun x => (N : ℝ) • ∫ z, f (x, z) ∂κ x) =ᵐ[volume.restrict (ball 0 2)]
      fun x => ∑ i, f (x, y x i) := (ae_restrict_iff' measurableSet_ball).2 (by
    filter_upwards [hκ.ae_sum_eq f] with x hx hx2 using (hx hx2).symm)
  refine ⟨h₄.congr h₅, ?_⟩
  rw [← integral_congr_ae h₅, integral_smul, ← hw.integral_verticalMeasure h, ← hκ.compProd_eq,
    hκ.fst_eq, Measure.integral_compProd h₂, integral_smul_measure, ENNReal.toReal_natCast]

end IsFibre

end EmbeddedContact
