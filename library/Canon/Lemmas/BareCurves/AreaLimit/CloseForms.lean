/-
The areas of a map for two symplectic forms that are close to each other.
-/
import Canon.Lemmas.BareCurves.AreaMeasure

/-!
# The areas of a map for two symplectic forms

* `BareCurves.isTameMap_zero`: maps whose area is not negative are tame for constant coordinates.
* `BareCurves.abs_integral_sub_le_of_areaDensity`: close forms have close area measures.
-/

open Manifold MeasureTheory Module Set SkeinCount
open FurtherProofs.OoguriVafa (exists_measure_integral_eq integral_const_smul integral_le_integral
  partialDeriv)
open scoped ContDiff NNReal

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ σ' : SymplecticForm 𝓘(ℝ, E) X} {L : Set X}
  {v : BareMap L}

/-- The energy of a constant function is zero. -/
theorem isTameMap_zero (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun) (h : ∀ p, 0 ≤ areaDensity σ v p) :
    IsTameMap σ v (fun _ => (0 : ℝ)) 0 := by
  refine ⟨hv, h, fun p => ?_⟩
  have h1 : ∀ j, partialDeriv ((fun _ => (0 : ℝ)) ∘ v.toFun) j p = 0 := fun j =>
    DFunLike.congr_fun (mfderiv_const (I := 𝓡∂ 2) (c := (0 : ℝ))) _
  rw [h1, h1]
  simp

/-- **Close forms have close area measures.** -/
theorem abs_integral_sub_le_of_areaDensity (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun)
    {μ μ' : Measure v.carrier} (hμ : IsAreaMeasure v σ μ) (hμ' : IsAreaMeasure v σ' μ') {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ p, |areaDensity σ' v p - areaDensity σ v p| ≤ c * areaDensity σ v p)
    {F : v.carrier → ℝ} (hF : Measurable F) {B : ℝ} (hB : 0 ≤ B) (hFB : ∀ x, |F x| ≤ B) :
    |∫ x, F x ∂μ' - ∫ x, F x ∂μ| ≤ 3 * c * B * μ.real univ := by
  have := hμ.1
  have := hμ'.1
  have : TopologicalSpace.MetrizableSpace v.carrier := Manifold.metrizableSpace (𝓡∂ 2) v.carrier
  have hk : 2 = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := finrank_euclideanSpace_fin.symm
  set α := pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) v.toFun σ.toFun
  set α' := pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) v.toFun σ'.toFun
  have hα : ContinuousInCharts (𝓡∂ 2) α := fun c v' => IsSmoothForm.continuousInCharts _
    ((StatementNotions.CurveArea.isSmoothForm_and_extDeriv_eq_zero σ).1.pullback hv) c v'
  have hα' : ContinuousInCharts (𝓡∂ 2) α' := fun c v' => IsSmoothForm.continuousInCharts _
    ((StatementNotions.CurveArea.isSmoothForm_and_extDeriv_eq_zero σ').1.pullback hv) c v'
  obtain ⟨ν, hν, hνφ⟩ := exists_measure_integral_eq (α := fun p => (1 + c) • α p - α' p)
    (fun x y => ((hα x y).const_smul (1 + c)).sub (hα' x y)) fun p => by
      have h1 := (abs_le.1 (h p)).2
      show 0 ≤ (1 + c) * areaDensity σ v p - areaDensity σ' v p
      linarith
  have h1 : ν + μ' = (1 + c).toNNReal • μ := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
    have hφ := φ.continuous
    rw [integral_add_measure (hφ.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hφ.integrable_of_hasCompactSupport (.of_compactSpace _)), integral_smul_nnreal_measure,
      hνφ φ hφ, hμ.2 φ hφ, hμ'.2 φ hφ, NNReal.smul_def, Real.coe_toNNReal _ (by positivity),
      smul_eq_mul, ← integral_const_smul, ← integral_add_of_continuousInCharts _ _
        (fun x y => hφ.continuousOn.smul (((hα x y).const_smul (1 + c)).sub (hα' x y)))
        (fun x y => hφ.continuousOn.smul (hα' x y)) hk]
    refine congrArg _ (funext fun p => ?_)
    rw [← smul_add, sub_add_cancel, smul_comm]
  have h2 : ∀ (F : v.carrier → ℝ) (B : ℝ), Measurable F → (∀ x, |F x| ≤ B) →
      ∫ x, F x ∂ν + ∫ x, F x ∂μ' = (1 + c) * ∫ x, F x ∂μ := fun F B hF hFB => by
    rw [← integral_add_measure (.of_bound hF.aestronglyMeasurable B (.of_forall hFB))
      (.of_bound hF.aestronglyMeasurable B (.of_forall hFB)), h1, integral_smul_nnreal_measure,
      NNReal.smul_def, Real.coe_toNNReal _ (by positivity), smul_eq_mul]
  have h3 : (1 - c) * μ.real univ ≤ μ'.real univ := by
    have h4 := integral_le_integral (α := fun p => (1 - c) • α p)
      (fun x y => (hα x y).const_smul (1 - c)) hα' fun p => by
        have h1 := (abs_le.1 (h p)).1
        show (1 - c) * areaDensity σ v p ≤ areaDensity σ' v p
        linarith
    have h5 := hμ.2 (fun _ => 1) continuous_const
    have h6 := hμ'.2 (fun _ => 1) continuous_const
    simp only [one_smul, integral_const, smul_eq_mul, mul_one] at h5 h6
    rw [h5, h6, ← integral_const_smul]
    exact h4
  have h4 := h2 (fun _ => 1) 1 measurable_const (by simp)
  simp only [integral_const, smul_eq_mul, mul_one] at h4
  have h5 := abs_le.1 (norm_integral_le_of_norm_le_const (μ := μ) (f := F) (.of_forall hFB))
  have h6 := abs_le.1 (norm_integral_le_of_norm_le_const (μ := ν) (f := F) (.of_forall hFB))
  have h7 := h2 F B hF hFB
  have h8 : B * ν.real univ ≤ B * (2 * c * μ.real univ) :=
    mul_le_mul_of_nonneg_left (by linarith) hB
  have h9 := mul_le_mul_of_nonneg_left h5.1 hc
  have h10 := mul_le_mul_of_nonneg_left h5.2 hc
  exact abs_le.2 ⟨by linarith [h6.2], by linarith [h6.1]⟩

end BareCurves
