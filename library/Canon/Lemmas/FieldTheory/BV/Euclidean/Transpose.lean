/-
Formal transposes of differential operators on Euclidean space.
-/
import Canon.FieldTheory.BV.Parametrix
import Canon.Lemmas.Analysis.DifferentialOperator.Adjoint
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.ProperFieldMap
import Canon.Lemmas.FieldTheory.BV.Euclidean.PartialForm
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Density
import Canon.Lemmas.FieldTheory.BV.Transpose
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Formal transposes on Euclidean space

For a smooth positive density on `ℝⁿ` every differential operator has a formal transpose: in
coordinates it is the formal adjoint for the density function.

## Main results

* `BVTheory.IsSmoothPositiveDensity.exists_density`: the density function.
* `BVTheory.exists_isTranspose`: transposes exist.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open MeasureTheory Set EllipticTorus DifferentialOperator

noncomputable section

namespace BVTheory

variable {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
  {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {A B C : FieldOp E} {d : ℤ}

/-- A smooth positive density on Euclidean space has a smooth positive density function. -/
theorem IsSmoothPositiveDensity.exists_density (hμ : IsSmoothPositiveDensity n μ) :
    ∃ ρ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, 0 < ρ x) ∧
      μ = volume.withDensity fun x => ENNReal.ofReal (ρ x) := by
  obtain ⟨ρ, hρ, hpos, he⟩ := hμ 0
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_target, PartialEquiv.refl_source,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, Measure.restrict_univ, Measure.map_id] at he hρ
  exact ⟨ρ, contDiffOn_univ.1 hρ, fun x => hpos x (by simp [chartAt_self_eq]), he⟩

/-- An integral against a density, in coordinates. -/
theorem integral_withDensity_coord {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hpos : ∀ x, 0 < ρ x) (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ x, g x ∂(volume.withDensity fun x => ENNReal.ofReal (ρ x)) =
      ∫ z : Fin n → ℝ, ρ ((EuclideanSpace.equiv (Fin n) ℝ).symm z) *
        g ((EuclideanSpace.equiv (Fin n) ℝ).symm z) := by
  have h1 := integral_withDensity_eq_integral_smul
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (f := fun x => (ρ x).toNNReal) hρ.continuous.measurable.real_toNNReal g
  rw [show (fun x => ENNReal.ofReal (ρ x)) = fun x => ((ρ x).toNNReal : ENNReal) from rfl, h1,
    ← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm.integral_comp'
      (fun x => (ρ x).toNNReal • g x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  show (ρ _).toNNReal • g _ = _
  rw [NNReal.smul_def, Real.coe_toNNReal _ (hpos _).le]
  rfl

/-- **Transposes exist.** -/
theorem exists_isTranspose (hμ : IsSmoothPositiveDensity n μ) {r : ℕ}
    (hA : IsDiffOpOfOrder (𝓡 n) r A) : ∃ B, IsTranspose μ A B := by
  classical
  obtain ⟨ρ, hρ, hpos, rfl⟩ := hμ.exists_density
  obtain ⟨a, ha, hform⟩ := hA.exists_global_form
  set L := EuclideanSpace.equiv (Fin n) ℝ
  let P : (Fin E.size → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin E.size) :=
    (EuclideanSpace.equiv (Fin E.size) ℝ).symm
  let a' : (Fin n → ℕ) → (Fin n → ℝ) →
      EuclideanSpace ℝ (Fin E.size) →L[ℝ] EuclideanSpace ℝ (Fin E.size) :=
    fun α z => (P : _ →L[ℝ] _) ∘L a α z ∘L (P.symm : _ →L[ℝ] _)
  obtain ⟨S, b, hb, hS, -, -, hpair⟩ := exists_formalAdjoint (U := univ) isOpen_univ (m := r)
    (multiIndices (Fin n) r) (fun α hα => mem_multiIndices.1 hα) (a := a')
    (fun α hα => (contDiff_const.clm_comp ((ha α hα).clm_comp contDiff_const)).contDiffOn)
    (ρ := fun z => ρ (L.symm z)) (hρ.comp L.symm.contDiff).contDiffOn
    (fun z _ => (hpos _).ne') (HV := fun _ => 1) contDiff_const.contDiffOn
    (fun _ _ => isUnit_one) (HW := fun _ => 1) contDiff_const.contDiffOn
  let b' : (Fin n → ℕ) → (Fin n → ℝ) → (Fin E.size → ℝ) →L[ℝ] (Fin E.size → ℝ) := fun γ z =>
    if γ ∈ S then (P.symm : _ →L[ℝ] _) ∘L b γ z ∘L (P : _ →L[ℝ] _) else 0
  let B : FieldOp E := fun v x =>
    ∑ γ ∈ multiIndices (Fin n) r, b' γ (L x) (multiPartial γ (v ∘ L.symm) (L x))
  refine ⟨B, ⟨r, isDiffOpOfOrder_of_form (fun γ _ => ?_) fun v _ x => rfl⟩,
    fun u v hu huc hv hvc => ?_⟩
  · by_cases hγ : γ ∈ S
    · simp only [b', if_pos hγ]
      exact contDiff_const.clm_comp ((contDiffOn_univ.1 (hb γ)).clm_comp contDiff_const)
    · simp only [b', if_neg hγ]
      exact contDiff_const
  have hu' : ContDiff ℝ ∞ (u ∘ L.symm) := (contMDiff_iff_contDiff.1 hu).comp L.symm.contDiff
  have hv' : ContDiff ℝ ∞ (v ∘ L.symm) := (contMDiff_iff_contDiff.1 hv).comp L.symm.contDiff
  have hcomp : ∀ (γ : Fin n → ℕ) (w : (Fin n → ℝ) → Fin E.size → ℝ), ContDiff ℝ ∞ w → ∀ z,
      multiPartial γ (fun z => P (w z)) z = P (multiPartial γ w z) := fun γ w hw z =>
    multiPartial_clm_comp isOpen_univ γ
      (P : (Fin E.size → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin E.size)) hw.contDiffOn (mem_univ z)
  have h := hpair (fun z => P (u (L.symm z))) (fun z => P (v (L.symm z))) (P.contDiff.comp hu')
    ((huc.comp_homeomorph L.symm.toHomeomorph).comp_left (map_zero P)) (subset_univ _)
    (P.contDiff.comp hv').contDiffOn
  have hinner : ∀ f g : Fin E.size → ℝ, ⟪P f, P g⟫_ℝ = ∑ i, f i * g i := fun f g => by
    simp [P, PiLp.inner_apply, mul_comm]
  rw [integral_withDensity_coord hρ hpos, integral_withDensity_coord hρ hpos]
  convert h using 1
  · refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [smul_eq_mul, one_apply_eq_self]
    refine congrArg (ρ (L.symm z) * ·) ?_
    rw [← hinner, hform u (contMDiff_iff_contDiff.1 hu), map_sum]
    refine congrArg (fun y => ⟪y, P (v (L.symm z))⟫_ℝ) (Finset.sum_congr rfl fun α _ => ?_)
    rw [L.apply_symm_apply, show (fun z => P (u (L.symm z))) = fun z => P ((u ∘ L.symm) z) from rfl,
      hcomp α _ hu' z]
    simp [a']
  · refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [smul_eq_mul, one_apply_eq_self]
    refine congrArg (ρ (L.symm z) * ·) ?_
    rw [← hinner, map_sum]
    refine congrArg (fun y => ⟪P (u (L.symm z)), y⟫_ℝ) ?_
    rw [← Finset.sum_subset (s₁ := S) (s₂ := multiIndices (Fin n) r)
      (fun γ hγ => mem_multiIndices.2 (hS γ hγ)) fun γ _ hγ => by simp [b', hγ]]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    rw [L.apply_symm_apply, show (fun z => P (v (L.symm z))) = fun z => P ((v ∘ L.symm) z) from rfl,
      hcomp γ _ hv' z]
    simp [b', hγ]

end BVTheory
