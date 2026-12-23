/-
The area of a tame map as a measure.
-/
import Canon.Lemmas.BareCurves.Tame
import Canon.Lemmas.Manifold.Integral.PullbackInterior
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Confinement.SurfaceMeasure
import Canon.Lemmas.StatementNotions.CurveArea.AreaClass
import Mathlib.Geometry.Manifold.Metrizable

/-!
# The area measure of a tame map

## Main results

* `BareCurves.IsTameMap.exists_isAreaMeasure`: tame maps have an area measure.
* `BareCurves.IsTameMap.exists_nhds_measure_eq`: the area in a chart.
* `BareCurves.IsTameMap.nullSingletonClass`: the area has no atoms.
-/

open Filter Manifold MeasureTheory Module Set SkeinCount Topology
open FurtherProofs.OoguriVafa (exists_measure_integral_eq formDensity_planeBasis)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {σ : SymplecticForm 𝓘(ℝ, E) X} {L : Set X} {u : BareMap L} {w : X → V} {C : ℝ}

/-- The pullback of the symplectic form by a tame map is smooth. -/
theorem IsTameMap.isSmoothForm (h : IsTameMap σ u w C) :
    IsSmoothForm (𝓡∂ 2) (pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun) :=
  (StatementNotions.CurveArea.isSmoothForm_and_extDeriv_eq_zero σ).1.pullback h.contMDiff

/-- **The area of a tame map is a measure** on its domain. -/
theorem IsTameMap.exists_isAreaMeasure (h : IsTameMap σ u w C) : ∃ μ, IsAreaMeasure u σ μ :=
  exists_measure_integral_eq (fun c v => h.isSmoothForm.continuousInCharts _ c v) h.density_nonneg

/-- **The area in a chart** is the integral of the density. -/
theorem IsTameMap.exists_nhds_measure_eq (h : IsTameMap σ u w C) {μ : Measure u.carrier}
    (hμ : IsAreaMeasure u σ μ) (p : u.carrier) :
    ∃ N ∈ 𝓝 p, N ⊆ (extChartAt (𝓡∂ 2) p).source ∧ ∀ A ⊆ N, MeasurableSet A → μ A =
      ∫⁻ y in (extChartAt (𝓡∂ 2) p).target ∩ (extChartAt (𝓡∂ 2) p).symm ⁻¹' A,
        ENNReal.ofReal (chartJac (𝓡∂ 2) p ((extChartAt (𝓡∂ 2) p).symm y) *
          areaDensity σ u ((extChartAt (𝓡∂ 2) p).symm y)) ∂planeBasis.addHaar := by
  have := hμ.1
  have : TopologicalSpace.MetrizableSpace u.carrier := Manifold.metrizableSpace (𝓡∂ 2) u.carrier
  set φ := extChartAt (𝓡∂ 2) p
  obtain ⟨θ⟩ : Nonempty (SmoothBumpFunction (𝓡∂ 2) p) := inferInstance
  have hθ : Continuous θ := θ.continuous
  have hθs : tsupport θ ⊆ φ.source := by
    rw [extChartAt_source]
    exact θ.tsupport_subset_chartAt_source
  have hk : 2 = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := finrank_euclideanSpace_fin.symm
  set α := pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun
  have hα : ContinuousInCharts (𝓡∂ 2) α := fun c v => h.isSmoothForm.continuousInCharts _ c v
  set o := BorderedRiemannSurface.orientation u.carrier
  have hD : formDensity (𝓡∂ 2) o α hk planeBasis = areaDensity σ u :=
    funext fun q => formDensity_planeBasis hk q
  -- the points of the chart off the boundary
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun y =>
    (θ (φ.symm y) * chartJac (𝓡∂ 2) p (φ.symm y)) • areaDensity σ u (φ.symm y)
  have hF : IntegrableOn F φ.target planeBasis.addHaar := by
    have h1 := integrableOn_chart (𝓡∂ 2) planeBasis.addHaar (hasCompactSupport_formDensity (𝓡∂ 2) o
      isClosed_closure.isCompact hk planeBasis) (isContinuousDensity_formDensity (𝓡∂ 2) o hα hk _) p
        hθ hθs
    rwa [hD] at h1
  have hF0 : ∀ y, 0 ≤ F y := fun y =>
    mul_nonneg (mul_nonneg θ.nonneg (abs_nonneg _)) (h.density_nonneg _)
  -- the integrals of functions with support in the chart
  have hφ : AEMeasurable φ.symm (planeBasis.addHaar.restrict φ.target) :=
    (continuousOn_extChartAt_symm p).aemeasurable (measurableSet_extChartAt_target _ p)
  have h1 : ∀ g : u.carrier → ℝ, Continuous g → ∫ q, θ q * g q ∂μ =
      ∫ y in φ.target, F y * g (φ.symm y) ∂planeBasis.addHaar := fun g hg => by
    -- the points off the boundary
    set U : Set (EuclideanSpace ℝ (Fin 2)) := φ.target \ {z | z 0 = 0}
    have hU : MeasurableSet U := (measurableSet_extChartAt_target (𝓡∂ 2) p).diff
      (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
        continuous_const).measurableSet
    have hUr : ∀ z ∈ U, range (𝓡∂ 2) ∈ 𝓝 z := fun z hz => by
      rw [← mem_interior_iff_mem_nhds, interior_range_modelWithCornersEuclideanHalfSpace]
      have h1 : z ∈ range (𝓡∂ 2) := extChartAt_target_subset_range p hz.1
      rw [range_modelWithCornersEuclideanHalfSpace] at h1
      exact lt_of_le_of_ne h1 (Ne.symm hz.2)
    rw [hμ.2 (fun q => θ q * g q) (hθ.mul hg), integral_eq_setIntegral_of_null (𝓡∂ 2) _
      (fun c v => (hθ.mul hg).continuousOn.smul (hα c v)) hk planeBasis hU
      (fun z hz => (mdifferentiableWithinAt_extChartAt_symm hz.1).mdifferentiableAt (hUr z hz))
      fun z hz z' hz' hzz => φ.symm.injOn hz.1 hz'.1 hzz]
    · refine (setIntegral_congr_fun hU fun z hz => ?_).trans
        (setIntegral_congr_set (sdiff_null_ae_eq_self (addHaar_wall _)))
      have hT := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡∂ 2) (x₀ := p)
        (extChartAt_source (𝓡∂ 2) p ▸ φ.map_target hz.1)
      rw [φ.right_inv hz.1, mfderivWithin_of_mem_nhds (hUr z hz)] at hT
      have h1 := frameSign_smul_apply_comp (𝓡∂ 2) o α hk planeBasis (φ.symm z)
        (tangentCoordChange (𝓡∂ 2) p (φ.symm z) (φ.symm z))
      rw [hD] at h1
      rw [hT]
      refine (smul_comm _ _ _).trans ((congrArg _ h1).trans ?_)
      simp only [F, smul_eq_mul]
      rw [chartJac, ContinuousLinearMap.det]
      ring
    · refine fun x => measure_mono_null (fun y hy => ?_) (addHaar_wall planeBasis.addHaar)
      by_contra hy0
      set q := (extChartAt (𝓡∂ 2) x).symm y
      have hq : q ∈ φ.source := hθs (subset_tsupport _ fun h0 => hy.2.1 (by
        show (θ q * g q) • _ = _
        rw [h0, zero_mul, zero_smul]))
      refine hy.2.2 ⟨φ q, ⟨φ.map_source hq, fun h0 => hy0 ?_⟩, φ.left_inv hq⟩
      have h1 := (isBoundaryPoint_iff_extChartAt_apply_zero
        ((extChartAt (𝓡∂ 2) x).map_target hy.1)).1
          ((isBoundaryPoint_iff_extChartAt_apply_zero hq).2 h0)
      rwa [(extChartAt (𝓡∂ 2) x).right_inv hy.1] at h1
  have h2 : μ.withDensity (fun q => ENNReal.ofReal (θ q)) =
      ((planeBasis.addHaar.restrict φ.target).withDensity fun y => ENNReal.ofReal (F y)).map
        φ.symm := by
    have := isFiniteMeasure_withDensity_ofReal hF.2
    have := isFiniteMeasure_withDensity_ofReal (Integrable.of_bound hθ.aestronglyMeasurable (μ := μ)
      1 (.of_forall fun q => (Real.norm_of_nonneg θ.nonneg).trans_le θ.le_one)).2
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
    rw [integral_withDensity_eq_integral_toReal_smul hθ.measurable.ennreal_ofReal
      (.of_forall fun q => ENNReal.ofReal_lt_top), integral_map (hφ.mono_ac
        (withDensity_absolutelyContinuous _ _)) g.continuous.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀
        hF.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (.of_forall fun q => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hF0 _), ENNReal.toReal_ofReal θ.nonneg, smul_eq_mul]
    exact h1 g g.continuous
  have hN : {q | θ q = 1} ⊆ φ.source := fun q hq => hθs (subset_tsupport _ (by
    rw [Function.mem_support, show θ q = 1 from hq]
    exact one_ne_zero))
  refine ⟨{q | θ q = 1}, θ.eventuallyEq_one, hN, fun A hA hAm => ?_⟩
  have h3 := DFunLike.congr_fun h2 A
  rw [withDensity_apply _ hAm, Measure.map_apply_of_aemeasurable (hφ.mono_ac
    (withDensity_absolutelyContinuous _ _)) hAm, withDensity_apply', Measure.restrict_restrict'
      (measurableSet_extChartAt_target _ p), inter_comm] at h3
  have h4 : MeasurableSet (φ.target ∩ φ.symm ⁻¹' A) := by
    have h5 := (measurableSet_extChartAt_target (𝓡∂ 2) p).subtype_image
      ((continuousOn_iff_continuous_domRestrict.1 (continuousOn_extChartAt_symm p)).measurable hAm)
    rwa [domRestrict_eq, preimage_comp, Subtype.image_preimage_coe] at h5
  calc μ A = ∫⁻ q in A, ENNReal.ofReal (θ q) ∂μ := by
        rw [setLIntegral_congr_fun hAm (g := fun _ => 1) fun q hq => by
          rw [show θ q = 1 from hA hq, ENNReal.ofReal_one], setLIntegral_one]
    _ = _ := h3
    _ = _ := setLIntegral_congr_fun h4 fun y hy => by
        simp only [F, show θ (φ.symm y) = 1 from hA hy.2, one_mul, smul_eq_mul]

/-- **The area has no atoms.** -/
theorem IsTameMap.nullSingletonClass (h : IsTameMap σ u w C) {μ : Measure u.carrier}
    (hμ : IsAreaMeasure u σ μ) : NullSingletonClass μ := by
  refine ⟨fun p => ?_⟩
  obtain ⟨N, hN, -, hA⟩ := h.exists_nhds_measure_eq hμ p
  rw [hA {p} (singleton_subset_iff.2 (mem_of_mem_nhds hN)) (measurableSet_singleton p)]
  refine setLIntegral_measure_zero _ _ (measure_mono_null (fun y hy => ?_)
    (measure_singleton (extChartAt (𝓡∂ 2) p p)))
  exact ((extChartAt (𝓡∂ 2) p).right_inv hy.1).symm.trans (congrArg _ hy.2)

end BareCurves
