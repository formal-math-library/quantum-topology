/-
Smooth positive densities are locally finite and charge every open set.
-/
import Canon.FieldTheory.BV.Fields
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Smooth positive densities

A smooth positive density is finite on compact sets and positive on nonempty open sets, so a
continuous function is determined by its integrals against functions with compact support.

## Main results

* `BVTheory.IsSmoothPositiveDensity.isLocallyFiniteMeasure`
* `BVTheory.IsSmoothPositiveDensity.isOpenPosMeasure`
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- In a chart the measure of an open set inside the source is that of its image under the
density. -/
theorem IsSmoothPositiveDensity.exists_measure_eq (hμ : IsSmoothPositiveDensity n μ) (x₀ : M) :
    ∃ ρ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn ρ (extChartAt (𝓡 n) x₀).target ∧
      (∀ y ∈ (extChartAt (𝓡 n) x₀).target, 0 < ρ y) ∧
      ∀ V, IsOpen V → V ⊆ (extChartAt (𝓡 n) x₀).source →
        μ V = (volume.restrict (extChartAt (𝓡 n) x₀).target).withDensity
          (fun y => ENNReal.ofReal (ρ y)) ((extChartAt (𝓡 n) x₀).symm ⁻¹' V) := by
  obtain ⟨ρ, hρ, hpos, hmap⟩ := hμ x₀
  refine ⟨ρ, hρ.continuousOn, hpos, fun V hV hVs => ?_⟩
  rw [← Measure.restrict_eq_self μ hVs, hmap, Measure.map_apply_of_aemeasurable
    (((continuousOn_extChartAt_symm x₀).aemeasurable
      (isOpen_extChartAt_target x₀).measurableSet).mono_ac
        (withDensity_absolutelyContinuous _ _)) hV.measurableSet]

/-- **A smooth positive density is locally finite.** -/
theorem IsSmoothPositiveDensity.isLocallyFiniteMeasure (hμ : IsSmoothPositiveDensity n μ) :
    IsLocallyFiniteMeasure μ := by
  refine ⟨fun x₀ => ?_⟩
  obtain ⟨ρ, hρ, -, hV⟩ := hμ.exists_measure_eq x₀
  set φ := extChartAt (𝓡 n) x₀
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_extChartAt_target (I := 𝓡 n) x₀).mem_nhds (mem_extChartAt_target x₀))
  have hN : IsOpen (φ.source ∩ φ ⁻¹' Metric.ball (φ x₀) r) :=
    isOpen_extChartAt_preimage' x₀ Metric.isOpen_ball
  refine ⟨_, hN.mem_nhds ⟨mem_extChartAt_source x₀, Metric.mem_ball_self hr⟩, ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall (φ x₀) r).exists_bound_of_continuousOn
    (hρ.mono hball)
  have hT : MeasurableSet φ.target := (isOpen_extChartAt_target x₀).measurableSet
  rw [hV _ hN inter_subset_left]
  have hle : (volume.restrict φ.target).withDensity (fun y => ENNReal.ofReal (ρ y))
      (φ.symm ⁻¹' (φ.source ∩ φ ⁻¹' Metric.ball (φ x₀) r)) ≤
      (volume.restrict φ.target).withDensity (fun y => ENNReal.ofReal (ρ y))
        (Metric.closedBall (φ x₀) r) := by
    refine measure_mono_ae ((ae_restrict_mem hT).filter_mono
      (withDensity_absolutelyContinuous _ _).ae_le |>.mono fun y hy hy' => ?_)
    show y ∈ Metric.closedBall (φ x₀) r
    exact Metric.ball_subset_closedBall (φ.right_inv hy ▸ hy'.2)
  refine hle.trans_lt ?_
  rw [withDensity_apply _ measurableSet_closedBall]
  calc ∫⁻ y in Metric.closedBall (φ x₀) r, ENNReal.ofReal (ρ y) ∂volume.restrict φ.target
      ≤ ∫⁻ _ in Metric.closedBall (φ x₀) r, ENNReal.ofReal C ∂volume.restrict φ.target :=
        setLIntegral_mono measurable_const fun y hy =>
          ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC y hy))
    _ < ⊤ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((Measure.restrict_apply_le _ _).trans_lt measure_closedBall_lt_top)

/-- **A smooth positive density charges every nonempty open set.** -/
theorem IsSmoothPositiveDensity.isOpenPosMeasure (hμ : IsSmoothPositiveDensity n μ) :
    μ.IsOpenPosMeasure := by
  refine ⟨fun O hO hne hzero => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨ρ, hρ, hpos, hV⟩ := hμ.exists_measure_eq x₀
  set φ := extChartAt (𝓡 n) x₀
  have hT : IsOpen φ.target := isOpen_extChartAt_target x₀
  have h0 : μ (O ∩ φ.source) = 0 := measure_mono_null inter_subset_left hzero
  rw [hV _ (hO.inter (isOpen_extChartAt_source x₀)) inter_subset_right,
    withDensity_apply_eq_zero' ((hρ.aemeasurable hT.measurableSet).ennreal_ofReal)] at h0
  have hW : IsOpen (φ.target ∩ φ.symm ⁻¹' (O ∩ φ.source)) :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage hT
      (hO.inter (isOpen_extChartAt_source x₀))
  refine hW.measure_ne_zero volume ⟨φ x₀, mem_extChartAt_target x₀, ?_⟩ ?_
  · simp [φ, hx₀]
  · refine measure_mono_null (fun y hy => ?_)
      (Measure.restrict_apply₀' hT.measurableSet.nullMeasurableSet ▸ h0)
    exact ⟨⟨by simpa using hpos y hy.1, hy.2⟩, hy.1⟩

end BVTheory
