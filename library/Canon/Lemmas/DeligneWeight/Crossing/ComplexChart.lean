/-
Complex charts of a manifold with holomorphic changes of charts.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Kaehler.Component

/-!
# Complex charts

A complex manifold of dimension `d` is a manifold modelled on the real coordinate space of `ℂ^d`
whose changes of charts commute with the complex structure.  A complex chart of it is a chart in
`ℂ^d` that is holomorphic in both directions.

## Main definitions

* `FurtherNotions.DeligneWeight.complexChartAt d c`: the chart at `c` in complex coordinates.
* `FurtherNotions.DeligneWeight.IsComplexChart e`: the chart `e` is holomorphic in both directions.

## Main results

* `FurtherNotions.DeligneWeight.IsComplexChart.differentiableOn`: changes of complex charts are
  holomorphic.
* `FurtherNotions.DeligneWeight.contDiffAt_realCoordinates`: holomorphic maps in real coordinates.
-/

open Set Filter Topology
open scoped Manifold ContDiff
open FurtherNotions.WeightFiltration (realCoordinates complexStructure complexStructure_apply)

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {d : ℕ} {M : Type*} [TopologicalSpace M]

section Chart

variable [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) M]

variable (d) in
/-- The chart at `c` in complex coordinates. -/
def complexChartAt (c : M) : OpenPartialHomeomorph M (Fin d → ℂ) :=
  (chartAt (EuclideanSpace ℝ (Fin (2 * d))) c).transHomeomorph (realCoordinates d).symm.toHomeomorph

/-- The chart at `c` in complex coordinates is defined at `c`. -/
theorem mem_complexChartAt_source (c : M) : c ∈ (complexChartAt d c).source :=
  mem_chart_source _ c

/-- The chart `e` of `M` in `ℂ^d` is a **complex chart**: the changes from it to the charts of the
manifold and back are holomorphic. -/
structure IsComplexChart (e : OpenPartialHomeomorph M (Fin d → ℂ)) : Prop where
  differentiableOn_symm : ∀ c : M, DifferentiableOn ℂ (complexChartAt d c ∘ e.symm)
    (e.target ∩ e.symm ⁻¹' (complexChartAt d c).source)
  differentiableOn_coe : ∀ c : M, DifferentiableOn ℂ (e ∘ (complexChartAt d c).symm)
    ((complexChartAt d c).target ∩ (complexChartAt d c).symm ⁻¹' e.source)

/-- The change from one complex chart to another is holomorphic. -/
theorem IsComplexChart.differentiableOn {e e' : OpenPartialHomeomorph M (Fin d → ℂ)}
    (he : IsComplexChart e) (he' : IsComplexChart e') :
    DifferentiableOn ℂ (e' ∘ e.symm) (e.target ∩ e.symm ⁻¹' e'.source) := by
  rintro z ⟨hz, hz'⟩
  let c := e.symm z
  have hc := mem_complexChartAt_source (d := d) c
  have h₁ : DifferentiableAt ℂ (complexChartAt d c ∘ e.symm) z :=
    (he.differentiableOn_symm c).differentiableAt
      ((e.isOpen_inter_preimage_symm (complexChartAt d c).open_source).mem_nhds ⟨hz, hc⟩)
  have h₂ : DifferentiableAt ℂ (e' ∘ (complexChartAt d c).symm) ((complexChartAt d c ∘ e.symm) z) :=
    (he'.differentiableOn_coe c).differentiableAt
      (((complexChartAt d c).isOpen_inter_preimage_symm e'.open_source).mem_nhds
        ⟨(complexChartAt d c).map_source hc, by
          show (complexChartAt d c).symm (complexChartAt d c c) ∈ e'.source
          rwa [(complexChartAt d c).left_inv hc]⟩)
  refine ((h₂.comp z h₁).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [(e.isOpen_inter_preimage_symm (complexChartAt d c).open_source).mem_nhds ⟨hz, hc⟩]
    with w hw
  simp only [Function.comp_apply]
  rw [(complexChartAt d c).left_inv hw.2]

end Chart

/-- A holomorphic map in real coordinates is smooth and its derivative is complex linear. -/
theorem contDiffAt_realCoordinates {k l : ℕ} {φ : (Fin k → ℂ) → Fin l → ℂ} {O : Set (Fin k → ℂ)}
    (hO : IsOpen O) (hφ : DifferentiableOn ℂ φ O) {w : EuclideanSpace ℝ (Fin (2 * k))}
    (hw : (realCoordinates k).symm w ∈ O) :
    ContDiffAt ℝ ∞ (realCoordinates l ∘ φ ∘ (realCoordinates k).symm) w ∧
      ∀ v, fderiv ℝ (realCoordinates l ∘ φ ∘ (realCoordinates k).symm) w (complexStructure k v) =
        complexStructure l (fderiv ℝ (realCoordinates l ∘ φ ∘ (realCoordinates k).symm) w v) := by
  have hφz := hφ.differentiableAt (hO.mem_nhds hw)
  have hφR : HasFDerivAt φ ((fderiv ℂ φ ((realCoordinates k).symm w)).restrictScalars ℝ)
    ((realCoordinates k).symm w) := hφz.hasFDerivAt.restrictScalars ℝ
  have hD := ((realCoordinates l).hasFDerivAt.comp ((realCoordinates k).symm w) hφR).comp w
    (realCoordinates k).symm.hasFDerivAt
  refine ⟨?_, fun v => ?_⟩
  · have h1 : ContDiffAt ℂ ∞ φ ((realCoordinates k).symm w) :=
      (StableMappingClass.Moduli.contDiffOn_of_differentiableOn hO hφ).contDiffAt (hO.mem_nhds hw)
    exact (realCoordinates l).contDiff.contDiffAt.comp w
      ((h1.restrict_scalars ℝ).comp w (realCoordinates k).symm.contDiff.contDiffAt)
  · have hD' : fderiv ℝ (realCoordinates l ∘ φ ∘ (realCoordinates k).symm) w = _ := hD.fderiv
    rw [hD']
    show realCoordinates l (fderiv ℂ φ ((realCoordinates k).symm w)
      ((realCoordinates k).symm (complexStructure k v))) = complexStructure l
        (realCoordinates l (fderiv ℂ φ ((realCoordinates k).symm w) ((realCoordinates k).symm v)))
    rw [complexStructure_apply, complexStructure_apply, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply, map_smul]

end FurtherNotions.DeligneWeight
