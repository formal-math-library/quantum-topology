/-
The multiple points of a normal crossings divisor are immersed in the manifold.
-/
import Canon.Lemmas.DeligneWeight.Crossing.Compact

/-!
# The immersion of the multiple points

The map from the points with a choice of branches of a normal crossings divisor to the manifold is a
holomorphic immersion.

## Main results

* `FurtherNotions.DeligneWeight.MultiplePoint.contMDiff_point`: the map is smooth.
* `FurtherNotions.DeligneWeight.MultiplePoint.mfderiv_point_complexStructure`: its derivatives are
  complex linear.
* `FurtherNotions.DeligneWeight.MultiplePoint.injective_mfderiv_point`: its derivatives are injective.
-/

open Set Filter Topology
open scoped Manifold ContDiff
open FurtherNotions.WeightFiltration (realCoordinates complexStructure)

noncomputable section

namespace FurtherNotions.DeligneWeight.MultiplePoint

variable {d : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) M] {D : Set M} {m : ℕ}

/-- The map to the manifold near `p`, in complex coordinates. -/
def pointInChart (p : MultiplePoint d D m) (u : Fin (d - m) → ℂ) : Fin d → ℂ :=
  complexChartAt d p.point (p.sheet.chart.symm (extendCoord p.sheet.column u))

/-- The complex coordinates of `p`. -/
def selfCoord (p : MultiplePoint d D m) : Fin (d - m) → ℂ :=
  restrictCoord p.sheet.column (p.sheet.chart p.point)

/-- The point with the coordinates of `p` is `p`. -/
theorem extendCoord_selfCoord (p : MultiplePoint d D m) :
    extendCoord p.sheet.column p.selfCoord = p.sheet.chart p.point :=
  extendCoord_restrictCoord _ p.contains_sheet.apply_column

/-- The domain of the map in complex coordinates. -/
theorem mem_nhds_selfCoord (p : MultiplePoint d D m) :
    extendCoord p.sheet.column ⁻¹' (p.sheet.chart.target ∩
      p.sheet.chart.symm ⁻¹' (complexChartAt d p.point).source) ∈ 𝓝 p.selfCoord := by
  have hp := p.contains_sheet.mem_source
  refine ((p.sheet.chart.isOpen_inter_preimage_symm
    (complexChartAt d p.point).open_source).preimage
      (extendCoord p.sheet.column).continuous).mem_nhds ?_
  rw [mem_preimage, extendCoord_selfCoord]
  refine ⟨p.sheet.chart.map_source hp, ?_⟩
  rw [mem_preimage, p.sheet.chart.left_inv hp]
  exact mem_complexChartAt_source p.point

/-- The map is holomorphic in complex coordinates. -/
theorem differentiableOn_pointInChart (p : MultiplePoint d D m) :
    DifferentiableOn ℂ p.pointInChart (extendCoord p.sheet.column ⁻¹' (p.sheet.chart.target ∩
      p.sheet.chart.symm ⁻¹' (complexChartAt d p.point).source)) :=
  (p.sheet.isCrossingChart.differentiableOn_symm p.point).comp
    (extendCoord p.sheet.column).differentiable.differentiableOn fun _ h => h

/-- The derivative of the map in complex coordinates is injective. -/
theorem injective_fderiv_pointInChart (p : MultiplePoint d D m) :
    Function.Injective (fderiv ℂ p.pointInChart p.selfCoord) := by
  have hp := p.contains_sheet.mem_source
  have hx := mem_complexChartAt_source (d := d) p.point
  have h₁ := (p.differentiableOn_pointInChart.differentiableAt p.mem_nhds_selfCoord)
  have hpc : p.pointInChart p.selfCoord = complexChartAt d p.point p.point := by
    rw [pointInChart, extendCoord_selfCoord, p.sheet.chart.left_inv hp]
  have h₂ : DifferentiableAt ℂ (restrictCoord p.sheet.column ∘ p.sheet.chart ∘
      (complexChartAt d p.point).symm) (p.pointInChart p.selfCoord) := by
    rw [hpc]
    refine (restrictCoord p.sheet.column).differentiable.differentiableAt.comp _
      ((p.sheet.isCrossingChart.differentiableOn_coe p.point).differentiableAt
        (((complexChartAt d p.point).isOpen_inter_preimage_symm
          p.sheet.chart.open_source).mem_nhds ⟨(complexChartAt d p.point).map_source hx, ?_⟩))
    rwa [mem_preimage, (complexChartAt d p.point).left_inv hx]
  have hev : (restrictCoord p.sheet.column ∘ p.sheet.chart ∘ (complexChartAt d p.point).symm) ∘
      p.pointInChart =ᶠ[𝓝 p.selfCoord] id := by
    filter_upwards [p.mem_nhds_selfCoord] with u hu
    show restrictCoord _ (p.sheet.chart ((complexChartAt d p.point).symm
      (complexChartAt d p.point (p.sheet.chart.symm (extendCoord p.sheet.column u))))) = u
    rw [(complexChartAt d p.point).left_inv hu.2, p.sheet.chart.right_inv hu.1,
      restrictCoord_extendCoord]
  have h := (h₂.hasFDerivAt.comp _ h₁.hasFDerivAt).unique
    ((hasFDerivAt_id (𝕜 := ℂ) p.selfCoord).congr_of_eventuallyEq hev)
  exact Function.LeftInverse.injective (g := fderiv ℂ (restrictCoord p.sheet.column ∘
    p.sheet.chart ∘ (complexChartAt d p.point).symm) (p.pointInChart p.selfCoord))
      fun v => DFunLike.congr_fun h v

/-- The map to the manifold in the charts at `p` and its image. -/
theorem writtenInExtChartAt_point (p : MultiplePoint d D m) :
    writtenInExtChartAt (𝓡 (2 * (d - m))) (𝓡 (2 * d)) p (point : MultiplePoint d D m → M)
      =ᶠ[𝓝 (extChartAt (𝓡 (2 * (d - m))) p p)]
        realCoordinates d ∘ p.pointInChart ∘ (realCoordinates (d - m)).symm := by
  have hp := p.contains_sheet
  have ht : (sheetChart p.sheet p).target ∈ 𝓝 (sheetChart p.sheet p p) :=
    (sheetChart p.sheet p).open_target.mem_nhds ((sheetChart p.sheet p).map_source hp)
  refine eventually_of_mem ht fun w hw => ?_
  have h1 := point_eq ((sheetChart p.sheet p).map_target hw) p
  rw [(sheetChart p.sheet p).right_inv hw] at h1
  show chartAt (EuclideanSpace ℝ (Fin (2 * d))) p.point ((sheetChart p.sheet p).symm w).point =
    realCoordinates d ((realCoordinates d).symm
      (chartAt (EuclideanSpace ℝ (Fin (2 * d))) p.point (p.sheet.chart.symm (p.sheet.extend w))))
  rw [ContinuousLinearEquiv.apply_symm_apply, h1]

/-- The coordinates of `p` in the chart at `p`. -/
theorem realCoordinates_symm_extChartAt (p : MultiplePoint d D m) :
    (realCoordinates (d - m)).symm (extChartAt (𝓡 (2 * (d - m))) p p) = p.selfCoord :=
  (realCoordinates (d - m)).symm_apply_apply _

/-- The map in the charts is smooth at `p`, with complex linear derivative. -/
theorem contDiffAt_pointInChart (p : MultiplePoint d D m) :
    ContDiffAt ℝ ∞ (realCoordinates d ∘ p.pointInChart ∘ (realCoordinates (d - m)).symm)
        (extChartAt (𝓡 (2 * (d - m))) p p) ∧
      ∀ v, fderiv ℝ (realCoordinates d ∘ p.pointInChart ∘ (realCoordinates (d - m)).symm)
          (extChartAt (𝓡 (2 * (d - m))) p p) (complexStructure (d - m) v) =
        complexStructure d (fderiv ℝ (realCoordinates d ∘ p.pointInChart ∘
          (realCoordinates (d - m)).symm) (extChartAt (𝓡 (2 * (d - m))) p p) v) := by
  refine contDiffAt_realCoordinates ((p.sheet.chart.isOpen_inter_preimage_symm
    (complexChartAt d p.point).open_source).preimage (extendCoord p.sheet.column).continuous)
      p.differentiableOn_pointInChart ?_
  rw [realCoordinates_symm_extChartAt]
  exact mem_of_mem_nhds p.mem_nhds_selfCoord

/-- **The map to the manifold is smooth.** -/
theorem contMDiff_point : ContMDiff (𝓡 (2 * (d - m))) (𝓡 (2 * d)) ∞
    (point : MultiplePoint d D m → M) := fun p =>
  contMDiffAt_iff.2 ⟨continuous_point.continuousAt,
    (p.contDiffAt_pointInChart.1.congr_of_eventuallyEq
      p.writtenInExtChartAt_point).contDiffWithinAt⟩

/-- The derivative of the map at `p` is that of its expression in charts. -/
theorem mfderiv_point (p : MultiplePoint d D m) :
    mfderiv (𝓡 (2 * (d - m))) (𝓡 (2 * d)) (point : MultiplePoint d D m → M) p =
      fderiv ℝ (realCoordinates d ∘ p.pointInChart ∘ (realCoordinates (d - m)).symm)
        (extChartAt (𝓡 (2 * (d - m))) p p) := by
  rw [(contMDiff_point.mdifferentiable (by simp) p).mfderiv, ModelWithCorners.range_eq_univ,
    fderivWithin_univ, p.writtenInExtChartAt_point.fderiv_eq]

/-- **The derivatives of the map are complex linear.** -/
theorem mfderiv_point_complexStructure (p : MultiplePoint d D m)
    (v : EuclideanSpace ℝ (Fin (2 * (d - m)))) :
    mfderiv (𝓡 (2 * (d - m))) (𝓡 (2 * d)) (point : MultiplePoint d D m → M) p
        (complexStructure (d - m) v) =
      (complexStructure d (mfderiv (𝓡 (2 * (d - m))) (𝓡 (2 * d))
        (point : MultiplePoint d D m → M) p v) : EuclideanSpace ℝ (Fin (2 * d))) := by
  rw [mfderiv_point]
  exact p.contDiffAt_pointInChart.2 v

/-- **The derivatives of the map are injective.** -/
theorem injective_mfderiv_point (p : MultiplePoint d D m) :
    Function.Injective (mfderiv (𝓡 (2 * (d - m))) (𝓡 (2 * d))
      (point : MultiplePoint d D m → M) p) := by
  have h₁ : DifferentiableAt ℂ p.pointInChart
      ((realCoordinates (d - m)).symm (extChartAt (𝓡 (2 * (d - m))) p p)) := by
    rw [realCoordinates_symm_extChartAt]
    exact p.differentiableOn_pointInChart.differentiableAt p.mem_nhds_selfCoord
  have h := ((realCoordinates d).hasFDerivAt.comp _ (h₁.hasFDerivAt.restrictScalars ℝ)).comp _
    (realCoordinates (d - m)).symm.hasFDerivAt
  have h' : fderiv ℝ (realCoordinates d ∘ p.pointInChart ∘ (realCoordinates (d - m)).symm)
    (extChartAt (𝓡 (2 * (d - m))) p p) = _ := h.fderiv
  rw [mfderiv_point, h', realCoordinates_symm_extChartAt]
  exact (realCoordinates d).injective.comp
    (p.injective_fderiv_pointInChart.comp (realCoordinates (d - m)).symm.injective)

end FurtherNotions.DeligneWeight.MultiplePoint
