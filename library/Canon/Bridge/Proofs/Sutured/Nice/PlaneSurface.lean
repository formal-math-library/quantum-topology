/-
The closed surface of a frame as an oriented smooth surface modelled on the plane.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Stage
import Canon.Lemmas.Manifold.PlanarChart
import Canon.Other.Proofs.Floer.Heegaard.CurveSystem
import Mathlib.RingTheory.Complex

/-!
# The plane charts of a frame

The systems of curves of the algorithm of Sarkar and Wang live on oriented smooth surfaces
modelled on the plane.  The closed surface of a frame is one, by its holomorphic charts read in
the plane, with the orientation of the complex numbers.

## Main definitions

* `Sutured.Nice.Frame.orientation`: the orientation.

## Main results

* `Sutured.Nice.Frame.contMDiff_plane`: maps smooth into the complex charts are smooth.
-/

noncomputable section

open Set Filter Topology Module Canon
open scoped Manifold ContDiff

namespace Sutured.Nice.Frame

variable {M : Type*} (F : Frame M)

/-- The complex numbers as the plane. -/
def toPlane : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

/-- The charts in the plane. -/
instance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) F.Closed where
  atlas := (fun e => e.transHomeomorph toPlane.toHomeomorph) '' atlas ℂ F.Closed
  chartAt x := (chartAt ℂ x).transHomeomorph toPlane.toHomeomorph
  mem_chart_source x := mem_chart_source ℂ x
  chart_mem_atlas x := ⟨_, chart_mem_atlas ℂ x, rfl⟩

/-- The preferred chart in the plane. -/
theorem extChartAt_plane (x : F.Closed) :
    (extChartAt (𝓡 2) x : F.Closed → _) = toPlane ∘ chartAt ℂ x := rfl

/-- The changes of charts are smooth. -/
instance : IsManifold (𝓡 2) ∞ F.Closed := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  obtain ⟨c, hc, rfl⟩ := he
  obtain ⟨c', hc', rfl⟩ := he'
  have h : ContDiffOn ℂ ω _ _ := ((contDiffGroupoid ω 𝓘(ℂ, ℂ)).compatible hc hc').1
  have h' : ContDiffOn ℝ ∞ (c.symm.trans c') (c.symm.trans c').source :=
    ((h.restrict_scalars ℝ).of_le le_top).mono fun z hz => by simpa using hz
  refine (toPlane.contDiff.comp_contDiffOn (h'.comp toPlane.symm.contDiff.contDiffOn
    fun z hz => ?_)).congr fun z hz => ?_
  · simpa [OpenPartialHomeomorph.transHomeomorph] using hz
  · rfl

/-- A map that is smooth into the complex charts is smooth into those in the plane. -/
theorem contMDiff_plane {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → F.Closed}
    {n : WithTop ℕ∞} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) n f) : ContMDiff 𝓘(ℝ, E) (𝓡 2) n f := by
  intro x
  obtain ⟨hc, hd⟩ := contMDiffAt_iff.1 (hf x)
  exact contMDiffAt_iff.2 ⟨hc, toPlane.contDiff.comp_contDiffWithinAt hd⟩

/-- A change of the charts in the plane preserves the orientation. -/
theorem det_tangentCoordChange_pos {x y : F.Closed} (h : y ∈ (chartAt ℂ x).source) :
    0 < LinearMap.det (tangentCoordChange (𝓡 2) y x y).toLinearMap := by
  have hk := FloerAnalysis.ChartChange.hasStrictDerivAt
    (IsManifold.chart_mem_maximalAtlas y) (IsManifold.chart_mem_maximalAtlas x)
    (mem_chart_source ℂ y) h
  have hk0 := FloerAnalysis.ChartChange.deriv_ne_zero
    (IsManifold.chart_mem_maximalAtlas y) (IsManifold.chart_mem_maximalAtlas x)
    (mem_chart_source ℂ y) h
  set k := deriv (chartAt ℂ x ∘ (chartAt ℂ y).symm) (chartAt ℂ y y)
  set A : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.toSpanSingleton ℂ k).restrictScalars ℝ
  have hT : HasFDerivAt (extChartAt (𝓡 2) x ∘ (extChartAt (𝓡 2) y).symm)
      ((toPlane : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        (A.comp (toPlane.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ))) (extChartAt (𝓡 2) y y) := by
    have hA : HasFDerivAt (chartAt ℂ x ∘ (chartAt ℂ y).symm) A
        (toPlane.symm (extChartAt (𝓡 2) y y)) := by
      rw [extChartAt_plane, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
      exact hk.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    exact toPlane.hasFDerivAt.comp _ (hA.comp _ toPlane.symm.hasFDerivAt)
  have h1 := hasFDerivWithinAt_tangentCoordChange (I := 𝓡 2) (x := y) (y := x) (z := y)
    ⟨mem_extChartAt_source y, by rw [extChartAt_source]; exact h⟩
  rw [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h1
  rw [h1.unique hT]
  show 0 < LinearMap.det (toPlane.toLinearEquiv.toLinearMap ∘ₗ
    A.toLinearMap ∘ₗ toPlane.toLinearEquiv.symm.toLinearMap)
  rw [LinearMap.det_conj,
    show A.toLinearMap = ((ContinuousLinearMap.toSpanSingleton ℂ k).toLinearMap).restrictScalars ℝ
      from rfl, LinearMap.det_restrictScalars, Algebra.norm_complex_apply, Complex.normSq_pos]
  simpa [LinearMap.det_ring] using hk0

/-- The orientation of the complex numbers. -/
def orientation : Canon.ManifoldOrientation (𝓡 2) F.Closed where
  orient _ := euclideanOrientation 2
  eventually_preserves x := by
    filter_upwards [(chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy
    exact (preservesOrientation_self_iff_det_pos _ _).2 (F.det_tangentCoordChange_pos hy)

end Sutured.Nice.Frame
