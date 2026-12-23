/-
The Riemann sphere as a Riemann surface with empty boundary in the model half-plane.
-/
import Canon.Models.RiemannSphereOnePoint
import Canon.Geometry.SkeinCount.Curve
import Canon.Lemmas.ContactCurves.SkeinScheme.Proofs.SphereCharts

/-!
# The sphere as a bordered surface

The coordinates `z` and `1 / z` on the discs of radius two, moved up by `3 i`, make `OnePoint ℂ` a
bordered Riemann surface without boundary.  This file gives it its complex orientation.

## Main definitions

* `ContactCurves.SkeinScheme.SphereSurface.orientation`: the complex orientation.
-/

noncomputable section

open Set Filter Topology Module
open scoped Manifold ContDiff
open EuclideanHalfSpace Canon.Models.CayleyDisc Canon.Models.RiemannSphereOnePoint

namespace ContactCurves.SkeinScheme.SphereSurface

attribute [local instance] charts

attribute [local instance] surface

/-- The change to a chart at a nearby point preserves orientation. -/
theorem det_tangentCoordChange_nonneg {x x₀ : OnePoint ℂ}
    (hx : x ∈ (chartAt (EuclideanHalfSpace 2) x₀).source) :
    0 ≤ LinearMap.det ((tangentCoordChange (𝓡∂ 2) x x₀ x :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  set P := SkeinsOnBranes.Disc.planeEquiv with hP
  set b := index x with hb
  set c := index x₀ with hc
  set w := extChartAt (𝓡∂ 2) x x with hw
  have hev : ∀ᶠ u in 𝓝[range (𝓡∂ 2)] w, P u ∈ transDomain b c ∧
      (extChartAt (𝓡∂ 2) x₀ ∘ (extChartAt (𝓡∂ 2) x).symm) u =
        P.symm (transMap b c (P u)) := by
    have hmem : ((extChartAt (𝓡∂ 2) x).symm ⁻¹' (extChartAt (𝓡∂ 2) x₀).source) ∈
        𝓝[range (𝓡∂ 2)] w := by
      have hnh : (extChartAt (𝓡∂ 2) x₀).source ∈ 𝓝 x :=
        (isOpen_extChartAt_source x₀).mem_nhds (by rwa [extChartAt_source])
      have h := extChartAt_preimage_mem_nhdsWithin (I := 𝓡∂ 2) (s := univ) (x := x)
        (by rwa [nhdsWithin_univ])
      simpa [hw] using h
    have htgt : (extChartAt (𝓡∂ 2) x).target ∈ 𝓝[range (𝓡∂ 2)] w :=
      extChartAt_target_mem_nhdsWithin x
    filter_upwards [hmem, htgt, self_mem_nhdsWithin] with u hu hut hur
    rw [mem_preimage, extChartAt_source] at hu
    have hv : ((𝓡∂ 2).symm u) ∈ ((chart b).symm ≫ₕ chart c).source := by
      rw [extChartAt, OpenPartialHomeomorph.extend_target] at hut
      exact ⟨hut.1, hu⟩
    obtain ⟨h1, h2⟩ := trans_spec hv
    have hp : toComplex ((𝓡∂ 2).symm u) = P u := by
      have h := (𝓡∂ 2).right_inv hur
      simp only [modelWithCornersEuclideanHalfSpace_toFun] at h
      rw [hP, SkeinsOnBranes.Disc.planeEquiv_apply, planeCoord_apply, toComplex, h]
    rw [hp] at h1 h2
    refine ⟨h1, ?_⟩
    show (chart c ((chart b).symm ((𝓡∂ 2).symm u))).val = _
    refine P.injective ?_
    rw [ContinuousLinearEquiv.apply_symm_apply, ← h2, hP,
      SkeinsOnBranes.Disc.planeEquiv_apply, planeCoord_apply]
    rfl
  have hwr : w ∈ range (𝓡∂ 2) := extChartAt_target_subset_range x (mem_extChartAt_target x)
  obtain ⟨hwdom, hweq⟩ := hev.self_of_nhdsWithin hwr
  have hd : HasFDerivAt (transMap b c) (fderiv ℂ (transMap b c) (P w)) (P w) :=
    ((differentiableOn_transMap b c).differentiableAt
      ((isOpen_transDomain b c).mem_nhds hwdom)).hasFDerivAt
  set h := fderiv ℂ (transMap b c) (P w) with hh
  have hG : HasFDerivAt (fun u => P.symm (transMap b c (P u)))
      ((P.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        ((h.restrictScalars ℝ).comp (P : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ))) w :=
    P.symm.hasFDerivAt.comp w ((hd.restrictScalars ℝ).comp w P.hasFDerivAt)
  have hF := (hG.hasFDerivWithinAt (s := range (𝓡∂ 2))).congr_of_eventuallyEq
    (hev.mono fun u hu => hu.2) hweq
  rw [tangentCoordChange_def, hF.fderivWithin ((𝓡∂ 2).uniqueDiffOn w hwr)]
  have e : (((P.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
      ((h.restrictScalars ℝ).comp (P : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ))) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      (P.symm.toLinearEquiv : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ₗ
        ((h.restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ∘ₗ
          (P.symm.toLinearEquiv.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ) :=
    LinearMap.ext fun _ => rfl
  have hI : h Complex.I = Complex.I * h 1 := by
    have h' := map_smul h Complex.I (1 : ℂ)
    rwa [smul_eq_mul, smul_eq_mul, mul_one] at h'
  have hdet : LinearMap.det ((h.restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
      Complex.normSq (h 1) := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, hI, Complex.normSq_apply]
  rw [e, LinearMap.det_conj, hdet]
  exact Complex.normSq_nonneg _

/-- The complex orientation of the sphere. -/
def orientation : Manifold.Orientation (𝓡∂ 2) (OnePoint ℂ) where
  toFun _ := SkeinsOnBranes.halfPlaneFrame.orientation
  locally_const x₀ := by
    filter_upwards [(chartAt (EuclideanHalfSpace 2) x₀).open_source.mem_nhds
      (_root_.mem_chart_source _ x₀)] with x hx
    have hx₀ : x ∈ (extChartAt (𝓡∂ 2) x₀).source := by rwa [extChartAt_source]
    have hxx : x ∈ (extChartAt (𝓡∂ 2) x).source := mem_extChartAt_source x
    let L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { (tangentCoordChange (𝓡∂ 2) x x₀ x).toLinearMap with
        invFun := tangentCoordChange (𝓡∂ 2) x₀ x x
        left_inv := fun v => by
          show tangentCoordChange (𝓡∂ 2) x₀ x x (tangentCoordChange (𝓡∂ 2) x x₀ x v) = v
          rw [tangentCoordChange_comp ⟨⟨hxx, hx₀⟩, hxx⟩, tangentCoordChange_self hxx]
        right_inv := fun v => by
          show tangentCoordChange (𝓡∂ 2) x x₀ x (tangentCoordChange (𝓡∂ 2) x₀ x x v) = v
          rw [tangentCoordChange_comp ⟨⟨hx₀, hxx⟩, hx₀⟩, tangentCoordChange_self hx₀] }
    refine ⟨L, fun v => rfl, ?_⟩
    refine (Orientation.map_eq_iff_det_pos SkeinsOnBranes.halfPlaneFrame.orientation L
      (by simp)).2 ?_
    exact lt_of_le_of_ne (det_tangentCoordChange_nonneg hx) (LinearEquiv.isUnit_det' L).ne_zero.symm

end ContactCurves.SkeinScheme.SphereSurface
