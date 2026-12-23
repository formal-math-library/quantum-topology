/-
A surface with boundary as a polarised manifold.
-/
import Canon.FieldTheory.BVBFV.PolarisedManifold
import Canon.Lemmas.Lasagna.PlanarPants
import Canon.Lemmas.Manifold.Orientation.BoundaryOrientation
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A planar surface with boundary

The disc less two open discs, with the boundary charts restricted from the surface, is a polarised
manifold with `d = 2`.  At a point of its boundary some linear function of the plane has non-zero
derivative along the boundary.

## Main results

* `BVBFV.PlanarSurface.surface`: the polarised manifold.
* `BVBFV.PlanarSurface.exists_deriv_ne_zero`
-/

open Module Manifold Set Lasagna.PlanarPants
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.PlanarSurface

/-- The surface is charted by the half-plane, its dimension written as that of the boundary plus
one. -/
@[instance_reducible] def surfaceChartedSpace : ChartedSpace (EuclideanHalfSpace (1 + 1)) Pants :=
  Lasagna.PlanarPants.chartedSpace

attribute [local instance] surfaceChartedSpace

/-- It is a manifold. -/
theorem isManifold_surface : IsManifold (𝓡∂ (1 + 1)) ∞ Pants :=
  Lasagna.PlanarPants.isManifold

attribute [local instance] isManifold_surface

/-- The boundary of the surface. -/
abbrev Edge : Type := (𝓡∂ 2).boundary Pants

/-- The charts of the boundary are those of the surface, restricted. -/
@[instance_reducible] def edgeChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 1)) Edge :=
  Manifold.BoundaryChart.boundaryChartedSpace 2 Pants

attribute [local instance] edgeChartedSpace

/-- The boundary is a manifold. -/
theorem isManifold_edge : IsManifold (𝓡 1) ∞ Edge :=
  Manifold.BoundaryChart.isManifold_boundary 2 Pants

attribute [local instance] isManifold_edge

/-- The boundary is compact. -/
theorem compactSpace_edge : CompactSpace Edge := by
  have hc : Continuous fun z : Pants => (z : ℂ) := continuous_subtype_val
  have h : IsClosed ((𝓡∂ 2).boundary Pants) := by
    rw [show (𝓡∂ 2).boundary Pants = {z : Pants | ‖(z : ℂ)‖ = 1} ∪
        ({z : Pants | ‖(z : ℂ)‖ = 1 / 6} ∪ {z : Pants | ‖(z : ℂ) + 3 / 8‖ = 1 / 16}) from
      Set.ext fun z => (mem_boundary_iff z)]
    exact (isClosed_eq hc.norm continuous_const).union
      ((isClosed_eq hc.norm continuous_const).union
        (isClosed_eq (hc.add continuous_const).norm continuous_const))
  exact isCompact_iff_compactSpace.1 h.isCompact

/-- The boundary has an orientation with outward normal first. -/
theorem exists_orientation : ∃ o : Manifold.Orientation (𝓡 1) Edge,
    o.IsBoundary Subtype.val Lasagna.PlanarPants.orientation :=
  @Manifold.Orientation.exists_isBoundary_subtypeVal 1 _ Pants _ surfaceChartedSpace
    isManifold_surface edgeChartedSpace isManifold_edge
    (Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 2 Pants)
    Lasagna.PlanarPants.orientation

/-- The inclusion of the boundary is smooth. -/
theorem contMDiff_edge : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (Subtype.val : Edge → Pants) :=
  Manifold.BoundaryChart.contMDiff_subtypeVal (n := 2) _
    (Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 2 Pants)

/-- The surface with a part of its boundary in the `A`-representation. -/
def surface (s : Set Edge) (hs : IsClopen s) : PolarisedManifold 1 where
  M := Pants
  orientation := Lasagna.PlanarPants.orientation
  N := Edge
  compactN := compactSpace_edge
  boundaryOrientation := exists_orientation.choose
  incl := Subtype.val
  smooth_incl := contMDiff_edge
  isBoundary := exists_orientation.choose_spec
  aPart := s
  isClopen_aPart := hs

/-- The point `1` of the boundary. -/
def point : Edge :=
  ⟨⟨1, by simp [PlanarDomain.mem_region, centre, holeRadius, Fin.forall_fin_two]; norm_num⟩,
    (mem_boundary_iff _).2 (Or.inl (by simp))⟩

/-- The unit vector of the boundary there. -/
def direction : TangentSpace (𝓡 1) point := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

/-- The boundary as a curve in the plane is smooth. -/
theorem contMDiff_plane : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun y : Edge => ((y : Pants) : ℂ) :=
  contMDiff_val.comp contMDiff_edge

/-- **A linear function with non-zero derivative along the boundary.** -/
theorem exists_deriv_ne_zero : ∃ L : ℂ →L[ℝ] ℝ,
    mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun y : Edge => L ((y : Pants) : ℂ)) point direction ≠ (0 : ℝ) := by
  let v : ℂ := mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun y : Edge => ((y : Pants) : ℂ)) point direction
  have hd : mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun y : Edge => ((y : Pants) : ℂ)) point =
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (Subtype.val : Pants → ℂ) point.1).comp
        (mfderiv (𝓡 1) (𝓡∂ 2) (Subtype.val : Edge → Pants) point) :=
    mfderiv_comp point ((contMDiff_val _).mdifferentiableAt (by simp))
      ((contMDiff_edge _).mdifferentiableAt (by simp))
  have hv : v ≠ 0 := by
    intro h
    simp only [v, hd] at h
    have h1 : mfderiv (𝓡 1) (𝓡∂ 2) (Subtype.val : Edge → Pants) point direction = 0 :=
      (bijective_mfderiv_val point.1).1 (h.trans (map_zero _).symm)
    have h2 : direction = 0 :=
      exists_orientation.choose_spec.2.2.2.1 point (h1.trans (map_zero _).symm)
    have h3 := congrArg (fun w : EuclideanSpace ℝ (Fin 1) => w 0) h2
    simp only [direction, EuclideanSpace.single, PiLp.single_apply] at h3
    exact one_ne_zero (h3.trans rfl)
  refine ⟨innerSL ℝ v, ?_⟩
  rw [show (fun y : Edge => innerSL ℝ v ((y : Pants) : ℂ)) =
      innerSL ℝ v ∘ fun y : Edge => ((y : Pants) : ℂ) from rfl,
    mfderiv_comp point (innerSL ℝ v).differentiableAt.mdifferentiableAt
      ((contMDiff_plane _).mdifferentiableAt (by simp)), mfderiv_eq_fderiv,
    ContinuousLinearMap.fderiv]
  show inner ℝ v v ≠ (0 : ℝ)
  exact inner_self_ne_zero.2 hv

end BVBFV.PlanarSurface

end
