/-
The complex orientation of a Riemann surface with boundary.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.BorderedOrientation

/-!
# The complex orientation of a Riemann surface with boundary

## Main definition

* `SkeinCount.BorderedRiemannSurface.orientation S`: the orientation of `S` by its complex
  coordinates.
-/

open Module
open scoped Manifold

noncomputable section

namespace SkeinCount

/-- The basis `1, i` of the plane of the model half-plane, for its complex coordinate
`v 1 + i v 0`: the direction along the boundary, followed by the one into the surface. -/
def planeBasis : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
    ((Equiv.swap 0 1).trans (finCongr finrank_euclideanSpace_fin.symm))

/-- The **complex orientation** of a Riemann surface `S` with boundary: at every point, boundary
points included, the basis `1, i` of the tangent space for the complex coordinate of a chart is
positive.  At a boundary point it consists of a vector along the boundary, with the surface on its
left, and a vector into the surface.

See more: standard textbooks -/
def BorderedRiemannSurface.orientation (S : Type*) [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] :
    Manifold.Orientation (𝓡∂ 2) S where
  toFun _ := planeBasis.orientation
  locally_const x₀ := by
    filter_upwards [chart_source_mem_nhds (EuclideanHalfSpace 2) x₀] with x hx
    refine ⟨Manifold.coordChangeEquiv (I := 𝓡∂ 2) (mem_chart_source _ x) hx, fun _ => rfl, ?_⟩
    exact (Orientation.map_eq_iff_det_pos planeBasis.orientation _ (by simp)).2
      (det_tangentCoordChange_pos (mem_chart_source _ x) hx)

end SkeinCount
