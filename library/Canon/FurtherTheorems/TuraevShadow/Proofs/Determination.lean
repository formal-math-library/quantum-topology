/-
A closed oriented 3-manifold is determined by any of its shadows.
-/
import Canon.FurtherTheorems.TuraevShadow.Proofs.Determination.Homeomorphism
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic.Widening.CheckContinuity
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs

/-!
# A shadow determines the 3-manifold

A PL homeomorphism of the shadows of two compact oriented 4-manifolds that keeps the gleams of the
regions gives PL homeomorphic 4-manifolds, and so homeomorphic smoothed boundaries.

## Main results

* `FurtherTheorems.ShadowExistence.exists_homeomorphPreserves_of_gleam`.
-/

open Geometry Geometry.SimplicialComplex
open scoped Manifold

noncomputable section

namespace FurtherTheorems.ShadowExistence

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]
  {W : SimplicialComplex ℝ E} {W' : SimplicialComplex ℝ F} {oW : W.Orientation 4}
  {oW' : W'.Orientation 4}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {h : (W.boundary 4).space ≃ₜ M}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) 1 M'] {o' : Manifold.Orientation (𝓡 3) M'}
  {h' : (W'.boundary 4).space ≃ₜ M'}

/-- **A shadow determines the 3-manifold.**  If a PL homeomorphism of two shadows keeps the gleams
of the regions, the smoothed boundaries of their 4-manifolds are homeomorphic with their
orientations. -/
theorem exists_homeomorphPreserves_of_gleam (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (hW' : W'.IsCombinatorialManifoldWithBoundary 4) (hs : oW.IsBoundarySmoothing h o)
    (hs' : oW'.IsBoundarySmoothing h' o') {X : SimplicialComplex ℝ E} {X' : SimplicialComplex ℝ F}
    (e : PLEquiv X X') (hX : IsFlatSimpleSubpolyhedron X.space W.space)
    (hWX : PolyhedronCollapses W.space X.space) (hX' : IsFlatSimpleSubpolyhedron X'.space W'.space)
    (hWX' : PolyhedronCollapses W'.space X'.space)
    (hgl : ∀ x : X.space, (x : E) ∈ discPoints X.space →
      ∀ (L : RegionLineField oW X.space (regionAt X.space x))
        (L' : RegionLineField oW' X'.space (regionAt X'.space (e.toEquiv x))),
        L.gleam = L'.gleam) :
    ∃ f : M ≃ₜ M', o.HomeomorphPreserves o' f := by
  obtain ⟨Φ, hΦ, -⟩ := (gleam_eq_and_exists_plEquiv_proved W oW hW X.space hX hWX).2
    W' oW' X X' e hW' rfl hX' hWX' hgl
  exact exists_homeomorphPreserves_of_isPreservedBy hW hW' hs hs' Φ hΦ

end FurtherTheorems.ShadowExistence
