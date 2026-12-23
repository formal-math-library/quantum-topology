/-
Shadows of closed oriented 3-manifolds: statement.
-/
import Canon.Manifold.OrientedHomeomorphic
import Canon.Topology.PiecewiseLinear.Collapse
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.BoundarySmoothing
import Canon.Topology.PiecewiseLinear.Shadow.Gleam
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Every closed oriented 3-manifold has a shadow

A shadow of a closed oriented 3-manifold `M` is a simple polyhedron without boundary, locally flat
in the interior of a compact oriented PL 4-manifold that collapses onto it and has boundary `M`.

* `FurtherTheorems.TuraevShadow.exists_shadow_and_homeomorph_of_gleam_eq`: shadows exist, and a shadow
  with its gleams determines the 3-manifold.
-/

open Geometry Geometry.SimplicialComplex
open scoped Manifold ContDiff

namespace FurtherTheorems.TuraevShadow

/-- **Every closed oriented 3-manifold has a shadow** (Turaev).  Let `M` be a closed oriented
3-manifold.

(1) There is a compact oriented PL 4-manifold `W` whose boundary is `M`, with its orientation, and
which collapses onto a simple polyhedron `X` without boundary that is locally flat in its interior.

(2) For every such `W` and `X`, the polyhedron `X` with the gleams that `W` induces on its regions
determines `M`: if `M'` is the oriented boundary of a compact oriented PL 4-manifold `W'` that
collapses in the same way onto a copy of `X` with the same gleam on each region (every region has
exactly one), then there is an orientation-preserving homeomorphism from `M` to `M'`.

Catalogue: qt-thm-w-part-turaev-shadow-state-sum-1
Convention: 3-manifolds are smooth, no restriction in dimension 3, and `∂W` is identified with `M` by an oriented smoothing; `M` is nonempty, as a simple polyhedron is; in (2) `X` and its copy are the polyhedra of complexes `T` and `T'` related by a PL homeomorphism `e`. -/
theorem exists_shadow_and_homeomorph_of_gleam_eq (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [Nonempty M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) :
    (∃ (n : ℕ) (W : SimplicialComplex ℝ (Fin n → ℝ)) (oW : W.Orientation 4)
      (h : (W.boundary 4).space ≃ₜ M) (X : Set (Fin n → ℝ)),
      W.IsCombinatorialManifoldWithBoundary 4 ∧ oW.IsBoundarySmoothing h o ∧
        IsFlatSimpleSubpolyhedron X W.space ∧ PolyhedronCollapses W.space X) ∧
    ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]
      (W : SimplicialComplex ℝ E) (oW : W.Orientation 4) (h : (W.boundary 4).space ≃ₜ M)
      (M' : Type) [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
      [IsManifold (𝓡 3) ∞ M'] (o' : Manifold.Orientation (𝓡 3) M')
      (W' : SimplicialComplex ℝ F) (oW' : W'.Orientation 4) (h' : (W'.boundary 4).space ≃ₜ M')
      (T : SimplicialComplex ℝ E) (T' : SimplicialComplex ℝ F) (e : PLEquiv T T'),
      W.IsCombinatorialManifoldWithBoundary 4 → oW.IsBoundarySmoothing h o →
      IsFlatSimpleSubpolyhedron T.space W.space → PolyhedronCollapses W.space T.space →
      W'.IsCombinatorialManifoldWithBoundary 4 → oW'.IsBoundarySmoothing h' o' →
      IsFlatSimpleSubpolyhedron T'.space W'.space → PolyhedronCollapses W'.space T'.space →
      (∀ x : T.space, (x : E) ∈ discPoints T.space →
        ∀ (L : RegionLineField oW T.space (regionAt T.space x))
          (L' : RegionLineField oW' T'.space (regionAt T'.space (e.toEquiv x))),
          L.gleam = L'.gleam) →
      ∃ f : M ≃ₜ M', o.HomeomorphPreserves o' f :=
  sorry

end FurtherTheorems.TuraevShadow
