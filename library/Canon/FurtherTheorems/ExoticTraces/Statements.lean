/-
The interiors of two homeomorphic knot traces: statement.
-/
import Canon.Kirby.KnotTrace
import Canon.Knot.DoubleTwist
import Canon.Knot.Pretzel
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The interiors of the `(-1)`-traces of `-5₂` and `P(3, -3, -8)`

* `FurtherTheorems.ExoticTraces.interior_knotTrace_fiveTwo_pretzel_exotic`: the interiors of the two
  traces are homeomorphic open smooth 4-manifolds that are not diffeomorphic (Ren–Willis).

The interior of a smooth manifold with boundary is an open subset of it, and with the restrictions
of the charts it is a smooth manifold without boundary.
-/

open scoped Manifold ContDiff
open Metric TopologicalSpace

namespace FurtherTheorems.ExoticTraces

/-- **The interiors of `X₋₁(-5₂)` and `X₋₁(P(3, -3, -8))` are exotic.**  Knots `-5₂` and
`P(3, -3, -8)` exist, and for every such pair of knots both have `(-1)`-traces, compact smooth
4-manifolds with boundary.  The interiors `U₁` and `U₂` of every two such traces `X₁` and `X₂` are
open 4-manifolds, that is, connected smooth manifolds without boundary that are not compact; they
are homeomorphic, and there is no diffeomorphism between them, whatever is asked of orientations.

Catalogue: qt-thm-w-part-ren-willis-exotic-traces-1
See more: ren-willis-khovanov-homology-exotic p.2
Convention: `-5₂` is `J(2, -3)`, the positive chirality of `5₂`; in the pretzel knot positive entries are right-handed half twists; framings are measured against the Seifert framing; diffeomorphisms need not keep orientations. -/
theorem interior_knotTrace_fiveTwo_pretzel_exotic :
    (∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsDoubleTwist 2 (-3) K) ∧
    (∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsPretzel [3, -3, -8] K) ∧
    ∀ K₁ K₂ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsDoubleTwist 2 (-3) K₁ → Knot.IsPretzel [3, -3, -8] K₂ →
      (∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 4) X)
        (_ : IsManifold (𝓡∂ 4) ∞ X) (o : Manifold.Orientation (𝓡∂ 4) X),
        Kirby.IsKnotTrace K₁ (-1) X o) ∧
      (∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 4) X)
        (_ : IsManifold (𝓡∂ 4) ∞ X) (o : Manifold.Orientation (𝓡∂ 4) X),
        Kirby.IsKnotTrace K₂ (-1) X o) ∧
      ∀ (X₁ : Type) [TopologicalSpace X₁] [ChartedSpace (EuclideanHalfSpace 4) X₁]
        [IsManifold (𝓡∂ 4) ∞ X₁] (o₁ : Manifold.Orientation (𝓡∂ 4) X₁)
        (X₂ : Type) [TopologicalSpace X₂] [ChartedSpace (EuclideanHalfSpace 4) X₂]
        [IsManifold (𝓡∂ 4) ∞ X₂] (o₂ : Manifold.Orientation (𝓡∂ 4) X₂),
        Kirby.IsKnotTrace K₁ (-1) X₁ o₁ → Kirby.IsKnotTrace K₂ (-1) X₂ o₂ →
          ∃ (U₁ : Opens X₁) (U₂ : Opens X₂),
            (U₁ : Set X₁) = (𝓡∂ 4).interior X₁ ∧ (U₂ : Set X₂) = (𝓡∂ 4).interior X₂ ∧
            (ConnectedSpace U₁ ∧ BoundarylessManifold (𝓡∂ 4) U₁ ∧ NoncompactSpace U₁) ∧
            (ConnectedSpace U₂ ∧ BoundarylessManifold (𝓡∂ 4) U₂ ∧ NoncompactSpace U₂) ∧
            Nonempty (U₁ ≃ₜ U₂) ∧ IsEmpty (U₁ ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ U₂) :=
  sorry

end FurtherTheorems.ExoticTraces
