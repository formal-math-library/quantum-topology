/-
Exotic knot traces: statements.
-/
import Canon.Kirby.KnotTrace
import Canon.Knot.DoubleTwist
import Canon.Knot.Pretzel
import Canon.Knot.SliceKnot
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The `(-1)`-traces of `-5₂` and `P(3, -3, -8)`

The statements of Akbulut's exotic pair of knot traces, as reproved by Ren and Willis: the two
traces are homeomorphic and not diffeomorphic.

The knot `-5₂` of Ren and Willis is the chirality of `5₂` whose crossings in the alternating
diagram are positive, the one of maximal Thurston–Bennequin number `1`; in the signs of
`Knot.IsDoubleTwist`, for which `J(2, -1)` is the right-handed trefoil, it is `J(2, -3)`.  In
`Knot.IsPretzel` positive entries are right-handed half twists; with these signs the
`(-1)`-surgeries on `J(2, -3)` and on `P(3, -3, -8)` agree, as the diagrams of Ren and Willis
require.
-/

open scoped Manifold ContDiff
open Metric

namespace Kirby

/-- **The traces `X₋₁(-5₂)` and `X₋₁(P(3, -3, -8))` are homeomorphic.**  Knots `-5₂` and
`P(3, -3, -8)` exist, and for every such pair of knots both have `(-1)`-traces and every
`(-1)`-trace of the first is homeomorphic to every `(-1)`-trace of the second.

Catalogue: qt-thm-w-the-knot-traces-of-5-2-and-p-3-3-8-with-framing
First proved or stated (we believe): Akbulut (1991), An exotic 4-manifold.
See more: ren-willis-khovanov-homology-exotic p.2
Convention: `-5₂` is `J(2, -3)`, the positive chirality of `5₂`; in the pretzel knot positive entries are right-handed half twists; framings are measured against the Seifert framing. -/
theorem knotTrace_fiveTwo_pretzel_homeomorphic :
    (∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsDoubleTwist 2 (-3) K) ∧
    (∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsPretzel [3, -3, -8] K) ∧
    ∀ K₁ K₂ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsDoubleTwist 2 (-3) K₁ → Knot.IsPretzel [3, -3, -8] K₂ →
      (∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 4) X)
        (_ : IsManifold (𝓡∂ 4) 1 X) (o : Manifold.Orientation (𝓡∂ 4) X),
        IsKnotTrace K₁ (-1) X o) ∧
      (∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 4) X)
        (_ : IsManifold (𝓡∂ 4) 1 X) (o : Manifold.Orientation (𝓡∂ 4) X),
        IsKnotTrace K₂ (-1) X o) ∧
      ∀ (X₁ : Type) [TopologicalSpace X₁] [ChartedSpace (EuclideanHalfSpace 4) X₁]
        [IsManifold (𝓡∂ 4) 1 X₁] (o₁ : Manifold.Orientation (𝓡∂ 4) X₁)
        (X₂ : Type) [TopologicalSpace X₂] [ChartedSpace (EuclideanHalfSpace 4) X₂]
        [IsManifold (𝓡∂ 4) 1 X₂] (o₂ : Manifold.Orientation (𝓡∂ 4) X₂),
        IsKnotTrace K₁ (-1) X₁ o₁ → IsKnotTrace K₂ (-1) X₂ o₂ → Nonempty (X₁ ≃ₜ X₂) :=
  sorry

/-- **The exotic pair of traces of `-5₂` and `P(3, -3, -8)`.**  The `(-1)`-traces of the knots
`-5₂` and `P(3, -3, -8)`, compact smooth 4-manifolds with boundary, exist, are homeomorphic and
are not diffeomorphic, whatever is asked of orientations; `P(3, -3, -8)` is slice.

Catalogue: qt-thm-w-renwillis-exotic-pair-of-1-traces-of-5-2-and-p-3
First proved or stated (we believe): Akbulut (1991), An exotic 4-manifold; Akbulut (1991), A fake compact contractible 4-manifold.
See more: ren-willis-khovanov-homology-exotic p.2
Convention: `-5₂` is `J(2, -3)`, the positive chirality of `5₂`; in the pretzel knot positive entries are right-handed half twists; framings are measured against the Seifert framing; diffeomorphisms are smooth up to the boundary and need not keep orientations. -/
theorem knotTrace_fiveTwo_pretzel_exotic :
    (∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsDoubleTwist 2 (-3) K) ∧
    (∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsPretzel [3, -3, -8] K) ∧
    (∀ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsPretzel [3, -3, -8] K → Knot.IsSlice K) ∧
    ∀ K₁ K₂ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsDoubleTwist 2 (-3) K₁ → Knot.IsPretzel [3, -3, -8] K₂ →
      (∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 4) X)
        (_ : IsManifold (𝓡∂ 4) 1 X) (o : Manifold.Orientation (𝓡∂ 4) X),
        IsKnotTrace K₁ (-1) X o) ∧
      (∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 4) X)
        (_ : IsManifold (𝓡∂ 4) 1 X) (o : Manifold.Orientation (𝓡∂ 4) X),
        IsKnotTrace K₂ (-1) X o) ∧
      ∀ (X₁ : Type) [TopologicalSpace X₁] [ChartedSpace (EuclideanHalfSpace 4) X₁]
        [IsManifold (𝓡∂ 4) 1 X₁] (o₁ : Manifold.Orientation (𝓡∂ 4) X₁)
        (X₂ : Type) [TopologicalSpace X₂] [ChartedSpace (EuclideanHalfSpace 4) X₂]
        [IsManifold (𝓡∂ 4) 1 X₂] (o₂ : Manifold.Orientation (𝓡∂ 4) X₂),
        IsKnotTrace K₁ (-1) X₁ o₁ → IsKnotTrace K₂ (-1) X₂ o₂ →
          Nonempty (X₁ ≃ₜ X₂) ∧ IsEmpty (X₁ ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ X₂) :=
  sorry

end Kirby
