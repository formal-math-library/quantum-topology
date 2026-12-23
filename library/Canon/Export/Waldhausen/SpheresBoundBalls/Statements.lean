/-
Irreducible open subsets have smooth spheres bounding smooth balls: statement.
-/
import Canon.Manifold.Orientation
import Canon.Manifold3.Irreducible
import Canon.Manifold3.SmoothHandlebody
import Canon.Manifold3.SmoothIrreducible

/-!
# Spheres in irreducible open subsets

Smoothly embedded 2-spheres are `Manifold3.IsSmoothlyEmbeddedSphere`, smoothly embedded closed
3-balls are smooth handlebodies of genus `0`, and the boundary of a ball is its frontier.
-/

open scoped Manifold ContDiff

namespace Export

/-- Let `N` be an oriented smooth 3-manifold and `O` an open subset.

1. If the manifold `O` is smoothly irreducible, then every smoothly embedded sphere of `N` contained in `O` bounds a smoothly embedded
   closed ball of `N` contained in `O`.
2. The same conclusion holds if `O` is irreducible as a topological 3-manifold, every bicollared
   sphere in it bounding a ball.

Catalogue: qt-thm-w-export-spheresboundballs-of-isirreducible
Convention: the second part adds the topological sense of irreducible, which is equivalent to the smooth one for 3-manifolds; an embedded smooth sphere is a smooth surface homeomorphic to the 2-sphere, which on surfaces is the same as diffeomorphic. -/
theorem spheresBoundBalls_of_isIrreducible {N : Type} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (o : Manifold.Orientation (𝓡 3) N) (O : TopologicalSpace.Opens N) :
    (Manifold3.IsSmoothlyIrreducible O →
        ∀ S : Set N, S ⊆ O → Manifold3.IsSmoothlyEmbeddedSphere S →
          ∃ B : Set N, Manifold3.IsSmoothHandlebody 0 B ∧ B ⊆ O ∧ frontier B = S) ∧
      (Manifold3.IsIrreducible O →
        ∀ S : Set N, S ⊆ O → Manifold3.IsSmoothlyEmbeddedSphere S →
          ∃ B : Set N, Manifold3.IsSmoothHandlebody 0 B ∧ B ⊆ O ∧ frontier B = S) :=
  sorry

end Export
