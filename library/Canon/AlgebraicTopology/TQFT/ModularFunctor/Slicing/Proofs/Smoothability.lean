/-
Every piecewise linear 3-manifold has a smoothing.
-/
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Slicing
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.LinkCone
import Canon.Lemmas.TopManifold.Basic.Basic
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.Smoothing

/-!
# Smoothings of piecewise linear 3-manifolds

## Main results

* `ComplementaryLemmas.exists_isSmoothing`: every compact piecewise linear 3-manifold has a smoothing.
-/

open Manifold
open scoped Manifold ContDiff

namespace ComplementaryLemmas

/-- Every compact piecewise linear 3-manifold, possibly with boundary, has a smoothing. -/
theorem exists_isSmoothing {M : Type} [TopologicalSpace M] (P : PLManifold 3 M) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace 3) M, P.IsSmoothing := by
  have h := Canon.GluingSpines.isTopologicalManifoldWithBoundary_of_links
    P.isCombinatorialManifoldWithBoundary
  have := h.t2Space
  have := h.secondCountable
  exact Manifold3.exists_compatibleSmoothing
    ((TopManifold.isTopologicalManifold_of_forall_exists_chart h.exists_chart).of_homeomorph
      P.homeo) (spaceTriangulation P)

end ComplementaryLemmas
