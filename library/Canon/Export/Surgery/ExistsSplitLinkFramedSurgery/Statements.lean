/-
Integral homology spheres as surgeries on algebraically split links with framings one and minus one,
up to oriented diffeomorphism.
-/
import Canon.Kirby.Surgery
import Canon.Manifold.OrientedDiffeomorphic
import Canon.Manifold3.IntegralHomologySphere

/-!
# Homology spheres as unit-framed surgeries, up to diffeomorphism
-/

open scoped Manifold ContDiff
open Metric

namespace Export

/-- Every oriented integral homology 3-sphere `M` is, up to orientation-preserving diffeomorphism,
the result of surgery on a framed link `L` in the 3-sphere which is algebraically split and has
all framings equal to `1` or `-1`.  The number `d` of components may be zero.

Catalogue: qt-thm-w-export-exists-splitlink-framedsurgery
Convention: manifolds are smooth; the sphere is oriented as the boundary of the 4-ball, and the result `N` of surgery is any oriented manifold related to `L` by `Kirby.IsSurgery`; links are smooth, a framing being the linking number of a component with its parallel. -/
theorem exists_splitLink_framedSurgery (M : BordismB.ClosedOrientedManifold 3)
    (hM : M.IsIntegralHomologySphere) :
    ∃ (d : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) d),
      L.toLink.IsAlgebraicallySplit ∧ (∀ i, L.framing i = 1 ∨ L.framing i = -1) ∧
        ∃ N : BordismB.ClosedOrientedManifold 3,
          Kirby.IsSurgery L N.carrier N.orientation ∧
            N.orientation.Diffeomorphic M.orientation :=
  sorry

end Export
