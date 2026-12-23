/-
Integral homology spheres as surgeries on algebraically split links with framings one and minus one,
up to oriented homeomorphism.
-/
import Canon.Kirby.Surgery
import Canon.Manifold.OrientedHomeomorphic
import Canon.Manifold3.IntegralHomologySphere

/-!
# Homology spheres as unit-framed surgeries, up to homeomorphism
-/

open scoped Manifold ContDiff
open Metric

namespace Export

/-- For every oriented integral homology 3-sphere `M` there is a link `L` in the 3-sphere with
integer framings such that (1) distinct components have linking number zero, (2) every framing is
`1` or `-1`, and surgery on `L` gives a manifold `N` with an orientation-preserving homeomorphism
onto `M`.

Catalogue: qt-thm-w-export-exists-splitlink-integralsurgery
Convention: manifolds are smooth, the homeomorphism is not asked to be smooth; the sphere is oriented as the boundary of the 4-ball; links are smooth, possibly empty, a framing being the linking number of a component with its parallel. -/
theorem exists_splitLink_integralSurgery (M : BordismB.ClosedOrientedManifold 3)
    (hM : M.IsIntegralHomologySphere) :
    ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      (∀ i j, i ≠ j → L.toLink.sphereLinkingNumber i j = 0) ∧ L.toLink.IsAlgebraicallySplit ∧
        (∀ i, L.framing i = 1 ∨ L.framing i = -1) ∧
        ∃ N : BordismB.ClosedOrientedManifold 3,
          Kirby.IsSurgery L N.carrier N.orientation ∧
            ∃ h : N.carrier ≃ₜ M.carrier, N.orientation.HomeomorphPreserves M.orientation h :=
  sorry

end Export
