/-
Integral homology spheres have surgery presentations with diagonal unit linking matrix.
-/
import Canon.Kirby.Surgery
import Canon.Manifold.OrientedHomeomorphic
import Canon.Manifold3.IntegralHomologySphere

/-!
# Diagonal unit presentations of homology spheres
-/

open scoped Manifold ContDiff
open Metric

namespace Export

/-- A closed connected oriented 3-manifold `M` with the integral homology of the 3-sphere is
orientation-preservingly homeomorphic to surgery on a framed link in the 3-sphere whose linking
matrix is diagonal with every diagonal entry `1` or `-1`; in the equivalent wording, the link is
algebraically split and each of its framings is `1` or `-1`.

Catalogue: qt-thm-w-export-exists-ispresentedby-diagonal-units
Convention: manifolds are smooth, the homeomorphism is not asked to be smooth; both wordings of the condition on the link are asserted; the sphere is oriented as the boundary of the 4-ball; the link may be empty. -/
theorem exists_isPresentedBy_diagonal_units (M : BordismB.ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] (hM : M.IsIntegralHomologySphere) :
    ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (w : Fin n → ℤ),
      (∀ i, w i = 1 ∨ w i = -1) ∧ L.toLink.linkingMatrix L.framing = Matrix.diagonal w ∧
        L.toLink.IsAlgebraicallySplit ∧ (∀ i, L.framing i = 1 ∨ L.framing i = -1) ∧
        ∃ N : BordismB.ClosedOrientedManifold 3,
          Kirby.IsSurgery L N.carrier N.orientation ∧
            ∃ h : N.carrier ≃ₜ M.carrier, N.orientation.HomeomorphPreserves M.orientation h :=
  sorry

end Export
