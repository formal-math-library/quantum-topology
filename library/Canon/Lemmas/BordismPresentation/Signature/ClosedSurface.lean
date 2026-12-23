/-
Closed surfaces over the plane.
-/
import Canon.Lemmas.Bordism.ClosedBordism

/-!
# Closed surfaces over the plane

A closed oriented surface as a bordism between manifolds without points.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismPresentation.SignatureLayer

open BordismB
open BordismB.ClosedOrientedManifold (empty)

/-- A closed oriented surface over the plane, as a bordism between manifolds without points. -/
def closedOfManifold (M : ClosedOrientedManifold 2) : BordismB (empty 1) (empty 1) :=
  BordismB.ofClosed (Manifold.OverHalfSpace 2 M.carrier)
    (Manifold.OverHalfSpace.orientation 2 M.orientation)

/-- The identity of the points of a surface over the plane. -/
def closedOfManifoldDiffeomorph (M : ClosedOrientedManifold 2) :
    M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡∂ (1 + 1)⟯ (closedOfManifold M).carrier :=
  Manifold.OverHalfSpace.diffeomorph 2 M.carrier ∞

/-- The identity of the points preserves the orientations, in both directions. -/
theorem preserves_closedOfManifoldDiffeomorph (M : ClosedOrientedManifold 2) :
    M.orientation.Preserves (closedOfManifold M).orientation (closedOfManifoldDiffeomorph M) ∧
      (closedOfManifold M).orientation.Preserves M.orientation
        (closedOfManifoldDiffeomorph M).symm :=
  ⟨(Manifold.ModelChange.preserves_equiv (h := Manifold.chartAt_mem_source_expChart 2 M.carrier)
      (Manifold.contMDiffOn_expChart 2 1) (Manifold.contMDiffOn_expChart_symm 2 1) M.orientation :),
    (Manifold.ModelChange.preserves_equiv_symm
      (h := Manifold.chartAt_mem_source_expChart 2 M.carrier)
      (Manifold.contMDiffOn_expChart 2 1) (Manifold.contMDiffOn_expChart_symm 2 1) M.orientation :)⟩

end BordismPresentation.SignatureLayer
