import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.CellMap
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.Pinned

/-!
# Adjoints for edges over a diagonal

For a map `s : Y ⟶ X` of bisimplicial spaces with a section `Δ`, an edge of `Y` which starts on
the diagonal up to a path and whose image is degenerate up to paths has, in the pinned space, a
unit and a counit on either side, and the other side has degenerate image again.

## Main definitions

* `HigherCat.Bridge.IsFreeDegenerate`, `HigherCat.Bridge.HasDiagonalAdjoints`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

variable {X Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- A point of level `(1, 0)` lies in the component of a degenerate one. -/
def IsFreeDegenerate (f : levelPoint Y 1) : Prop :=
  ∃ z : levelPoint Y 0, SSet.π₀.mk f = SSet.π₀.mk (pointSimplex 1 z)

/-- Pinned edges starting on the diagonal with degenerate image have units and counits with the
triangle identities on both sides, the other side having degenerate image. -/
def HasDiagonalAdjoints (s : Y ⟶ X) (Δ : X ⟶ Y) : Prop :=
  ∀ (h : IsPinned (pinned Y)) (q : levelPoint (pinned Y) 1),
    IsFreeDegenerate (mapPoint s (mapPoint (pinnedι Y) q)) →
    (∃ w : levelPoint X 0, SSet.π₀.mk (levelMap (SimplexCategory.δ (1 : Fin 2))
      (mapPoint (pinnedι Y) q)) = SSet.π₀.mk (mapPoint Δ w)) →
    (∃ (ω : levelPoint (pinned Y) 4)
      (a : h.Cell (edgeOf (pinned Y) ω 1 2) (edgeOf (pinned Y) ω 3 4))
      (b : h.Cell (edgeOf (pinned Y) ω 0 1) (edgeOf (pinned Y) ω 2 3)) (_ : IsIso a) (_ : IsIso b)
      (η : h.Cell (edgeOf (pinned Y) ω 1 1) (edgeOf (pinned Y) ω 1 3))
      (ε : h.Cell (edgeOf (pinned Y) ω 0 2) (edgeOf (pinned Y) ω 2 2)),
      h.IsTriangleData a b η ε ∧ SSet.π₀.mk (edgeOf (pinned Y) ω 1 2) = SSet.π₀.mk q ∧
        IsFreeDegenerate (mapPoint s (mapPoint (pinnedι Y) (edgeOf (pinned Y) ω 2 3)))) ∧
    ∃ (ω : levelPoint (pinned Y) 4)
      (a : h.Cell (edgeOf (pinned Y) ω 1 2) (edgeOf (pinned Y) ω 3 4))
      (b : h.Cell (edgeOf (pinned Y) ω 0 1) (edgeOf (pinned Y) ω 2 3)) (_ : IsIso a) (_ : IsIso b)
      (η : h.Cell (edgeOf (pinned Y) ω 1 1) (edgeOf (pinned Y) ω 1 3))
      (ε : h.Cell (edgeOf (pinned Y) ω 0 2) (edgeOf (pinned Y) ω 2 2)),
      h.IsTriangleData a b η ε ∧ SSet.π₀.mk (edgeOf (pinned Y) ω 2 3) = SSet.π₀.mk q ∧
        IsFreeDegenerate (mapPoint s (mapPoint (pinnedι Y) (edgeOf (pinned Y) ω 1 2)))

end HigherCat.Bridge
