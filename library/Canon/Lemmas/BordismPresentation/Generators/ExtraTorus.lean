/-
Bordisms between bordisms with a 3-torus added as a component.
-/
import Canon.Bordism.TwoClass
import Canon.Lemmas.Bordism.SolidTorus
import Canon.Lemmas.Bordism.TwoAddClosed
import Canon.Lemmas.Topology.UnitInterval

/-!
# Bordisms with a 3-torus added

A bordism between bordisms to which a 3-torus is added as a component of its own has the same
faces and is not connected.

## Main definitions

* `BordismPresentation.GeneratorsWitnesses.IsOnePiece a`: every representative of a class is
  connected.

## Main results

* `BordismPresentation.GeneratorsWitnesses.exists_not_isOnePiece`: next to every class in one
  piece there is one which is not.
-/

open BordismB

open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.GeneratorsWitnesses

variable {X Y : ClosedOrientedManifold 1} {S T : BordismB X Y}

/-- The class `a` is *in one piece*: all its representatives are connected. -/
def IsOnePiece (a : TwoBordism.Class S T) : Prop :=
  ∀ W : TwoBordism S T, TwoBordism.Class.mk W = a → ConnectedSpace W.carrier

/-- With the 3-torus added no bordism is in one piece. -/
theorem not_isOnePiece_withThreeTorus (W : TwoBordism S T) [Nonempty W.carrier] :
    ¬ IsOnePiece (TwoBordism.Class.mk
      (W.addClosed SolidTorus.ThreeTorus SolidTorus.threeTorusOrientation)) := fun h =>
  not_connectedSpace_sum W.carrier SolidTorus.ThreeTorus (h _ rfl)

/-- Next to every class in one piece there is one which is not, with the same faces. -/
theorem exists_not_isOnePiece {a : TwoBordism.Class S T} (h : IsOnePiece a) :
    ∃ b : TwoBordism.Class S T, ¬ IsOnePiece b := by
  obtain ⟨W, hW⟩ := Quotient.exists_rep a
  have := (h W hW).toNonempty
  exact ⟨_, not_isOnePiece_withThreeTorus W⟩

end BordismPresentation.GeneratorsWitnesses
