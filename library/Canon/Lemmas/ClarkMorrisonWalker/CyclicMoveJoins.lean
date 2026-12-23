/-
The joins of the surfaces of the cyclic closed third move.
-/
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveSurfaces

/-!
# The joins of the surfaces of the cyclic closed third move

Saddles join every dart with itself, and the joins of an interaction through the ends of the hole
are those of the nested arcs.
-/

namespace ClarkMorrisonWalker.CyclicClosure

open BarNatan Sum Diagram TableLabels

/-- The marks of a state of a closed diagram are finitely many, computably. -/
instance (X : OrientedTangleDiagram []) (a : Fin X.numCrossings → Bool) :
    Fintype (X.toCode.1.StateMark X.toCode.2 a) :=
  @instFintypeProd _ _ (Subtype.fintype fun c => IsDisoriented X a c) _

/-- A saddle of the first side is a surface of a table of joins. -/
theorem saddle₀_eq (a b : frame₀.toCode.1.State) :
    frame₀.toCode.1.saddleSurface frame₀.toCode.2 a b =
      PD.stateSurface (frame₀.toCode.1.isSeamPairing_saddleMate _ a b) (dartJoin sameDart) :=
  congrArg (PD.stateSurface _) (dartJoin_self loops₀)

/-- A saddle of the second side is a surface of a table of joins. -/
theorem saddle₁_eq (a b : frame₁.toCode.1.State) :
    frame₁.toCode.1.saddleSurface frame₁.toCode.2 a b =
      PD.stateSurface (frame₁.toCode.1.isSeamPairing_saddleMate _ a b) (dartJoin sameDart) :=
  congrArg (PD.stateSurface _) (dartJoin_self loops₁)

end ClarkMorrisonWalker.CyclicClosure
