/-
The strips of the upper ball of a state map and the bigons between them.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.StateMap

/-!
# Strips of the upper ball

The gap after an edge is at the band of the edge, and lies on one strip of the parabolic part
above the plane.  Such a strip follows the link straight over the crossings from one undercrossing
to the next, so it joins two gaps.  It runs between the upper faces of the two edges at either of
its gaps.  A white face that is cut down to a bigon by every full compression joins the strips at
its two gaps.

## Main definitions

* `SkeinStructure.Guts.StateMap.upperPartner`: the other gap of the strip at a gap.
* `SkeinStructure.Guts.StateMap.BigonPartner`: the edges of a bigon of every full compression.
* `SkeinStructure.Guts.StateMap.facePair`: the upper faces beside the strip at a gap.
* `SkeinStructure.Guts.StateMap.HasJoinedStrips`: strips on the same upper faces are joined
  through bigons.
-/

noncomputable section

open Equiv Equiv.Perm Canon Canon.UnorientedDiagram

namespace SkeinStructure.Guts.StateMap

variable (D : Canon.UnorientedDiagram)

/-- Opposite slots face their bands alike. -/
theorem facesBand_add_two {D : Canon.UnorientedDiagram} (z : Fin D.numCrossings × Fin 4) :
    D.FacesBand (z.1, z.2 + 2) ↔ D.FacesBand z := by
  obtain ⟨c, s⟩ := z
  fin_cases s <;> simp [FacesBand]

/-- Across the band and back: a slot and the one at the other end of its band on the same side. -/
def bandSwap : Perm (Fin D.numCrossings × Fin 4) :=
  Function.Involutive.toPerm (D.arcPartner true) (D.arcPartner_arcPartner true)

/-- Along the link, read at the slots facing the bands: straight through a crossing and over the
edge behind it. -/
def straight : Perm (Fin D.numCrossings × Fin 4) :=
  ((bandSwap D).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 2))).trans
    (D.edge.trans (bandSwap D))

/-- The edge before the other gap of the strip at the gap after an edge. -/
def upperPartner : Perm (Slot D) :=
  LinkDiagram.firstReturnPerm (straight D) D.FacesBand * overBand D

/-- The two edges make a bigon in every full compression: they lie on one white face, the circle
of each is the one at the far end of the band of the other, and no other edge of the face at the
circle of the second stands in for it. -/
structure BigonPartner (g h : Slot D) : Prop where
  /-- They lie on one face. -/
  sameCycle : (faceWalk D).SameCycle g h
  /-- The circle of the second is the far one of the first. -/
  lo_eq : lo D h = lo D (faceWalk D g)
  /-- The circle of the first is the far one of the second. -/
  lo_next_eq : lo D (faceWalk D h) = lo D g
  /-- The second is the only edge of the face at its circle. -/
  unique : ∀ z, (faceWalk D).SameCycle g z → lo D z = lo D h → z = h

/-- One step between two gaps: along a strip or across a bigon. -/
def StripStep (g h : Slot D) : Prop :=
  h = upperPartner D g ∨ BigonPartner D g h

/-- The graph of nodes of the upper ball. -/
def upperGraph : SimpleGraph (Quotient (SameCycle.setoid (facePerm D)) × D.Side) :=
  SimpleGraph.fromRel fun u v => ∃ a, u = node D a ∧ v = parent D a

/-- The upper face of an edge. -/
def upperFace (g : Slot D) : (upperGraph D).ConnectedComponent :=
  (upperGraph D).connectedComponentMk (node D g)

/-- The upper faces beside the strip at the gap after an edge. -/
def facePair (g : Slot D) : Sym2 (upperGraph D).ConnectedComponent :=
  s(upperFace D g, upperFace D (faceWalk D g))

/-- Two strips on the same two upper faces are joined by strips and bigons. -/
def HasJoinedStrips : Prop :=
  ∀ g h, facePair D g = facePair D h → Relation.EqvGen (StripStep D) g h

variable {D}

/-- The straight step at a slot. -/
theorem straight_apply (x : Fin D.numCrossings × Fin 4) :
    straight D x = D.arcPartner true
      (D.edge ((D.arcPartner true x).1, (D.arcPartner true x).2 + 2)) :=
  rfl

end SkeinStructure.Guts.StateMap

end
