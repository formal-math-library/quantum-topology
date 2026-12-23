/-
The arcs of a drawn link and those of the record of its mirror image.
-/
import Canon.Bridge.Proofs.KhRTwo.Compare
import Canon.Lemmas.FoamCategories.KhRTwo.Grading

/-!
# Dictionaries of arcs

The record of the mirror image of a drawn link has the same crossings and arcs, so the circles of
a resolution of the drawn link are those of a state of the record.

## Main definitions

* `KhRTwo.mirrorState`: the state that smoothes the crossings in the same way.
* `KhRTwo.ArcDictionary`: the correspondence of the crossings, the arcs and the circles.

This file contains helper definitions only.
-/

noncomputable section

open FoamCat FoamCat.KhRTwo GlFoam Set
open Canon.LinkHomology (signedDot MarkedPoint markedCircle)

namespace KhRTwo

set_option maxSynthPendingDepth 3

open scoped Classical in
/-- The state of the record of the mirror image that smoothes the crossings as `r` does. -/
def mirrorState {X : DrawnLink}
    (σ : Fin X.diagram.numCrossings ≃ Fin (mirrorDrawn X).diagram.numCrossings)
    (r : X.diagram.State) : Finset (Fin (mirrorDrawn X).diagram.numCrossings) :=
  Finset.univ.filter fun x => (r (σ.symm x) : ℕ) = 0 ↔ X.diagram.IsPositive (σ.symm x)

/-- The slot of the mirror image at a corner of a crossing: the corners are numbered anticlockwise
from the lower left, the slots from the tail of the lower strand. -/
def cornerSlot (positive : Prop) [Decidable positive] (k : Fin 4) : Fin 4 :=
  if positive then k else k - 1

/-- The pieces of a ladder at its corners, anticlockwise from the lower left. -/
def cornerPiece : Fin 4 → Fin 8 :=
  ![0, 1, 6, 7]

open scoped Classical in
set_option genInjectivity false in
/-- The correspondence between the crossings, arcs and circles of a drawn link and those of the
record of its mirror image. -/
structure ArcDictionary (X : DrawnLink) where
  /-- The crossings. -/
  cross : Fin X.diagram.numCrossings ≃ Fin (mirrorDrawn X).diagram.numCrossings
  /-- They lie at the same places. -/
  isAt_iff : ∀ c x, IsAt X c x ↔ x = cross c
  /-- Their signs are opposite. -/
  isPositive_cross : ∀ c, (mirrorDrawn X).diagram.isPositive (cross c) = true ↔
    ¬X.diagram.IsPositive c
  /-- The marked point on a segment. -/
  mark : Fin X.diagram.numEdges → MarkedPoint (mirrorDrawn X).diagram.toUnorientedDiagram
  /-- It lies over the segment. -/
  signedDot_mark : ∀ e, X.diagram.IsPlain e → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ q,
    IsOver (mirrorDrawn X) q
      (X.chart (AffineMap.lineMap (X.diagram.tail e) (X.diagram.head e) s)) →
    signedDot ℤ (mirrorDrawn X) q = signedDot ℤ (mirrorDrawn X) (mark e)
  /-- Every marked point is on the circles of a segment. -/
  exists_mark : ∀ q, ∃ e, X.diagram.IsPlain e ∧ ∀ B, markedCircle (mark e) B = markedCircle q B
  /-- The circle of a thin segment of a resolution. -/
  circle : ∀ r, {e : Fin (X.diagram.resolution r).numEdges //
    (X.diagram.resolution r).thickness e = 1} →
      (mirrorDrawn X).diagram.toUnorientedDiagram.Circle (mirrorState cross r)
  /-- The circles are those of the resolution. -/
  isCircleMap : ∀ r, IsCircleMap (circle r)
  /-- The circle of a segment is that of its marked point. -/
  circle_of_plain : ∀ r e e₀, X.diagram.pieceAt r e.1 = .inl e₀ →
    circle r e = markedCircle (mark e₀) (mirrorState cross r)
  /-- The circle at a corner of a crossing is that of its slot. -/
  circle_of_corner : ∀ r e c k, X.diagram.pieceAt r e.1 = .inr (c, cornerPiece k) →
    circle r e = (mirrorDrawn X).diagram.toUnorientedDiagram.circleThrough (mirrorState cross r)
      (cross c, cornerSlot (X.diagram.IsPositive c) k)
  /-- The pigments that follow the winding colour. -/
  colour : ∀ r, Fin (X.diagram.resolution r).numEdges → Finset (Fin 2)
  /-- They form a colouring. -/
  isColouring : ∀ r, (X.diagram.resolution r).IsColouring (colour r)
  /-- Their sign on a segment is that of the winding colour. -/
  pigmentSign_colour : ∀ r e e₀, X.diagram.pieceAt r e = .inl e₀ →
    pigmentSign (colour r) e =
      if Canon.LinkHomology.windingColour (mirrorDrawn X) (mark e₀) then -1 else 1

end KhRTwo

end
