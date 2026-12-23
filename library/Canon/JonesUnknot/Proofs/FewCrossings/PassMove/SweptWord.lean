import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.SignedWord

/-!
# Words of moved runs

A knot diagram is read as the cyclic word of the visits to its crossings. When the knot runs over
some crossings in a row, this run can be taken off and laid over any row of edges. The crossings
it passed are lost and every edge that it passes now gives a new one. This file names the Gauss
diagrams of such words.

## Main definitions

* `RefinedNotions.PassMove.IsOfWord`: a Gauss diagram on one circle with a given word.
* `RefinedNotions.PassMove.IsRun`: a run over some crossings and the visits to follow.
* `RefinedNotions.PassMove.sweptWord`: the word when the run is laid over the edges at some slots.
-/

open Canon

namespace RefinedNotions.PassMove

/-- `G` is the Gauss diagram on one circle whose ends follow the cyclic word `l`, where `e` names
the arrows and `s` gives the signs by name. -/
structure IsOfWord {ι : Type*} [DecidableEq ι] (G : GaussDiagram) (l : List (ι × Bool))
    (s : ι → Bool) (e : Fin G.numArrows → ι) : Prop where
  nodup : l.Nodup
  injective : Function.Injective e
  mem_iff : ∀ v, v ∈ l ↔ v.1 ∈ Set.range e
  isPositive_eq : ∀ a, G.isPositive a = s (e a)
  next_eq : ∀ v, Prod.map e id (G.next v) = l.formPerm (Prod.map e id v)
  numCircles_eq : G.numCircles = 1

variable (D : LinkDiagram)

/-- The diagram is one circle, which runs over the crossings `run` and then goes through the visits
`rest` back to the beginning. -/
structure IsRun (run : List (Fin D.numCrossings)) (rest : List (Fin D.numCrossings × Bool)) :
    Prop where
  ne_nil : run ≠ []
  nodup : (run.map (·, true) ++ rest).Nodup
  mem : ∀ v, v ∈ run.map (·, true) ++ rest
  next_eq : D.gaussDiagram.next = (run.map (·, true) ++ rest).formPerm
  numCircles_eq : D.gaussDiagram.numCircles = 1

/-- The visit under the moved run next to the slot `x`, if the run passes there. -/
def lowerVisit (X : List (Fin D.numCrossings × Fin 4)) (x : Fin D.numCrossings × Fin 4) :
    List ((Fin D.numCrossings ⊕ Fin D.numCrossings × Fin 4) × Bool) :=
  if x ∈ X then [(.inr x, false)] else []

/-- The word when the run is laid so that it passes over the edges at the slots `X` in this order,
each time next to the slot. The new crossings are named by the slots. -/
def sweptWord (run : List (Fin D.numCrossings)) (rest : List (Fin D.numCrossings × Bool))
    (X : List (Fin D.numCrossings × Fin 4)) :
    List ((Fin D.numCrossings ⊕ Fin D.numCrossings × Fin 4) × Bool) :=
  X.map (fun x => (.inr x, true)) ++ rest.flatMap fun v =>
    lowerVisit D X (v.1, D.inSlot v.1 v.2) ++ (if v.1 ∈ run then [] else [(.inl v.1, v.2)]) ++
      lowerVisit D X (v.1, D.outSlot v.1 v.2)

/-- The signs of the crossings when the run is moved. It passes each slot with the crossing of the
slot on its right, so the new crossing is positive where the other strand leaves that crossing. -/
def sweptSign : Fin D.numCrossings ⊕ Fin D.numCrossings × Fin 4 → Bool :=
  Sum.elim D.isPositive D.isOutgoing

end RefinedNotions.PassMove
