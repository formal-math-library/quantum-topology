/-
The arcs of a sliced link diagram satisfy Euler's formula for the sphere.
-/
import Canon.Lemmas.Diagram.SlicedDarts
import Canon.Lemmas.Diagram.Raw.Flows

/-!
# The code of a sliced link diagram is planar

A sliced link diagram is a picture in the plane, so the arcs that are read off it can be drawn
on the sphere: the faces they cut out number two more than the crossings in every connected
piece.  This is obtained from `Diagram.Sliced.exists_potential_edgeFun`, by which every integer
flow on the arcs is the coboundary of a function on the faces, and from the criterion
`Diagram.faceCount_eq_of_flows`.

* `Diagram.Sliced.faceCount_edgeFun`: the arcs of a sliced link diagram satisfy Euler's formula
  for the sphere.
* `Diagram.Sliced.toPD_eq`: the code of a word, by a case distinction that does not count faces.
-/

namespace Diagram

namespace Sliced

variable {w : List (List Elementary)}

/-- **Euler's formula for a sliced link diagram.**  The arcs read off a sliced link diagram cut
the sphere into two more faces than there are crossings, for each connected piece. -/
theorem faceCount_edgeFun (hw : IsSliced w 0 0) (h₁ : ∀ d, edgeFun w (edgeFun w d) = d)
    (h₂ : ∀ d, edgeFun w d ≠ d) :
    faceCount (edgeFun w) h₁ = (dartEnds w).length / 4 + 2 * pieceCount (edgeFun w) := by
  refine faceCount_eq_of_flows _ h₁ h₂ fun z hz hc => ?_
  obtain ⟨g, hg1, hg2⟩ := exists_potential_edgeFun hw z hz hc
  refine ⟨fun d => (g d : ℚ), fun d => congrArg (Int.cast : ℤ → ℚ) (hg1 d), fun d => ?_⟩
  rw [hg2 d, Int.cast_sub]

/-- **The code of a word without Euler's count.**  In the definition of `toPD` the planarity of
the arcs is part of the condition under which a word gets its code; by `faceCount_edgeFun` it
follows from the other parts, so the code is also given by the case distinction on those alone.
Closed computations are run through this form, in which the faces are never counted. -/
theorem toPD_eq : toPD = fun w : List (List Elementary) =>
    if h : IsSliced w 0 0 ∧ (∀ d, edgeFun w (edgeFun w d) = d) ∧ ∀ d, edgeFun w d ≠ d then
      haveI : Fact (IsPlanarPairing (edgeFun w)) :=
        ⟨⟨h.2.1, faceCount_edgeFun h.1 h.2.1 h.2.2⟩⟩
      { numCrossings := (dartEnds w).length / 4
        edge := edgeFun w
        edge_edge := h.2.1
        edge_ne := h.2.2
        isOver := PD.overOfOdd fun c => isNegEnd w ((dartEnds w).getD (4 * c.val) (0, false, 0))
        isOver_rot := PD.overOfOdd_rot _
        loops := ((leaders w).filter fun g => (orbit w g).all fun x => !isCrossEnd w x).length }
    else
      { numCrossings := 0
        edge := fun d => d.1.elim0
        edge_edge := fun d => d.1.elim0
        edge_ne := fun d => d.1.elim0
        isOver := PD.overOfOdd fun _ => false
        isOver_rot := PD.overOfOdd_rot _
        loops := 0 } := by
  funext w
  by_cases h : IsSliced w 0 0 ∧ (∀ d, edgeFun w (edgeFun w d) = d) ∧ ∀ d, edgeFun w d ≠ d
  · rw [toPD, dif_pos ⟨h.1, h.2.1, h.2.2, h.2.1, faceCount_edgeFun h.1 h.2.1 h.2.2⟩, dif_pos h]
  · rw [toPD, dif_neg fun h' => h ⟨h'.1, h'.2.1, h'.2.2.1⟩, dif_neg h]

end Sliced

end Diagram
