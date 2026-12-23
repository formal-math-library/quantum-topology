/-
The cells of the states of an oriented code and of its code with fixed slots: colours and circles.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.CodeSmoothing
import Canon.Lemmas.ClarkMorrisonWalker.StateSurfaceColours
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StateCircles
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StateColours

/-!
# Colours and circles of cells at a state

A circle without marks or a side of a mark of a state of an oriented code has the colour, and lies
on the circle of the state, of its point in the code with fixed slots.

## Main results

* `Export.stateColour_cell`: colours of cells;
* `Export.stateCircle_cell`: circles of cells.
-/

noncomputable section

open Sum
open Canon.LinkHomology (MarkedPoint PointColouring IsColoured)

attribute [local instance]
  ClarkMorrisonWalker.DisorientedSmoothing.circleFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sourceFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sinkFintype

namespace Export

variable (P : Diagram.PD) (o : P.Orientation) {s : P.State} {B : Finset P.Crossing}
  (hB : ∀ c, c ∈ B ↔ s c = true)

/-- The point of a cell of a state. -/
def cellPoint : (P.disorientedSmoothing o s).Circle ⊕ (P.disorientedSmoothing o s).Mark × Bool →
    P.Dart ⊕ Fin P.loops
  | inl C => P.pieceRep o s (inl C)
  | inr (m, b) => inl (P.markDart o s ((P.markEquiv o s).symm m, b)).1

/-- The point of a cell lies on the cell of the code with fixed slots. -/
theorem liesOn_cellPoint
    (a : (P.disorientedSmoothing o s).Circle ⊕ (P.disorientedSmoothing o s).Mark × Bool) :
    Canon.ClarkMorrisonWalker.LiesOn (P.toLinkDiagram o) B
      ((P.codeDartPoint o).symm (cellPoint P o a))
      (Sum.map (P.codeRelabelling o hB).circle (Prod.map (P.codeRelabelling o hB).mark id) a) := by
  rcases a with C | ⟨m, b⟩
  · refine (P.cellLiesOn_iff o hB _ (inl C)).2 ?_
    rw [Equiv.apply_symm_apply]
    exact Diagram.PD.liesOn_pieceRep _
  · have h := P.slotDart_markSlot o hB ((P.markEquiv o s).symm m) b
    have e : (P.codeDartPoint o).symm (cellPoint P o (inr (m, b))) =
        inl (Canon.ClarkMorrisonWalker.markSlot (P.toLinkDiagram o) B
          (P.codeMark o hB ((P.markEquiv o s).symm m)) b) :=
      congrArg inl ((P.slotDart o).symm_apply_eq.2 h.symm)
    rw [e]
    exact Canon.ClarkMorrisonWalker.liesOn_markSlot
      (P.codeMark o hB ((P.markEquiv o s).symm m), b)

/-- **A cell has the colour of its point.** -/
theorem stateColour_cell {k : PointColouring (P.toLinkDiagram o)}
    (hk : IsColoured (P.toLinkDiagram o)
      (Finset.univ.filter fun c => (P.toLinkDiagram o).isPositive c = false) k)
    (a : (P.disorientedSmoothing o s).Circle ⊕ (P.disorientedSmoothing o s).Mark × Bool) :
    Canon.ClarkMorrisonWalker.stateColour k B
        (Sum.map (P.codeRelabelling o hB).circle (Prod.map (P.codeRelabelling o hB).mark id) a) =
      P.endColour o s (fun q => k ((P.codeDartPoint o).symm q)) a := by
  refine (Canon.ClarkMorrisonWalker.stateColour_eq hk (liesOn_cellPoint P o hB a)).trans ?_
  rcases a with C | ⟨m, b⟩ <;> rfl

/-- **A cell lies on the circle of its point.** -/
theorem stateCircle_cell
    (hD : (Canon.VirtualTangleDiagram.ofLinkDiagram (P.toLinkDiagram o)).IsPlanar)
    (a : (P.disorientedSmoothing o s).Circle ⊕ (P.disorientedSmoothing o s).Mark × Bool) :
    Canon.ClarkMorrisonWalker.stateCircle hD
        (Sum.map (P.codeRelabelling o hB).circle (Prod.map (P.codeRelabelling o hB).mark id) a) =
      Canon.UnorientedVirtualTangleDiagram.closedCircleOf hD B
        ((P.codeDartPoint o).symm (cellPoint P o a)) :=
  Canon.ClarkMorrisonWalker.stateCircle_eq (liesOn_cellPoint P o hB a)

end Export

end
