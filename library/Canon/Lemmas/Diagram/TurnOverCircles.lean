/-
The circles of the states of a diagram turned over.
-/
import Canon.Lemmas.Diagram.AlternatingStateGraph
import Canon.Lemmas.Diagram.CableCircles
import Canon.Lemmas.Diagram.TurnOverDirections

/-!
# Circles of a diagram turned over

The code `Diagram.PD.turnOver D` is the diagram `D` seen from the other side of the sphere: the
dart `a` of a crossing takes the name `-a`, and every crossing is changed.  The smoothing of a
state is the same curve system seen from the other side, so the circles of a state of `D` are the
circles of the same state of `D.turnOver`.

## Main definitions

* `Diagram.PD.turnOverCircle`: the circles of a state, as circles of the same state of the diagram
  turned over.

## Main results

* `Diagram.PD.turnOverCircle_dartCircle`, `Diagram.PD.turnOverCircle_loopCircle`: the circle
  through a dart goes to the circle through the reflected dart, and a component without crossings
  to itself.
-/

namespace Diagram

namespace PD

/-- Two darts lie on one circle of a state exactly when the reflected darts lie on one circle of
the same state of the diagram turned over. -/
theorem turnOver_circleSetoid_iff (D : PD) (s : D.State) (d d' : D.Dart) :
    StateCircles.circleSetoid D.edge (D.smooth s) d d' ↔
      StateCircles.circleSetoid D.turnOver.edge (D.turnOver.smooth s) (D.turnOverDart d)
        (D.turnOverDart d') :=
  StateCircles.circleSetoid_equiv_iff D.turnOverDart
    (fun x => (D.turnOver_edge_turnOverDart x).symm)
    (fun x => (D.turnOver_smooth_turnOverDart s x).symm) d d'

/-- The circles of a state of a diagram, as the circles of the same state of the diagram turned
over: the circle through a dart goes to the circle through the reflected dart, and a component
without crossings to itself. -/
def turnOverCircle (D : PD) (s : D.State) : D.Circle s ≃ D.turnOver.Circle s :=
  (D.circleEquiv s).trans
    ((Equiv.sumCongr (Quotient.congr D.turnOverDart (D.turnOver_circleSetoid_iff s))
      (Equiv.refl _)).trans (D.turnOver.circleEquiv s).symm)

/-- The circle through a dart is, in the diagram turned over, the circle through the reflected
dart. -/
theorem turnOverCircle_dartCircle (D : PD) (s : D.State) (d : D.Dart) :
    D.turnOverCircle s (D.dartCircle s d) = D.turnOver.dartCircle s (D.turnOverDart d) := by
  rw [turnOverCircle, Equiv.trans_apply, Equiv.trans_apply, circleEquiv_dartCircle]
  exact D.turnOver.circleEquiv_symm_inl s (D.turnOverDart d)

/-- A component without crossings is the same circle in the diagram turned over. -/
theorem turnOverCircle_loopCircle (D : PD) (s : D.State) (l : Fin D.loops) :
    D.turnOverCircle s (D.loopCircle s l) = D.turnOver.loopCircle s l :=
  rfl

end PD

end Diagram
