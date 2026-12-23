/-
The directions of a diagram turned over.
-/
import Canon.Lemmas.Diagram.TurnOver

/-!
# Directions of a diagram turned over

The code `Diagram.PD.turnOver D` is the diagram `D` seen from the other side of the sphere: the
dart `a` of a crossing takes the name `-a`, and every crossing is changed.  A direction of `D` is a
direction of `D.turnOver`, with the same signs of the crossings.

## Main definitions

* `Diagram.PD.Orientation.turnOver`: the direction of the diagram turned over.

## Main results

* `Diagram.PD.turnOver_sign`: turning an oriented diagram over keeps the sign of every crossing.
-/

namespace Diagram

namespace PD

/-- The direction of a diagram, as a direction of the diagram turned over: the strand leaves the
crossing at the dart `-a` of the diagram turned over exactly when it leaves at the dart `a`. -/
def Orientation.turnOver {D : PD} (o : D.Orientation) : D.turnOver.Orientation where
  out d := o.out (d.1, -d.2)
  out_edge d := by
    have h := o.out_edge (d.1, -d.2)
    simpa using h
  out_opp d := by
    have h := o.out_opp (d.1, -d.2)
    have h2 : -(d.2 + 2) = -d.2 + 2 := by
      have key : ∀ i : ZMod 4, -(i + 2) = -i + 2 := by decide
      exact key d.2
    simpa [opp, h2] using h
  loopDir := o.loopDir

/-- The direction of the diagram turned over at the reflected dart is the direction at the
dart. -/
theorem Orientation.turnOver_out_turnOverDart {D : PD} (o : D.Orientation) (d : D.Dart) :
    o.turnOver.out (D.turnOverDart d) = o.out d := by
  simp [Orientation.turnOver, turnOverDart]

/-- Turning an oriented diagram over keeps the sign of every crossing: the picture is reflected
and the crossing is changed. -/
theorem turnOver_sign (D : PD) (o : D.Orientation) (c : D.Crossing) :
    D.turnOver.sign o.turnOver c = D.sign o c := by
  have h1 : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
  have h2 : D.isOver (c, 3) = D.isOver (c, 1) := by
    rw [D.isOver_eq c 3]
    simp [oddOver]
  have h3 : (-1 : ZMod 4) = 3 := by decide
  have key : ∀ a b x : Bool, (if ((a == !b) != !x) = true then (1 : ℤ) else -1) =
      if ((a == b) != x) = true then 1 else -1 := by decide
  simp only [sign, oddOver, Orientation.turnOver, neg_zero, h3, h1, h2]
  exact key _ _ _

end PD

end Diagram
