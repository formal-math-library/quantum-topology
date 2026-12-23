/-
Positive link diagrams.
-/
import Canon.Diagram.Basic

/-!
# Positive diagrams

An oriented link diagram is positive when all of its crossings are positive.

## Main definitions

* `Diagram.PD.IsPositive`: every crossing of an oriented diagram is positive.
-/

namespace Diagram

namespace PD

/-- An oriented diagram is positive when all of its crossings are positive, that is, when every
crossing has local writhe `+1` in the sense of `Diagram.PD.sign`.  A diagram without crossings is
positive.  Positive knots and links, those with a positive diagram, are `Knot.IsPositive`. -/
def IsPositive (D : PD) (o : D.Orientation) : Prop :=
  ∀ c : D.Crossing, D.sign o c = 1

instance (D : PD) (o : D.Orientation) : Decidable (D.IsPositive o) := by
  unfold IsPositive; infer_instance

end PD

end Diagram
