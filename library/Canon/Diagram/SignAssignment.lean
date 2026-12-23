/-
Sign assignments on the crossings of a link diagram, after Batson and Seed.
-/
import Canon.Diagram.Basic
import Mathlib.Algebra.Group.Int.Units

/-!
# Sign assignments of a link diagram

A sign assignment gives each crossing of a diagram a sign so that, along every arc, the sign
changes exactly when the arc is over at both of its ends or under at both of its ends.  An
alternating diagram has the constant assignment `1`; a connected diagram has exactly two.

## Main definition

* `Diagram.PD.IsSignAssignment D s`: the function `s` is a sign assignment of `D`.
-/

namespace Diagram

namespace PD

/-- A sign assignment of a link diagram: a choice `s c = ±1` of a sign at every crossing such
that the product of the signs at the two ends of every arc is `-1` when the arc lies on the over
strand at both ends or on the under strand at both ends, and `1` when it is over at one end and
under at the other.  An arc with both ends at one crossing is subject to the same condition.

See more: batson-seed-link-splitting-spectral p.7
Convention: the condition is read at every dart `d` with the other end `D.edge d` of its arc, so it does not use an orientation; the signs are units of `ℤ`; components without crossings impose nothing. -/
def IsSignAssignment (D : PD) (s : D.Crossing → ℤˣ) : Prop :=
  ∀ d : D.Dart, s d.1 * s (D.edge d).1 = if D.isOver d = D.isOver (D.edge d) then -1 else 1

instance (D : PD) (s : D.Crossing → ℤˣ) : Decidable (D.IsSignAssignment s) :=
  inferInstanceAs (Decidable (∀ _, _ = _))

end PD

end Diagram
