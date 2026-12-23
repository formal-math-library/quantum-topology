/-
The total writhe of an oriented link diagram, as the number of positive crossings minus the
number of negative crossings.
-/
import Canon.Diagram.Basic

/-!
# The total writhe of an oriented link diagram

Every crossing of an oriented link diagram is positive or negative, and has the local writhe `+1`
or `-1` accordingly.  The writhe of the diagram, also called its total writhe, is the sum of the
local writhes of its crossings: the number of positive crossings minus the number of negative
crossings.

## Main definitions

* `Diagram.PD.totalWrithe D o`: the total writhe `n₊ - n₋` of the oriented diagram `(D, o)`.
-/

namespace Diagram

namespace PD

/-- The writhe (total writhe) `w(D)` of an oriented link diagram `(D, o)`: the sum over the
crossings `c` of the local writhe `w(c)`, which is `+1` when `c` is a positive crossing and `-1`
when `c` is a negative crossing; that is, the number `n₊` of positive crossings minus the number
`n₋` of negative crossings.

See more: cdm-vassiliev-book p.22
See more: cdm-vassiliev-book p.22
Convention: a crossing is positive or negative according to its sign `Diagram.PD.sign`, which is 1 or -1 at every crossing, so this is the sum of the signs, `Diagram.PD.writhe`; any number of components is allowed, and the empty diagram has writhe 0; a diagram is a code `Diagram.PD` with an orientation. -/
def totalWrithe (D : PD) (o : D.Orientation) : ℤ :=
  ((Finset.univ.filter fun c : D.Crossing => D.sign o c = 1).card : ℤ) -
    ((Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card : ℤ)

end PD

end Diagram
