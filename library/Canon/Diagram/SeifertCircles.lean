/-
The number of Seifert circles of an oriented link diagram.
-/
import Canon.Diagram.SeifertResolution

/-!
# The number of Seifert circles

Smoothing every crossing of an oriented link diagram compatibly with the directions of its strands
turns the diagram into disjoint oriented circles, the Seifert circles.  Their number bounds the
braid index of the link from above and is, minimised over all diagrams, equal to it.

## Main definitions

* `Diagram.PD.numSeifertCircles D o`: the number of Seifert circles of the oriented code `(D, o)`.
-/

namespace Diagram

namespace PD

/-- The number `s(D)` of Seifert circles of an oriented link diagram: the number of circles left
when each crossing is replaced by the smoothing that respects the orientation
(`Diagram.PD.seifertResolution`).  A component without crossings is a Seifert circle by itself, and
the empty diagram has none.

See more: birman-brendle-braids-survey p.17
See more: birman-brendle-braids-survey p.14
Convention: a diagram is an oriented code `(D, o)`; the circles are counted on the code, components without crossings included, so the count does not see how the circles lie in the plane. -/
def numSeifertCircles (D : PD) (o : D.Orientation) : ℕ :=
  D.numCircles (D.seifertResolution o)

end PD

end Diagram
