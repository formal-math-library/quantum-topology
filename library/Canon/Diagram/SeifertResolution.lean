/-
The Seifert resolution of an oriented link diagram.
-/
import Canon.Diagram.Basic

/-!
# The Seifert resolution of an oriented link diagram

Every crossing of an oriented link diagram has exactly one smoothing that respects the directions
of the two strands: the 0-resolution at a positive crossing and the 1-resolution at a negative
crossing.  Resolving every crossing in this way gives the oriented resolution, or Seifert
resolution, of the diagram; its circles are the Seifert circles, from which Seifert's algorithm
builds a Seifert surface.

## Main definitions

* `Diagram.PD.seifertResolution D o`: the state of the oriented diagram `(D, o)` that takes the
  0-resolution at the positive crossings and the 1-resolution at the negative crossings.
-/

namespace Diagram

namespace PD

/-- The oriented resolution (Seifert resolution) of an oriented link diagram `(D, o)`: the state
in which every crossing is resolved compatibly with the orientation, each positive crossing by
its 0-resolution and each negative crossing by its 1-resolution.  The circles of this state are
the Seifert circles of the diagram.

See more: futer-kalfagianni-purcell-slopes p.3
See more: rasmussen-slice-genus p.14
See more: rasmussen-slice-genus p.14
Convention: a state gives to every crossing the value `false` for its 0-resolution, the `A`-smoothing, or `true` for its 1-resolution, the `B`-smoothing; a crossing is positive or negative according to its sign `Diagram.PD.sign`; a diagram is a code `Diagram.PD` with an orientation. -/
def seifertResolution (D : PD) (o : D.Orientation) : D.State :=
  fun c => decide (D.sign o c = -1)

end PD

end Diagram
