/-
The resolutions of a link diagram: one for every set of crossings.
-/
import Canon.Diagram.Basic

/-!
# The resolutions of a link diagram

A crossing of a link diagram has two resolutions, in which the four arc ends near the crossing
are joined again by two arcs that do not cross: the 0-resolution, which is the `A`-smoothing, and
the 1-resolution, which is the `B`-smoothing.  Choosing one of the two at every crossing gives a
resolution of the diagram.  A diagram with `n` crossings has `2 ^ n` resolutions, one for every
set `L` of crossings: the resolution `D(L)` takes the 1-resolution at the crossings of `L` and
the 0-resolution at the others.  These are the vertices of the cube of resolutions of Khovanov
homology.

## Main definitions

* `Diagram.PD.resolution D L`: the resolution `D(L)` of the diagram `D`, as the permutation of
  the arc ends at the crossings that exchanges the two ends of each new arc.
-/

namespace Diagram

namespace PD

/-- The resolution `D(L)` of the link diagram `D` attached to the set `L` of crossings: at
every crossing the four arc ends are joined again by two arcs that do not cross, by the
1-resolution, the `B`-smoothing, at the crossings in `L`, and by the 0-resolution, the
`A`-smoothing, at all other crossings.  It is given by the permutation of the arc ends that
exchanges the two ends of each new arc.  Every choice of a resolution at each crossing arises
from exactly one set `L`, so that a diagram with `n` crossings has `2 ^ n` resolutions.

See more: khovanov-functor-valued-tangles p.29
See more: kalfagianni-tran-knot-cabling p.14
See more: ozsvath-szabo-branched-double-covers p.29
See more: khovanov-functor-valued-tangles p.29
Convention: the arc ends at a crossing are its four darts, and a resolution is recorded by the permutation of the darts that exchanges the two ends of each new arc; by `Diagram.PD.smooth` the `A`-smoothing joins each end of the strand that passes over to the next end clockwise, which merges the two corners swept by that strand turning counterclockwise, and the `B`-smoothing joins it to the next end counterclockwise. -/
def resolution (D : PD) (L : Finset D.Crossing) : Equiv.Perm D.Dart :=
  D.smoothPerm fun c => decide (c ∈ L)

end PD

end Diagram
