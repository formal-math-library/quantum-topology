/-
The time-reversal of an oriented bordism.
-/
import Canon.Bordism.Bend

/-!
# Time-reversal of an oriented bordism

An oriented bordism `W` from `M` to `N` has an arrow of time, pointing from the incoming end `M`
to the outgoing end `N`, and the ends carry the orientations which the orientation of `W` and
the arrow of time induce on the boundary.  Reversing the arrow of time keeps the oriented
manifold `W` and exchanges the roles of its two ends; the orientation induced on each end is
then the opposite one, so the result is a bordism from `N̄` to `M̄`.

## Main definitions

* `BordismB.timeReversal W`: the time-reversal of the bordism `W`.
-/

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The **time-reversal** of the oriented bordism `W` from `M` to `N`: the same compact oriented
manifold, with the same orientation, in which the outgoing end of `W` is the incoming end and
the incoming end of `W` is the outgoing end.  The normal direction which the arrow of time gives
to the boundary is reversed, and with it the orientation induced on the boundary: the
time-reversal is a bordism from `N` with the opposite orientation to `M` with the opposite
orientation.

See more: freed-cobordism-hypothesis p.12
See more: freed-cobordism-hypothesis p.4
Convention: a bordism is `BordismB`, with collars of its two ends as data; the orientation induced on the boundary is the one which, placed after the normal vector pointing along the arrow of time, gives the orientation of the bordism. -/
def timeReversal (W : BordismB M N) : BordismB N.reverse M.reverse :=
  W.mate

end BordismB
