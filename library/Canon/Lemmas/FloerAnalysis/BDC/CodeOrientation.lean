/-
Orientations of the ends of a cell code and the signed crossing matrix.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Int.Units

/-!
# Local intersection signs of a code

In a cell code the end `(p, j)` is the radius of direction `i ^ j` at the crossing `p`: the ends
`j = 0, 2` lie on the lower circle and the ends `j = 1, 3` on the upper one.  An orientation of
all the circles gives each end the sign `+1` if the circle leaves the crossing along it and `-1`
if it arrives.  These signs change along an arc and between opposite ends, and the product of
the signs of the ends `0` and `1` is the local intersection number of the lower circle with the
upper one at the crossing, for the orientation of the surface of the charts of the code.  Their
sums over the crossings of a lower and an upper circle form the intersection matrix of the
circles.

## Main definitions

* `FloerAnalysis.BDC.IsEndOrientation`, `FloerAnalysis.BDC.crossingSign`,
  `FloerAnalysis.BDC.crossingMatrix`.
-/

namespace FloerAnalysis.BDC

variable {m g : ℕ}

/-- The signs `s` orient the circles of a code with the arcs `edge`: the two ends of an arc and
two opposite ends at a crossing have opposite signs. -/
structure IsEndOrientation (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (s : Fin m × ZMod 4 → ℤˣ) : Prop where
  /-- An arc leaves the crossing at one of its ends and arrives at the other. -/
  neg_edge : ∀ d, s (edge d) = -s d
  /-- A circle that arrives at a crossing leaves it along the opposite end. -/
  neg_opposite : ∀ p j, s (p, j + 2) = -s (p, j)

/-- The local intersection sign of the lower with the upper circle at a crossing, for end signs
`s`. -/
def crossingSign (s : Fin m × ZMod 4 → ℤˣ) (p : Fin m) : ℤˣ :=
  s (p, 0) * s (p, 1)

/-- The signed number of crossings of each lower circle `i` with each upper circle `j`. -/
def crossingMatrix (circ : Fin m × Bool → Fin g) (ε : Fin m → ℤˣ) : Matrix (Fin g) (Fin g) ℤ :=
  Matrix.of fun i j => ∑ p with circ (p, false) = i ∧ circ (p, true) = j, (ε p : ℤ)

/-- An entry of the crossing matrix is a sum over the crossings of the two circles. -/
theorem crossingMatrix_apply (circ : Fin m × Bool → Fin g) (ε : Fin m → ℤˣ) (i j : Fin g) :
    crossingMatrix circ ε i j = ∑ p with circ (p, false) = i ∧ circ (p, true) = j, (ε p : ℤ) :=
  rfl

end FloerAnalysis.BDC
