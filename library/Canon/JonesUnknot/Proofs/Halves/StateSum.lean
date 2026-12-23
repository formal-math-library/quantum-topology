/-
The sum over the smoothings of a disc of a knot diagram.
-/
import Canon.JonesUnknot.Proofs.Halves.Disc
import Canon.Lemmas.LinkPoly.DiagramPart

/-!
# The state sum of a disc

The Jones polynomial of a diagram that is put together from two discs is a bilinear function of the
state sums of the discs.

A short arc starts at each dart `d` of a disc.  Its end at the crossing is `Sum.inl d`, its other end
is `Sum.inr d`, and an arc of the code joins two of these other ends.

## Main definitions

* `RefinedNotions.JonesUnknot.Disc.steps`: the smoothings of the crossings of a disc.
* `RefinedNotions.JonesUnknot.Disc.sumWith`: the sum over the smoothings of a disc.
-/

namespace RefinedNotions.JonesUnknot.Disc

open EndMatching

/-- The pairs of darts that a smoothing of the crossing `c` joins, where `over` tells whether the
strand through the darts `1` and `3` is the upper one.  The smoothing `false` turns clockwise from
the upper strand. -/
def smoothed (over s : Bool) (c : ℕ) : List (ℕ × ℕ) :=
  if over = s then [(4 * c, 4 * c + 3), (4 * c + 1, 4 * c + 2)]
  else [(4 * c, 4 * c + 1), (4 * c + 2, 4 * c + 3)]

/-- The arcs of a disc, with the free ends `Sum.inr d` for the darts `d` on the rim. -/
def arcs (A : Disc) : ℕ ⊕ ℕ → ℕ ⊕ ℕ := glueAll Sum.swap (renamed .inr A.edges)

variable {X R : Type*} [CommRing R]

/-- The crossings of a disc, each with its two smoothings, which have the weights `1` and `x`; the
dart `d` has the name `φ d`. -/
def steps (A : Disc) (x : R) (φ : ℕ → X) : List ((R × List (X × X)) × (R × List (X × X))) :=
  A.over.zipIdx.map fun c =>
    ((1, renamed φ (smoothed c.1 false c.2)), (x, renamed φ (smoothed c.1 true c.2)))

/-- The sum over the smoothings of a disc, in which `F` gives the value of the matching of the ends
on the rim. -/
def sumWith (A : Disc) (x : Rˣ) (F : (ℕ ⊕ ℕ → ℕ ⊕ ℕ) → R) : R :=
  totalWith (-(x : R) - ((x⁻¹ : Rˣ) : R)) F A.arcs (A.steps (x : R) .inl)

end RefinedNotions.JonesUnknot.Disc
