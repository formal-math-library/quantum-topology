/-
Twist-reduced link diagrams.
-/
import Canon.Diagram.TwistRegions

/-!
# Twist-reduced link diagrams

Two crossings of a link diagram are twist equivalent if a simple closed curve in the plane meets
the diagram at exactly these two crossings, passing through each of them from one corner to the
opposite one.  Crossings of one twist region are twist equivalent.  A diagram is twist reduced if
the twist regions are the classes of twist-equivalent crossings.

## Main definitions

* `FurtherTheory.IsTwistEquivalent D c c'`: twist-equivalent crossings.
* `FurtherTheory.IsTwistReduced D`: twist-reduced diagrams.
-/

namespace FurtherTheory

open Diagram

/-- The crossings `c` and `c'` of a connected diagram are **twist equivalent**: a simple closed
curve in the plane meets the diagram at exactly these two crossings.  The curve leaves `c` through
a corner `i` and crosses one region to a corner `j` at `c'`; from the opposite corner at `c'` it
returns through one region to the opposite corner at `c`.

See more: fkp-guts-surfaces-colored p.13
Convention: diagrams are codes of connected diagrams; the curve passes each crossing from one corner to the opposite one; a region is given by the walk `Diagram.PD.nextCorner` around its boundary; every crossing is twist equivalent to itself. -/
def IsTwistEquivalent (D : PD) (c c' : D.Crossing) : Prop :=
  ∃ i j : ZMod 4, D.nextCorner.SameCycle (c, i) (c', j) ∧
    D.nextCorner.SameCycle (c, i + 2) (c', j + 2)

instance (D : PD) (c c' : D.Crossing) : Decidable (IsTwistEquivalent D c c') := by
  unfold IsTwistEquivalent
  infer_instance

/-- The connected diagram `D` is **twist reduced**: the classes of twist-equivalent crossings are
its twist regions.

See more: fkp-guts-surfaces-colored p.13 -/
def IsTwistReduced (D : PD) : Prop :=
  ∀ c c' : D.Crossing, IsTwistEquivalent D c c' ↔ D.SameTwistRegion c c'

end FurtherTheory
