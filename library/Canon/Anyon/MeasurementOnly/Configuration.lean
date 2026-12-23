import Canon.Anyon.MeasurementOnly.Charge

/-!
# The charges of configurations of anyons on a line

A configuration lists computational anyons and ancillary pairs from left to right; four anyons in
convex position carry one conjugate charge.

## Main definitions

* `Anyon.Slot`: a computational anyon or an ancillary pair, with the lists of charges
  `Anyon.computationalCharges`, `Anyon.allCharges`, `Anyon.ancillaryCharges`.
* `Anyon.fourCharges`: the charges of the four anyons, by position.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Anyon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

variable (C) in
/-- One item of a layout of anyons on a line: a computational anyon with its charge, or an
ancillary pair of charges `(x, x̄)` at two neighbouring points, in either order. The states prepared
on a layout are those with every pair in the vacuum (`Anyon.existsUnique_prepare_iff`).

Convention: the two points of an ancillary pair are neighbours on the line.

See more: bfn-measurement-only-topological p.7 -/
inductive Slot
  /-- A computational anyon of the simple charge `x`. -/
  | anyon {x : C} (hx : Simple x)
  /-- A pair of charges `x`, `x̄`, from left to right. -/
  | pair {x : C} (hx : Simple x) (p : UnitaryDual x)
  /-- A pair of charges `x̄`, `x`, from left to right. -/
  | pairDualFirst {x : C} (hx : Simple x) (p : UnitaryDual x)

/-- The charges of the computational anyons of a layout, from left to right. -/
def computationalCharges : List (Slot C) → List C
  | [] => []
  | .anyon (x := x) _ :: l => x :: computationalCharges l
  | .pair _ _ :: l => computationalCharges l
  | .pairDualFirst _ _ :: l => computationalCharges l

/-- The charges at all the points of a layout, from left to right. -/
def allCharges : List (Slot C) → List C
  | [] => []
  | .anyon (x := x) _ :: l => x :: allCharges l
  | .pair (x := x) hx p :: l => x :: p.dual :: allCharges l
  | .pairDualFirst (x := x) hx p :: l => p.dual :: x :: allCharges l

/-- The charges `x` of the ancillary pairs `(x, x̄)` of a layout. -/
def ancillaryCharges : List (Slot C) → List C
  | [] => []
  | .anyon _ :: l => ancillaryCharges l
  | .pair (x := x) _ _ :: l => x :: ancillaryCharges l
  | .pairDualFirst (x := x) _ _ :: l => x :: ancillaryCharges l

variable {a : C} [Simple a]

/-- The charges of four anyons in convex position, one of charge `ā` and three of charge `a`, by
their places in the counterclockwise order that starts at the anyon of charge `ā`. Whatever the
order of the four points, this gives `ā` to one point and `a` to the others
(`Anyon.fourCharges_place`). Counting the places from another of the points changes no measurement
of two of them (`Anyon.exists_rotate_segmentProj`).

Convention: four convex points have only a cyclic order, here read from the anyon of charge `ā`. The source's anyons `1, 2, 3, 4` (`a, ā, a, a`) are at places `3, 0, 1, 2`: the same cyclic order and the same neighbours. Reading from another point changes no segment measurement.

See more: bfn-measurement-only-topological p.5
See more: bfn-measurement-only-topological p.6 -/
def fourCharges (p : UnitaryDual a) : Fin 4 → C :=
  fun i => if i = 0 then p.dual else a

end Anyon
