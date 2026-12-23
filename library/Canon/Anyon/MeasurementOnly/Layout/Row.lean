import Canon.Anyon.MeasurementOnly.Configuration

/-!
# The charges of four anyons in a row

Two computational anyons of charge `a` are exchanged with the help of one ancillary pair of charges
`ā`, `a`, which is created between them.

## Main definitions

* `Anyon.rowCharges`: the charges of the four anyons, from left to right.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Anyon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {a : C} [Simple a]

/-- The charges `a, ā, a, a` of four anyons in a row, from left to right. The second and another one
of them are in the vacuum exactly in the states in which this pair was created there beside two
anyons of charge `a` (`Anyon.existsUnique_createPair_iff`). These are the charges of four anyons in
convex position, which `Anyon.fourCharges` lists from the anyon of charge `ā` on, read from the last
of them.

Convention: the source's anyons `1, 2, 3, 4` have the places `0, 1, 2, 3`.

See more: bfn-measurement-only-topological p.6 -/
def rowCharges (p : UnitaryDual a) : Fin 4 → C :=
  ![fourCharges p 3, fourCharges p 0, fourCharges p 1, fourCharges p 2]

end Anyon
