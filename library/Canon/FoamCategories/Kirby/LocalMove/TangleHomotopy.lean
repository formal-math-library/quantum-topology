/-
Complexes of dotted crossingless tangles up to homotopy.
-/
import Canon.BarNatan.DottedShifted
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Complexes of tangles up to homotopy

Bar-Natan's invariant of a tangle is a complex of formal sums of crossingless tangles, whose
differentials are combinations of cobordisms.  Only its class up to homotopy does not depend on the
diagram.

## Main definitions

* `FoamCat.TangleHomotopyCategory`: complexes of dotted crossingless tangles up to homotopy.
* `FoamCat.tangleClass`: the functor that takes a complex and a chain map to their classes.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable (k : Type) [CommRing k]

/-- The category of complexes over the graded dotted crossingless tangles with `n` ends, with
maps of degree zero, up to homotopy: the dotted, graded `Kob_{/h}(n)`.

See more: bar-natan-tangles-cobordisms p.23
See more: bar-natan-tangles-cobordisms p.51
See more: bar-natan-tangles-cobordisms p.26
Convention: `Cob³_/l` is taken in its dotted form of §11.2, over any ring, and graded as in §6: objects carry formal degree shifts and morphisms have degree zero; complexes need not be bounded. -/
abbrev TangleHomotopyCategory (n : ℕ) : Type 1 :=
  HomotopyCategory (Mat_ (ShiftedDotted k n)) (ComplexShape.up ℤ)

/-- Homotopy classes of chain maps are the morphisms. -/
instance TangleHomotopyCategory.category (n : ℕ) : Category.{0} (TangleHomotopyCategory k n) :=
  inferInstance

/-- The functor taking a complex, and a chain map, to its class up to homotopy. -/
abbrev tangleClass (n : ℕ) :
    CochainComplex (Mat_ (ShiftedDotted k n)) ℤ ⥤ TangleHomotopyCategory k n :=
  HomotopyCategory.quotient _ _

end FoamCat

end
