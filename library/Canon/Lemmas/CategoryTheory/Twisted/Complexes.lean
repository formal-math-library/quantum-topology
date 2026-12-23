/-
Twisted complexes over a dg category.
-/
import Canon.Lemmas.CategoryTheory.Twisted.Shifts
import Canon.Lemmas.CategoryTheory.Twisted.Sums

/-!
# Twisted complexes

A twisted complex over a dg category is a formal direct sum of formal shifts of objects with a
twisted differential.  The index set may be infinite.

## Main definitions

* `CategoryTheory.TwistedComplexes`: the dg category of twisted complexes.
-/

universe t w v u

namespace CategoryTheory

/-- The twisted complexes over a dg category: formal direct sums of formal shifts of objects with a
twist of the differential. -/
abbrev TwistedComplexes (R : Type w) [CommRing R] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear R C] [ChainDGCategory R C] := Twisted R (Sums.{t} R (Shifted C))

end CategoryTheory
