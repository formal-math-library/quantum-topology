/-
The category of complexes of finite length over a preadditive category.
-/
import Canon.BarNatan.FormalComplex

/-!
# Complexes of finite length over a preadditive category

`BarNatan.FiniteLengthComplex C` is the category of the complexes over `C` that are zero in all
but finitely many degrees, with the chain maps as morphisms. The differentials raise the degree
by one. It is the full subcategory of the category of all complexes indexed by the integers on
the complexes of finite length, and so the category `BarNatan.Kom C`, named after its objects.
-/

open CategoryTheory

namespace BarNatan

universe v u

/-- The category of complexes over a preadditive category `C`. An object is a sequence of
objects of `C` indexed by the integers, all but finitely many of them zero, with a differential
from each term to the next such that two consecutive differentials compose to zero. A morphism
is a family of morphisms of `C`, one in each degree, that commutes with the differentials, and
morphisms are composed degree by degree.

See more: bar-natan-tangles-cobordisms p.12
See more: bar-natan-tangles-cobordisms p.12
Convention: a term is zero when it is a zero object of `C`; a complex is indexed by all the integers, and its length is finite when its terms are zero outside a bounded range of degrees, that is, when only finitely many terms are non-zero; so there is no such complex over a `C` without zero object. -/
abbrev FiniteLengthComplex (C : Type u) [Category.{v} C] [Preadditive C] : Type (max u v) :=
  (finiteLength C).FullSubcategory

/-- The complex underlying an object of the category of complexes of finite length. -/
def FiniteLengthComplex.complex {C : Type u} [Category.{v} C] [Preadditive C]
    (K : FiniteLengthComplex C) : CochainComplex C ℤ :=
  K.obj

end BarNatan
