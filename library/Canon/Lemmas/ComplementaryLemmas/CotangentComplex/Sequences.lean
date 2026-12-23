import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Data.Finsupp.Single

/-!
# Finite sequences of elements of a ring

The functor `A ↦ A ⊕ A ⊕ ⋯` on commutative rings: the points of an affine space with one
coordinate for each natural number, all but finitely many of which vanish.  It is an increasing
union of affine spaces and has no cotangent complex.
-/

open CategoryTheory

noncomputable section

namespace ComplementaryLemmas.CotangentComplex

/-- The functor of finite sequences of elements of a ring, `A ↦ A ⊕ A ⊕ ⋯`. -/
def sequences : CommRingCat.{0} ⥤ Type where
  obj A := ℕ →₀ A
  map f := ↾Finsupp.mapRange f.hom (map_zero f.hom)
  map_id _ := ConcreteCategory.hom_ext _ _ Finsupp.mapRange_id
  map_comp f g := ConcreteCategory.hom_ext _ _
    (Finsupp.mapRange_comp g.hom (map_zero _) f.hom (map_zero _) (map_zero (f ≫ g).hom))

end ComplementaryLemmas.CotangentComplex

end
