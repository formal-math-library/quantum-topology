import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Algebra.Group.Defs

/-!
# The discrete monoidal category of a monoid

The elements of a monoid `G` are the objects of a category with identity morphisms only, and the
product of `G` makes it monoidal, with identities for all constraints. Mathlib has this structure
as the instance `CategoryTheory.Discrete.monoidal`; the tests prove that the two agree.
-/

universe u

namespace CategoryTheory

/-- The monoidal structure on the discrete category `Discrete G` of a monoid `G`: the tensor product
of the objects `g` and `h` is the object `g * h`, the unit object is `1`, and the associator and the
two unitors are the identity morphisms given by `(g * h) * k = g * (h * k)`, `1 * g = g` and
`g * 1 = g`. Tensor products of morphisms are identities, as are all morphisms of `Discrete G`.

See more: dgno-braided-fusion-i p.92 -/
@[instance_reducible]
def discreteMonoidalCategory (G : Type u) [Monoid G] : MonoidalCategory (Discrete G) where
  tensorObj X Y := Discrete.mk (X.as * Y.as)
  tensorUnit := Discrete.mk 1
  whiskerLeft X _ _ f := eqToHom (by rw [Discrete.eq_of_hom f])
  whiskerRight f X := eqToHom (by rw [Discrete.eq_of_hom f])
  tensorHom f g := eqToHom (by rw [Discrete.eq_of_hom f, Discrete.eq_of_hom g])
  associator X Y Z := Discrete.eqToIso (mul_assoc X.as Y.as Z.as)
  leftUnitor X := Discrete.eqToIso (one_mul X.as)
  rightUnitor X := Discrete.eqToIso (mul_one X.as)

end CategoryTheory
