import Canon.CategoryTheory.Monoidal.DiscreteMonoid
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.DeriveFintype

namespace DiscreteMonoidSanity

universe u

open CategoryTheory

/-! ### Agreement with Mathlib -/

/-- The structure is Mathlib's monoidal structure on the discrete category of a monoid. -/
theorem discreteMonoidalCategory_eq_monoidal (G : Type u) [Monoid G] :
    discreteMonoidalCategory G = Discrete.monoidal G :=
  rfl

/-! ### The data -/

section Data

variable (G : Type u) [Monoid G]

/-- The tensor product of the objects `g` and `h` is the object `g * h`. -/
theorem tensorObj_mk (g h : G) :
    (discreteMonoidalCategory G).tensorObj (Discrete.mk g) (Discrete.mk h) = Discrete.mk (g * h) :=
  rfl

/-- The unit object is the neutral element. -/
theorem tensorUnit_eq : (discreteMonoidalCategory G).tensorUnit = Discrete.mk 1 :=
  rfl

/-- The tensor product of two identity morphisms is the identity of the product object. -/
theorem tensorHom_id (g h : G) :
    (discreteMonoidalCategory G).tensorHom (𝟙 (Discrete.mk g)) (𝟙 (Discrete.mk h)) =
      𝟙 (Discrete.mk (g * h)) :=
  rfl

/-- The associator at `g`, `h`, `k` is the identity morphism of `(g * h) * k = g * (h * k)`. -/
theorem associator_hom (g h k : G) :
    ((discreteMonoidalCategory G).associator (Discrete.mk g) (Discrete.mk h) (Discrete.mk k)).hom =
      eqToHom (congrArg Discrete.mk (mul_assoc g h k)) :=
  rfl

/-- The left unitor at `g` is the identity morphism of `1 * g = g`. -/
theorem leftUnitor_hom (g : G) :
    ((discreteMonoidalCategory G).leftUnitor (Discrete.mk g)).hom =
      eqToHom (congrArg Discrete.mk (one_mul g)) :=
  rfl

/-- The right unitor at `g` is the identity morphism of `g * 1 = g`. -/
theorem rightUnitor_hom (g : G) :
    ((discreteMonoidalCategory G).rightUnitor (Discrete.mk g)).hom =
      eqToHom (congrArg Discrete.mk (mul_one g)) :=
  rfl

/-- The objects with the tensor product recover the monoid: tensoring is multiplying the
underlying elements. -/
theorem tensorObj_as (X Y : Discrete G) :
    ((discreteMonoidalCategory G).tensorObj X Y).as = X.as * Y.as :=
  rfl

/-- The tensor product is strictly associative on objects. -/
theorem tensorObj_assoc (X Y Z : Discrete G) :
    (discreteMonoidalCategory G).tensorObj ((discreteMonoidalCategory G).tensorObj X Y) Z =
      (discreteMonoidalCategory G).tensorObj X ((discreteMonoidalCategory G).tensorObj Y Z) :=
  congrArg Discrete.mk (mul_assoc X.as Y.as Z.as)

/-- The unit object is a strict unit on both sides. -/
theorem tensorUnit_tensorObj (X : Discrete G) :
    (discreteMonoidalCategory G).tensorObj (discreteMonoidalCategory G).tensorUnit X = X ∧
      (discreteMonoidalCategory G).tensorObj X (discreteMonoidalCategory G).tensorUnit = X :=
  ⟨Discrete.ext (one_mul X.as), Discrete.ext (mul_one X.as)⟩

end Data

/-! ### Examples -/

/-- In the discrete monoidal category of the group of permutations of three letters, the product
of the transpositions `(0 1)` and `(1 2)` is the object of the permutation `(0 1) * (1 2)`,
which sends `2` to `0`. -/
theorem perm_tensorObj_apply :
    ((discreteMonoidalCategory (Equiv.Perm (Fin 3))).tensorObj
      (Discrete.mk (Equiv.swap 0 1)) (Discrete.mk (Equiv.swap 1 2))).as 2 = 0 := by
  decide

/-- For a group, every object has an inverse object on both sides. -/
theorem group_tensorObj_inv (G : Type u) [Group G] (X : Discrete G) :
    (discreteMonoidalCategory G).tensorObj X (Discrete.mk X.as⁻¹) =
        (discreteMonoidalCategory G).tensorUnit ∧
      (discreteMonoidalCategory G).tensorObj (Discrete.mk X.as⁻¹) X =
        (discreteMonoidalCategory G).tensorUnit :=
  ⟨Discrete.ext (mul_inv_cancel X.as), Discrete.ext (inv_mul_cancel X.as)⟩

/-- In the discrete monoidal category of the group with two elements, the non-unit object is its
own inverse. -/
theorem zmod_two_tensorObj :
    (discreteMonoidalCategory (Multiplicative (ZMod 2))).tensorObj
        (Discrete.mk (Multiplicative.ofAdd 1)) (Discrete.mk (Multiplicative.ofAdd 1)) =
      (discreteMonoidalCategory (Multiplicative (ZMod 2))).tensorUnit := by
  decide

/-! ### Order of the factors -/

/-- The tensor product follows the order of the product of the monoid: for the transpositions
`(0 1)` and `(1 2)` the two orders give different objects. -/
theorem perm_tensorObj_ne :
    (discreteMonoidalCategory (Equiv.Perm (Fin 3))).tensorObj
        (Discrete.mk (Equiv.swap 0 1)) (Discrete.mk (Equiv.swap 1 2)) ≠
      (discreteMonoidalCategory (Equiv.Perm (Fin 3))).tensorObj
        (Discrete.mk (Equiv.swap 1 2)) (Discrete.mk (Equiv.swap 0 1)) := by
  decide

/-- The discrete monoidal category of a monoid that is not commutative has no braiding: an
isomorphism `X ⊗ Y ≅ Y ⊗ X` in a discrete category forces the two objects to be equal. -/
theorem perm_isEmpty_braidedCategory :
    IsEmpty (@BraidedCategory (Discrete (Equiv.Perm (Fin 3))) _
      (discreteMonoidalCategory (Equiv.Perm (Fin 3)))) := by
  refine ⟨fun B => perm_tensorObj_ne ?_⟩
  exact Discrete.ext (Discrete.eq_of_hom
    (B.braiding (Discrete.mk (Equiv.swap 0 1)) (Discrete.mk (Equiv.swap 1 2))).hom)

/-- For a commutative monoid the two orders of a tensor product agree. -/
theorem tensorObj_comm (G : Type u) [CommMonoid G] (X Y : Discrete G) :
    (discreteMonoidalCategory G).tensorObj X Y = (discreteMonoidalCategory G).tensorObj Y X :=
  congrArg Discrete.mk (mul_comm X.as Y.as)

end DiscreteMonoidSanity
