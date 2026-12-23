/-
The monad of an adjunction in a bicategory, and the unit of a monoid object as determined by
its multiplication.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The monad of an adjunction in a bicategory

An adjunction `l ⊣ r` between 1-morphisms `l : a ⟶ b` and `r : b ⟶ a` of a bicategory makes
`l ≫ r` a monad on `a`, that is, a monoid object of the monoidal category of endomorphisms of
`a`: the unit is the unit of the adjunction and the multiplication applies the counit to the two
middle factors of `(l ≫ r) ≫ (l ≫ r)`.  The unit laws are the two triangle identities and
associativity is the interchange of the two counits.

## Main results

* `CategoryTheory.MonObj.one_comp_hom_of_mul_comp_hom`: an isomorphism of monoid objects that
  respects the multiplications respects the units.
* `CategoryTheory.Bicategory.Adjunction.monadMulHom` with its two unit laws and its
  associativity: the multiplication of the monad of an adjunction.
* `CategoryTheory.Bicategory.Adjunction.unit_comp_hom_of_monadMulHom_comp_hom`: an isomorphism
  from `l ≫ r` to a monad that respects the multiplications carries the unit of the adjunction
  to the unit of the monad.
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory in
/-- An isomorphism between two monoid objects that respects the multiplications respects the
units: the unit of a monoid object is determined by its multiplication. -/
theorem MonObj.one_comp_hom_of_mul_comp_hom {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {M N : C} [MonObj M] [MonObj N] (e : M ≅ N)
    (h : MonObj.mul ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ MonObj.mul) :
    (MonObj.one : 𝟙_ C ⟶ M) ≫ e.hom = MonObj.one := by
  have key : MonObj.ofIso e = ‹MonObj N› :=
    MonObj.ext _ _ (by
      rw [MonObj.ofIso_mul, h, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, id_tensorHom_id,
        Category.id_comp])
  exact congrArg (fun m : MonObj N => m.one) key

namespace Bicategory.Adjunction

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {l : a ⟶ b} {r : b ⟶ a}

/-- The multiplication `(l ≫ r) ≫ (l ≫ r) ⟶ l ≫ r` of the monad of an adjunction `l ⊣ r`: the
counit, applied to the two middle factors. -/
def monadMulHom (adj : l ⊣ r) : (l ≫ r) ≫ (l ≫ r) ⟶ l ≫ r :=
  (α_ l r (l ≫ r)).hom ≫ l ◁ (α_ r l r).inv ≫ l ◁ (adj.counit ▷ r) ≫ l ◁ (λ_ r).hom

/-- Left unit law of the monad of an adjunction, from the first triangle identity. -/
theorem unit_whiskerRight_monadMulHom (adj : l ⊣ r) :
    adj.unit ▷ (l ≫ r) ≫ adj.monadMulHom = (λ_ (l ≫ r)).hom := by
  calc _ = 𝟙 _ ⊗≫ leftZigzag adj.unit adj.counit ▷ r ⊗≫ 𝟙 _ := by
        rw [monadMulHom, leftZigzag]; bicategory
    _ = _ := by rw [adj.left_triangle]; bicategory

/-- Right unit law of the monad of an adjunction, from the second triangle identity. -/
theorem whiskerLeft_unit_monadMulHom (adj : l ⊣ r) :
    (l ≫ r) ◁ adj.unit ≫ adj.monadMulHom = (ρ_ (l ≫ r)).hom := by
  calc _ = 𝟙 _ ⊗≫ l ◁ rightZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
        rw [monadMulHom, rightZigzag]; bicategory
    _ = _ := by rw [adj.right_triangle]; bicategory

/-- Associativity of the multiplication of the monad of an adjunction: the two counits are
applied to disjoint factors. -/
theorem monadMulHom_assoc (adj : l ⊣ r) :
    adj.monadMulHom ▷ (l ≫ r) ≫ adj.monadMulHom =
      (α_ (l ≫ r) (l ≫ r) (l ≫ r)).hom ≫ (l ≫ r) ◁ adj.monadMulHom ≫ adj.monadMulHom := by
  calc _ = 𝟙 _ ⊗≫ l ◁ (adj.counit ▷ (r ≫ l) ≫ 𝟙 b ◁ adj.counit) ▷ r ⊗≫ 𝟙 _ := by
        rw [monadMulHom]; bicategory
    _ = 𝟙 _ ⊗≫ l ◁ ((r ≫ l) ◁ adj.counit ≫ adj.counit ▷ 𝟙 b) ▷ r ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by rw [monadMulHom]; bicategory

/-- If an isomorphism `ψ : l ≫ r ≅ p` carries the multiplication of the monad of the adjunction
`l ⊣ r` to that of a monad `p`, then it carries the unit of the adjunction to the unit of `p`. -/
theorem unit_comp_hom_of_monadMulHom_comp_hom (adj : l ⊣ r) {p : a ⟶ a} [MonObj p]
    (ψ : l ≫ r ≅ p)
    (h : adj.monadMulHom ≫ ψ.hom = ψ.hom ▷ (l ≫ r) ≫ p ◁ ψ.hom ≫ MonObj.mul) :
    adj.unit ≫ ψ.hom = MonObj.one :=
  letI : MonObj (l ≫ r) :=
    { one := adj.unit
      mul := adj.monadMulHom
      one_mul := adj.unit_whiskerRight_monadMulHom
      mul_one := adj.whiskerLeft_unit_monadMulHom
      mul_assoc := adj.monadMulHom_assoc }
  MonObj.one_comp_hom_of_mul_comp_hom ψ (by
    rw [MonoidalCategory.tensorHom_def, Category.assoc]; exact h)

end Bicategory.Adjunction

end CategoryTheory
