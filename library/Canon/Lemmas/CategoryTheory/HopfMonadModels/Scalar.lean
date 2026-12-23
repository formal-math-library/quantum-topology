/-
One object with the signs as morphisms.
-/
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Data.Int.Order.Units

/-!
# One object with the signs as morphisms

The strict monoidal category with one object and morphisms `1` and `-1`, both composition and
tensor product being the product. The unit object has two automorphisms, so a pairing may be
rescaled.

Used by the tests of `Canon.CategoryTheory.Monad.HopfMonad` and by their counter-proofs, so
nothing here imports that module.
-/

namespace CategoryTheory.Monad.HopfMonadSanity

open MonoidalCategory

/-- The only object. -/
structure Scalar where

namespace Scalar

/-- A morphism: a sign. -/
structure Mor (X Y : Scalar) where
  /-- The sign. -/
  val : ℤˣ

instance : Category.{0} Scalar where
  Hom := Mor
  id _ := ⟨1⟩
  comp f g := ⟨f.val * g.val⟩
  id_comp _ := congrArg Mor.mk (one_mul _)
  comp_id _ := congrArg Mor.mk (mul_one _)
  assoc _ _ _ := congrArg Mor.mk (mul_assoc _ _ _)

/-- Morphisms with the same sign are equal. -/
theorem hom_ext {X Y : Scalar} {f g : X ⟶ Y} (h : f.val = g.val) : f = g :=
  congrArg Mor.mk h

instance : MonoidalCategoryStruct Scalar where
  tensorObj _ _ := ⟨⟩
  whiskerLeft _ _ _ f := ⟨f.val⟩
  whiskerRight f _ := ⟨f.val⟩
  tensorHom f g := ⟨f.val * g.val⟩
  tensorUnit := ⟨⟩
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _

instance : MonoidalCategory Scalar where
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := hom_ext (one_mul _)
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (mul_mul_mul_comm _ _ _ _)
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ := hom_ext (by
    change f₁.val * f₂.val * f₃.val * 1 = 1 * (f₁.val * (f₂.val * f₃.val))
    rw [mul_one, one_mul, mul_assoc])
  leftUnitor_naturality f := hom_ext ((mul_one _).trans (one_mul _).symm)
  rightUnitor_naturality f := hom_ext ((mul_one _).trans (one_mul _).symm)
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

instance : LeftRigidCategory Scalar where
  leftDual X :=
    { leftDual := X
      exact :=
        { coevaluation' := ⟨1⟩
          evaluation' := ⟨1⟩
          coevaluation_evaluation' := rfl
          evaluation_coevaluation' := rfl } }

/-- The sign `-1` as an automorphism of the unit object. -/
def flip : 𝟙_ Scalar ≅ 𝟙_ Scalar where
  hom := ⟨-1⟩
  inv := ⟨-1⟩
  hom_inv_id := hom_ext (neg_one_mul (-1 : ℤˣ) |>.trans (neg_neg 1))
  inv_hom_id := hom_ext (neg_one_mul (-1 : ℤˣ) |>.trans (neg_neg 1))

end Scalar

end CategoryTheory.Monad.HopfMonadSanity
