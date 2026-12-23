/-
An indiscrete category with a non-strict tensor product on objects.
-/
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# An indiscrete category with a non-strict tensor product

One morphism between any two objects, the objects being natural numbers with `a ⊗ b = a + b + 1`
and unit `0`. Every object is its own dual, and `X ⊗ 𝟙` is never the object `X`.

Used by the tests of `Canon.CategoryTheory.Monad.HopfMonad` and by their counter-proofs, so
nothing here imports that module.
-/

namespace CategoryTheory.Monad.HopfMonadSanity

open MonoidalCategory

/-- The objects: natural numbers. -/
structure Indisc where
  /-- The number. -/
  deg : ℕ

namespace Indisc

instance : Category.{0} Indisc where
  Hom _ _ := PUnit
  id _ := ⟨⟩
  comp _ _ := ⟨⟩

/-- Any two parallel morphisms are equal. -/
theorem hom_eq {X Y : Indisc} (f g : X ⟶ Y) : f = g :=
  PUnit.ext _ _

/-- Any two objects are isomorphic. -/
def iso (X Y : Indisc) : X ≅ Y where
  hom := ⟨⟩
  inv := ⟨⟩

instance : MonoidalCategory Indisc where
  tensorObj X Y := ⟨X.deg + Y.deg + 1⟩
  whiskerLeft _ _ _ _ := ⟨⟩
  whiskerRight _ _ := ⟨⟩
  tensorHom _ _ := ⟨⟩
  tensorUnit := ⟨0⟩
  associator _ _ _ := iso _ _
  leftUnitor _ := iso _ _
  rightUnitor _ := iso _ _

instance : LeftRigidCategory Indisc where
  leftDual X :=
    { leftDual := X
      exact :=
        { coevaluation' := ⟨⟩
          evaluation' := ⟨⟩
          coevaluation_evaluation' := hom_eq _ _
          evaluation_coevaluation' := hom_eq _ _ } }

end Indisc

end CategoryTheory.Monad.HopfMonadSanity
