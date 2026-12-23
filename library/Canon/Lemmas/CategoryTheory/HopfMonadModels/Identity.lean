/-
The identity monad with its opmonoidal structure.
-/
import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The identity monad with its opmonoidal structure

Used by the tests of `Canon.CategoryTheory.Monad.HopfMonad` and by their counter-proofs, so
nothing here imports that module.
-/

namespace CategoryTheory.Monad.HopfMonadSanity

universe v u

open MonoidalCategory

variable (C : Type u) [Category.{v} C]

/-- The identity monad. -/
def identity : Monad C where
  toFunctor := 𝟭 C
  η := 𝟙 _
  μ := (Functor.leftUnitor (𝟭 C)).hom

/-- The identity monad fixes objects. -/
@[simp] theorem identity_obj (X : C) : (identity C).obj X = X := rfl

/-- The identity monad fixes morphisms. -/
@[simp] theorem identity_map {X Y : C} (f : X ⟶ Y) : (identity C).map f = f := rfl

/-- The unit of the identity monad is the identity. -/
@[simp] theorem identity_unit (X : C) : (identity C).η.app X = 𝟙 X := rfl

/-- The multiplication of the identity monad is the identity. -/
@[simp] theorem identity_mul (X : C) : (identity C).μ.app X = 𝟙 X := rfl

variable [MonoidalCategory C]

/-- The identity monad with the comultiplication of the identity functor. -/
instance identityOplax : (identity C).toFunctor.OplaxMonoidal where
  η := 𝟙 _
  δ _ _ := 𝟙 _
  δ_natural_left f X' := by simp [identity]
  δ_natural_right X' f := by simp [identity]
  oplax_associativity X Y Z := by simp [identity]
  oplax_left_unitality X := by simp [identity]
  oplax_right_unitality X := by simp [identity]

/-- The comparison of the identity monad with tensor products is the identity. -/
@[simp] theorem identity_δ (X Y : C) :
    Functor.OplaxMonoidal.δ (identity C).toFunctor X Y = 𝟙 (X ⊗ Y) := rfl

/-- The counit of the identity monad is the identity. -/
@[simp] theorem identity_counit :
    Functor.OplaxMonoidal.η (identity C).toFunctor = 𝟙 (𝟙_ C) := rfl

end CategoryTheory.Monad.HopfMonadSanity
