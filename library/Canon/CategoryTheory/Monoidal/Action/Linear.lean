import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Linear

universe w v₁ u₁ v₂ u₂

open CategoryTheory

namespace CategoryTheory

open MonoidalCategory MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction

variable (k : Type w) [CommRing k] (A : Type u₁) [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A]
  (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]

class IsLinearLeftAction [MonoidalPreadditive A] [MonoidalLinear k A] [MonoidalLeftAction A M] :
    Prop where
  add_actionHomLeft {a a' : A} (f g : a ⟶ a') (m : M) : (f + g) ⊵ₗ m = f ⊵ₗ m + g ⊵ₗ m
  smul_actionHomLeft (c : k) {a a' : A} (f : a ⟶ a') (m : M) : (c • f) ⊵ₗ m = c • (f ⊵ₗ m)
  actionHomRight_add (a : A) {m m' : M} (f g : m ⟶ m') : a ⊴ₗ (f + g) = a ⊴ₗ f + a ⊴ₗ g
  actionHomRight_smul (c : k) (a : A) {m m' : M} (f : m ⟶ m') : a ⊴ₗ (c • f) = c • (a ⊴ₗ f)

class IsLinearRightAction [MonoidalPreadditive A] [MonoidalLinear k A] [MonoidalRightAction A M] :
    Prop where
  add_actionHomLeft {m m' : M} (f g : m ⟶ m') (a : A) : (f + g) ⊵ᵣ a = f ⊵ᵣ a + g ⊵ᵣ a
  smul_actionHomLeft (c : k) {m m' : M} (f : m ⟶ m') (a : A) : (c • f) ⊵ᵣ a = c • (f ⊵ᵣ a)
  actionHomRight_add (m : M) {a a' : A} (f g : a ⟶ a') : m ⊴ᵣ (f + g) = m ⊴ᵣ f + m ⊴ᵣ g
  actionHomRight_smul (c : k) (m : M) {a a' : A} (f : a ⟶ a') : m ⊴ᵣ (c • f) = c • (m ⊴ᵣ f)

end CategoryTheory
