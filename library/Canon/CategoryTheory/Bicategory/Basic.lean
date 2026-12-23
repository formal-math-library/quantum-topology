import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Lax
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

universe w v u

open CategoryTheory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

def IsEquivalence {a b : B} (f : a ⟶ b) : Prop :=
  ∃ g : b ⟶ a, Nonempty (𝟙 a ≅ f ≫ g) ∧ Nonempty (g ≫ f ≅ 𝟙 b)

variable (B) in
def Equivalent (a b : B) : Prop :=
  ∃ f : a ⟶ b, IsEquivalence f

variable (B) in
def Pi0 : Type u :=
  Quot (Equivalent B)

@[inherit_doc Pi0]
scoped notation "π₀" => Pi0

def Pi0.mk (a : B) : π₀ B :=
  Quot.mk _ a

end CategoryTheory.Bicategory
