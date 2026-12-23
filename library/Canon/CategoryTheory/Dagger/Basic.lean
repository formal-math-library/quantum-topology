import Mathlib.CategoryTheory.Functor.Basic

/-!
# Dagger categories

A dagger on a category reverses morphisms: it is the identity on objects, reverses composition,
fixes identities and is an involution. The bundled form of the notion is
`CategoryTheory.DaggerCat`; a dagger of a linear category over the complex numbers that is
conjugate-linear is `TensorCat.DaggerCategory`.
-/

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

/-- A dagger structure on a category `C`: an adjoint `f† : Y ⟶ X` for each `f : X ⟶ Y`, with
`(𝟙 X)† = 𝟙 X`, `(f ≫ g)† = g† ≫ f†` and `f†† = f`.

See more: chen-standard-lambda-lattices p.32
See more: standard textbooks -/
class DaggerCategory (C : Type u₁) [Category.{v₁} C] where
  dagger : ∀ {X Y : C}, (X ⟶ Y) → (Y ⟶ X)
  dagger_id : ∀ X : C, dagger (𝟙 X) = 𝟙 X
  dagger_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), dagger (f ≫ g) = dagger g ≫ dagger f
  dagger_dagger : ∀ {X Y : C} (f : X ⟶ Y), dagger (dagger f) = f

postfix:max "†" => DaggerCategory.dagger

attribute [simp] DaggerCategory.dagger_id DaggerCategory.dagger_comp DaggerCategory.dagger_dagger

variable {C : Type u₁} [Category.{v₁} C] [DaggerCategory C]
variable {D : Type u₂} [Category.{v₂} D] [DaggerCategory D]

/-- A functor between dagger categories that commutes with the daggers. -/
class Functor.PreservesDagger (F : C ⥤ D) : Prop where
  map_dagger : ∀ {X Y : C} (f : X ⟶ Y), F.map f† = (F.map f)†

/-- An endomorphism that is its own adjoint. -/
def IsSelfAdjointHom {X : C} (f : X ⟶ X) : Prop :=
  f† = f

/-- A unitary morphism: one whose adjoint is its two-sided inverse. -/
class IsUnitary {X Y : C} (f : X ⟶ Y) : Prop where
  hom_dagger_id : f ≫ f† = 𝟙 X
  dagger_hom_id : f† ≫ f = 𝟙 Y

end CategoryTheory
