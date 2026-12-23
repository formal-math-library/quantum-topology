import Mathlib.CategoryTheory.Monoidal.CommMon_

/-!
# Algebras over a commutative monoid of a symmetric monoidal category

Let `R` be a commutative monoid of a symmetric monoidal category and let `A` be a monoid of it.
An `R`-algebra structure on `A` is a morphism of monoids `R ⟶ A` that is central.

## Main definition

* `CategoryTheory.AlgObj R A`: the `R`-algebra structures on the monoid `A`.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An `R`-algebra structure on a monoid `A` of a symmetric monoidal category, where `R` is a
commutative monoid: a morphism of monoids `f : R ⟶ A` that is central, which means that the two
morphisms `R ⊗ A ⟶ A` given by `μ_A ∘ (f ⊗ 𝟙)` and by `μ_A ∘ (𝟙 ⊗ f) ∘ τ` agree, where
`τ : R ⊗ A ⟶ A ⊗ R` is the symmetry. The morphism `f` is the field `unit`.

Convention: the equivalent description by a central morphism of monoids `R ⟶ A` is the one defined, so the smash product over `R` is not used; a commutative `R`-algebra is such a structure on a commutative monoid `A`, Mathlib's `IsCommMonObj A`.

See more: schwede-shipley-algebras-modules p.4
See more: schwede-shipley-algebras-modules p.3 -/
structure AlgObj [SymmetricCategory C] (R : C) [MonObj R] [IsCommMonObj R] (A : C) [MonObj A] where
  /-- The structure morphism `f : R ⟶ A`. -/
  unit : R ⟶ A
  /-- The structure morphism is a morphism of monoids. -/
  isMonHom : IsMonHom unit
  /-- The structure morphism is central. -/
  central : unit ▷ A ≫ μ[A] = (β_ R A).hom ≫ A ◁ unit ≫ μ[A]

end CategoryTheory
