import Mathlib.CategoryTheory.Monad.Basic

/-!
# Algebras over a monad and their category

For a monad `C` on a category `J`, an algebra `(X, ξ)` over `C` is an object `X` with a structure
morphism `ξ : C X ⟶ X` satisfying a unit law and an associativity law
(`CategoryTheory.Monad.Alg C`). A morphism of algebras is a morphism of `J` that commutes with
the structure morphisms. The algebras and their morphisms form the category
`CategoryTheory.Monad.Alg.eilenbergMoore`, written `C[J]` in the sources.

Mathlib has the same category, on `CategoryTheory.Monad.Algebra`; the tests of this file give an
equivalence between the two.
-/

universe v u

namespace CategoryTheory.Monad

variable {J : Type u} [Category.{v} J]

/-- An algebra `(X, ξ)` over a monad `(C, μ, η)` on a category `J`: an object `X` of `J` with a
morphism `ξ : C X ⟶ X` such that `ξ ∘ η_X = id_X` (unit condition) and `ξ ∘ C ξ = ξ ∘ μ_X` as
morphisms `C (C X) ⟶ X` (associativity condition).

See more: schommer-pries-thesis-2d-extended-tqft p.155 -/
structure Alg (C : Monad J) where
  /-- The underlying object. -/
  X : J
  /-- The structure morphism. -/
  ξ : (C : J ⥤ J).obj X ⟶ X
  /-- The unit condition `ξ ∘ η_X = id_X`. -/
  unit : C.η.app X ≫ ξ = 𝟙 X
  /-- The associativity condition `ξ ∘ C ξ = ξ ∘ μ_X`. -/
  assoc : (C : J ⥤ J).map ξ ≫ ξ = C.μ.app X ≫ ξ

namespace Alg

variable {C : Monad J}

/-- A morphism of algebras `(X, ξ) ⟶ (Y, ζ)` over the monad `C`: a morphism `f : X ⟶ Y` of `J`
with `f ∘ ξ = ζ ∘ C f`.

See more: schommer-pries-thesis-2d-extended-tqft p.156 -/
@[ext]
structure Hom (A B : Alg C) where
  /-- The underlying morphism of `J`. -/
  f : A.X ⟶ B.X
  /-- The morphism commutes with the structure morphisms. -/
  comm : A.ξ ≫ f = (C : J ⥤ J).map f ≫ B.ξ

/-- The category `C[J]` of algebras over a monad `(C, μ, η)` on a category `J`. An object is an
algebra `(X, ξ)`: an object `X` of `J` with a morphism `ξ : C X ⟶ X` such that `ξ ∘ η_X = id_X`
and `ξ ∘ C ξ = ξ ∘ μ_X`. A morphism `(X, ξ) ⟶ (Y, ζ)` is a morphism `f : X ⟶ Y` of `J` with
`f ∘ ξ = ζ ∘ C f`. Identities and composition are those of `J`.

See more: may-geometry-iterated-loop-spaces p.12
See more: schommer-pries-thesis-2d-extended-tqft p.155 -/
instance eilenbergMoore : Category (Alg C) where
  Hom := Hom
  id A := ⟨𝟙 A.X, by rw [Category.comp_id, Functor.map_id, Category.id_comp]⟩
  comp φ ψ := ⟨φ.f ≫ ψ.f, by
    rw [← Category.assoc, φ.comm, Category.assoc, ψ.comm, Functor.map_comp, Category.assoc]⟩

end Alg

end CategoryTheory.Monad
