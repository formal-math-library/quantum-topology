/-
Pseudonatural transformations of homomorphisms of bicategories.
-/
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Pseudonatural transformations

A pseudonatural transformation `σ : F → G` between pseudofunctors of bicategories assigns to
every object `a` a 1-morphism `σ_a : F a → G a` and to every 1-morphism `f : a → b` an invertible
2-morphism between the two ways round the square of `f`, natural in `f` and compatible with the
composition and the units of `F` and `G`.  This is Mathlib's `Pseudofunctor.StrongTrans`, named
here as the source names it.
-/

namespace CategoryTheory

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]

/-- A pseudonatural transformation (a transformation) `σ : F → G` of pseudofunctors
`F, G : A → B` of bicategories: Mathlib's strong transformations.  It consists of a 1-morphism
`σ.app a : F a ⟶ G a` for every object `a` and, for every 1-morphism `f : a ⟶ b`, an invertible
2-morphism between `F f ≫ σ.app b` and `σ.app a ≫ G f`, natural in `f` and compatible with the
composition constraints and the unit constraints of `F` and `G`.

See more: schommer-pries-thesis-2d-extended-tqft p.276
See more: schommer-pries-thesis-2d-extended-tqft p.277
See more: schommer-pries-dualizability-low-dimensional p.8; schommer-pries-thesis-2d-extended-tqft p.276 ; schommer-pries-thesis-2d-extended-tqft p.277
Convention: composition is written in diagrammatic order, so the source's `G(f) ∘ σ_a` is `σ.app a ≫ G.map f`. The invertible 2-morphism of `f` is stored as the isomorphism `σ.naturality f : F.map f ≫ σ.app b ≅ σ.app a ≫ G.map f`; the source's `σ_f : G(f) ∘ σ_a ⇒ σ_b ∘ F(f)` is its inverse. -/
abbrev PseudonaturalTransformation (F G : Pseudofunctor A B) : Type max w₂ v₂ u₁ v₁ :=
  Pseudofunctor.StrongTrans F G

end CategoryTheory
