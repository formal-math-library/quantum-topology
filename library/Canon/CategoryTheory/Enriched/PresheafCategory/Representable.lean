/-
Representable presheaves of sets on a small category, for the tests of the enriched presheaf
category.
-/
import Canon.Lemmas.CategoryTheory.Enriched.TypeEnd
import Mathlib.CategoryTheory.Enriched.Opposite
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
# Representable presheaves of sets

A small category is a small category enriched over sets.  This file gives it that enrichment, as
a definition to be switched on locally, and defines the representable presheaf `C(-, c₀)` of an
object `c₀` as a presheaf enriched over sets.  They are the data of tests of
`CategoryTheory.enrichedPresheafCategory`.
-/

namespace CategoryTheory.TypePresheaf

universe w

open MonoidalCategory Opposite

attribute [local instance] MonoidalClosed.enrichedCategorySelf

/-- A small category as a category enriched over sets. -/
abbrev enriched (C : Type w) [Category.{w} C] : EnrichedCategory (Type w) C :=
  enrichedCategoryTypeOfCategory C

attribute [local instance low] enriched

variable {C : Type w} [Category.{w} C]

/-- The representable presheaf `C(-, c₀)` of an object `c₀` of a small category, enriched over
sets: a morphism `u : c' ⟶ c` acts by `p ↦ u ≫ p`. -/
abbrev representable (c₀ : C) : EnrichedFunctor (Type w) Cᵒᵖ (Type w) where
  obj c := (c.unop ⟶ c₀)
  map c c' := ↾fun (u : c'.unop ⟶ c.unop) => ↾fun (p : c.unop ⟶ c₀) => u ≫ p
  map_id c := ConcreteCategory.hom_ext _ _ fun _ =>
    ConcreteCategory.hom_ext (C := Type w) (X := (c.unop ⟶ c₀)) (Y := (c.unop ⟶ c₀)) _ _
      fun p => Category.id_comp p
  map_comp c _ c'' := ConcreteCategory.hom_ext _ _ fun x =>
    ConcreteCategory.hom_ext (C := Type w) (X := (c.unop ⟶ c₀)) (Y := (c''.unop ⟶ c₀)) _ _
      fun p => Category.assoc x.2 x.1 p

end CategoryTheory.TypePresheaf
