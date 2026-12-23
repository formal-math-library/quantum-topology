import Canon.CategoryTheory.Enriched.DifferentialGraded
import Mathlib.CategoryTheory.MorphismProperty.Basic

/-!
# Quasi-isomorphisms of a differential graded category

Let `C` be a differential graded category over a commutative ring `k`. The category `Z⁰C` has the
objects of `C`, and its morphisms are the closed morphisms of degree `0`; it is
`EnrichedDGCategory.ZeroCycles k C`. Identifying two such morphisms when their difference is a
boundary gives the category `H⁰C`, which is `EnrichedDGCategory.HomotopyCategory k C`.

A morphism of `Z⁰C` is a quasi-isomorphism when its class in `H⁰C` is invertible.
-/

universe v u w

namespace CategoryTheory

namespace EnrichedDGCategory

variable (k : Type w) [CommRing k] (C : Type u) [EnrichedDGCategory.{v} k C]

/-- The quasi-isomorphisms of a differential graded category `C`: the morphisms `f : X ⟶ Y` of
`Z⁰C` (closed morphisms of degree `0`, `EnrichedDGCategory.ZeroCycles`) whose class in
`H₀ (Hom_C (X, Y))` is an isomorphism of `H⁰C`, the quotient of `Z⁰C` by the boundaries
(`EnrichedDGCategory.HomotopyCategory`).

See more: costello-tcft-calabi-yau p.21
See more: costello-tcft-calabi-yau p.22 -/
def quasiIso : MorphismProperty (ZeroCycles k C) :=
  fun _ _ f ↦ IsIso ((Quotient.functor (homotopyRel k C)).map f)

end EnrichedDGCategory

end CategoryTheory
