import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Adjoint equivalences in a bicategory

An adjunction in a bicategory consists of two 1-morphisms `f : a ⟶ b` and `g : b ⟶ a`, a unit
`η : 𝟙 a ⟶ f ≫ g` and a counit `ε : g ≫ f ⟶ 𝟙 b` subject to the two triangle identities; this is
Mathlib's `CategoryTheory.Bicategory.Adjunction`. Such an adjunction is an adjoint equivalence when
`η` and `ε` are invertible.

## Main definitions

* `CategoryTheory.Bicategory.IsAdjointEquivalence`: the unit and the counit of the
  adjunction are isomorphisms.
-/

namespace CategoryTheory.Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- An adjunction `(f, g, η, ε)` in a bicategory is an *adjoint equivalence* when its unit `η` and
its counit `ε` are both invertible 2-morphisms, that is, isomorphisms in the hom-categories
`a ⟶ a` and `b ⟶ b` in which they live.

See more: schommer-pries-thesis-2d-extended-tqft p.290
See more: schommer-pries-thesis-2d-extended-tqft p.289 -/
def IsAdjointEquivalence (adj : f ⊣ g) : Prop :=
  IsIso adj.unit ∧ IsIso adj.counit

end CategoryTheory.Bicategory
