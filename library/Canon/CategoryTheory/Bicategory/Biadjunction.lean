import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Biadjoint pairs of 1-morphisms

Two 1-morphisms `f : a ⟶ b` and `g : b ⟶ a` of a bicategory are biadjoint when `g` is both a
left and a right adjoint of `f`.  `CategoryTheory.Bicategory.Biadjunction f g` is the data making
them so: an adjunction `g ⊣ f` and an adjunction `f ⊣ g`, in the sense of Mathlib's
`Bicategory.Adjunction`.
-/

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

/-- A biadjoint structure for two 1-morphisms `f : a ⟶ b` and `g : b ⟶ a` of a bicategory: an
adjunction `g ⊣ f` and an adjunction `f ⊣ g`, both kept as data.  The first has a unit
`𝟙 b ⟶ g ≫ f` and a counit `f ≫ g ⟶ 𝟙 a`, the second a unit `𝟙 a ⟶ f ≫ g` and a counit
`g ≫ f ⟶ 𝟙 b`, and each pair satisfies the two zig-zag identities of Mathlib's
`Bicategory.Adjunction`.  The 1-morphism `f` is biadjoint to `g` when
`Nonempty (Biadjunction f g)`.

Convention: composites are in diagrammatic order, so `g ≫ f : b ⟶ b` is `g` followed by `f`.
In a bicategory the zig-zag identities hold up to the unitors and the associator; in a strict
2-category these are identities and the zig-zag composites are identity 2-morphisms.

See more: lauda-categorification-quantum-sl2 p.20
See more: lauda-categorification-quantum-sl2 p.21 -/
structure Biadjunction (f : a ⟶ b) (g : b ⟶ a) where
  /-- The adjunction `g ⊣ f`, with unit `𝟙 b ⟶ g ≫ f` and counit `f ≫ g ⟶ 𝟙 a`. -/
  leftAdj : g ⊣ f
  /-- The adjunction `f ⊣ g`, with unit `𝟙 a ⟶ f ≫ g` and counit `g ≫ f ⟶ 𝟙 b`. -/
  rightAdj : f ⊣ g

end CategoryTheory.Bicategory
