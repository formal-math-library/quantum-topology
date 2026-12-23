import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

/-!
# Modifications between transformations of homomorphisms of bicategories

A modification between two strong (pseudonatural) transformations of homomorphisms of
bicategories assigns to every object a 2-morphism between their components, compatible with the
invertible 2-morphisms that the transformations attach to the 1-morphisms.

## Main definition

* `CategoryTheory.Bicategory.Modification σ θ`: the modifications from `σ` to `θ`. This is
  `CategoryTheory.Pseudofunctor.StrongTrans.Modification σ θ` of Mathlib.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace CategoryTheory.Bicategory

/-- A *modification* `Γ : σ → θ` between strong transformations `σ` and `θ` of homomorphisms
(pseudofunctors) `F` and `G` from the bicategory `A` to the bicategory `B`: for every object `a`
of `A` a 2-morphism `Γ.app a : σ.app a ⟶ θ.app a` of `B`, such that for every 1-morphism
`f : a ⟶ b` of `A` the two composite 2-morphisms from `F.map f ≫ σ.app b` to
`θ.app a ≫ G.map f`, one through `F.map f ≫ θ.app b` and the structure 2-morphism of `θ`, the
other through the structure 2-morphism of `σ` and `σ.app a ≫ G.map f`, are equal.

Convention: 1-morphisms compose in diagrammatic order, and the invertible structure 2-morphism of a strong transformation is stored as `σ.naturality f : F.map f ≫ σ.app b ≅ σ.app a ≫ G.map f`, as in `Pseudofunctor.StrongTrans`; read through its inverse, from `σ.app a ≫ G.map f` to `F.map f ≫ σ.app b`, the condition says the same.

See more: schommer-pries-thesis-2d-extended-tqft p.277
See more: schommer-pries-thesis-2d-extended-tqft p.278 -/
abbrev Modification {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
    {F G : Pseudofunctor A B} (σ θ : Pseudofunctor.StrongTrans F G) : Type (max u₁ w₂) :=
  Pseudofunctor.StrongTrans.Modification σ θ

end CategoryTheory.Bicategory
