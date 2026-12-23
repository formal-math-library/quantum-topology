/-
Assignments of fields to spacetimes and to the closed manifolds between them, local under gluing.
-/
import Canon.ClassicalLanglands.AlgebraicStack
import Canon.FurtherNotions.LocalFields.FiberProduct
import Canon.FurtherNotions.LocalFields.SpacetimeClass

/-!
# Assignments of fields

A field theory starts from its fields: every manifold has a space of fields, a field on a bordism
`X` from `Y₀` to `Y₁` restricts to fields on `Y₀` and on `Y₁`, and the fields are local: a field
on a bordism glued from `X` and `X'` is a field on `X` and a field on `X'` that agree on the
manifold along which they are glued.  Fields can have isomorphisms, the gauge transformations of
a gauge theory, and they come in families, so that a space of fields is a stack; two fields agree
by an isomorphism, and the fibre product is that of stacks.

## Main definitions

* `BordismB.FieldAssignment 𝒢 J`: an assignment of fields to the manifolds of a class `𝒢` of
  spacetimes, whose spaces of fields are stacks for the topology `J`.
-/

universe v' u' v u w

open CategoryTheory
open FurtherNotions (SpacetimeClass toFiberProduct)

namespace BordismB

set_option linter.checkUnivs false in
/-- An **assignment of fields** to the manifolds of a class `𝒢` of spacetimes: a stack
`boundaryFields Y` for every closed manifold `Y` of the class, a stack `fields X` for every
spacetime `X`, and for every bordism `X` from `Y₀` to `Y₁` the field correspondence diagram

`boundaryFields Y₀ ← fields X → boundaryFields Y₁`

of the maps `source X` and `target X`, which restrict a field on `X` to the incoming and to the
outgoing boundary.  An object of `fields X` over an object `U` of the site is a family of fields
on `X` with parameters in `U`.

The fields are local.  When a bordism `Z` is glued from `X : Y₀ → Y₁` and `X' : Y₁ → Y₂`, the stack
of fields on `Z` is the fibre product of `target X` and `source X'`: the projections
`restrictLeft g` and `restrictRight g`, with the isomorphism `seam g` of their restrictions to `Y₁`,
give an equivalence from the fields on `Z` to the triples `(Φ, Φ', φ)` of a field `Φ` on `X`, a
field `Φ'` on `X'` and an isomorphism `φ` of their restrictions to `Y₁`.  The restriction of a field
on `Z` to `Y₀` is that of its piece on `X`, and its restriction to `Y₂` is that of its piece on
`X'`.

See more: fht-consistent-orientation-moduli p.3
See more: freed-remarks-chern-simons p.8
See more: freed-remarks-chern-simons p.9
Convention: a stack is a category fibred in groupoids over a site, with descent; maps of stacks are functors over `𝒮`. The site `(𝒮, J)` and the class `𝒢` of smooth manifolds, of dimension `m + 1 ≥ 1` with boundaries of dimension `m`, are left open. A composite of `X` and `X'` is any bordism glued from them. -/
structure FieldAssignment {m : ℕ} (𝒢 : SpacetimeClass.{w} m) {𝒮 : Type u} [Category.{v} 𝒮]
    (J : GrothendieckTopology 𝒮) where
  /-- The fields on a closed manifold. -/
  boundaryFields : 𝒢.Boundary → BasedCategory.{v', u'} 𝒮
  /-- The fields on a spacetime. -/
  fields : 𝒢.Spacetime → BasedCategory.{v', u'} 𝒮
  /-- The fields on a closed manifold form a stack. -/
  isStack_boundaryFields (Y : 𝒢.Boundary) : (boundaryFields Y).p.IsStackInGroupoids J
  /-- The fields on a spacetime form a stack. -/
  isStack_fields (X : 𝒢.Spacetime) : (fields X).p.IsStackInGroupoids J
  /-- The restriction of the fields on a bordism to the incoming boundary. -/
  source {Y₀ Y₁ : 𝒢.Boundary} (X : 𝒢.Bordism Y₀ Y₁) : fields (𝒢.spacetime X) ⟶ boundaryFields Y₀
  /-- The restriction of the fields on a bordism to the outgoing boundary. -/
  target {Y₀ Y₁ : 𝒢.Boundary} (X : 𝒢.Bordism Y₀ Y₁) : fields (𝒢.spacetime X) ⟶ boundaryFields Y₁
  /-- The restriction of the fields on a glued bordism to its first piece. -/
  restrictLeft {Y₀ Y₁ Y₂ : 𝒢.Boundary} {X : 𝒢.Bordism Y₀ Y₁} {X' : 𝒢.Bordism Y₁ Y₂}
    {Z : 𝒢.Bordism Y₀ Y₂} (g : 𝒢.Gluing X X' Z) : fields (𝒢.spacetime Z) ⟶ fields (𝒢.spacetime X)
  /-- The restriction of the fields on a glued bordism to its second piece. -/
  restrictRight {Y₀ Y₁ Y₂ : 𝒢.Boundary} {X : 𝒢.Bordism Y₀ Y₁} {X' : 𝒢.Bordism Y₁ Y₂}
    {Z : 𝒢.Bordism Y₀ Y₂} (g : 𝒢.Gluing X X' Z) : fields (𝒢.spacetime Z) ⟶ fields (𝒢.spacetime X')
  /-- The two pieces of a field on a glued bordism agree on the manifold between them. -/
  seam {Y₀ Y₁ Y₂ : 𝒢.Boundary} {X : 𝒢.Bordism Y₀ Y₁} {X' : 𝒢.Bordism Y₁ Y₂}
    {Z : 𝒢.Bordism Y₀ Y₂} (g : 𝒢.Gluing X X' Z) :
    restrictLeft g ≫ target X ≅ restrictRight g ≫ source X'
  /-- Locality: the fields on a glued bordism are the fibre product of those on its pieces. -/
  isEquivalence_toFiberProduct {Y₀ Y₁ Y₂ : 𝒢.Boundary} {X : 𝒢.Bordism Y₀ Y₁}
    {X' : 𝒢.Bordism Y₁ Y₂} {Z : 𝒢.Bordism Y₀ Y₂} (g : 𝒢.Gluing X X' Z) :
    (toFiberProduct (seam g)).IsEquivalence
  /-- The restriction of a field on a glued bordism to the incoming boundary is the restriction of
  its first piece. -/
  source_restriction {Y₀ Y₁ Y₂ : 𝒢.Boundary} {X : 𝒢.Bordism Y₀ Y₁} {X' : 𝒢.Bordism Y₁ Y₂}
    {Z : 𝒢.Bordism Y₀ Y₂} (g : 𝒢.Gluing X X' Z) :
    Nonempty (restrictLeft g ≫ source X ≅ source Z)
  /-- The restriction of a field on a glued bordism to the outgoing boundary is the restriction of
  its second piece. -/
  target_restriction {Y₀ Y₁ Y₂ : 𝒢.Boundary} {X : 𝒢.Bordism Y₀ Y₁} {X' : 𝒢.Bordism Y₁ Y₂}
    {Z : 𝒢.Bordism Y₀ Y₂} (g : 𝒢.Gluing X X' Z) :
    Nonempty (restrictRight g ≫ target X' ≅ target Z)

end BordismB
