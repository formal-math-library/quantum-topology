/-
Symmetric monoidal functors on all decorated cobordisms.
-/
import Canon.Bordism.SumDiffeomorph
import Canon.DGGPR.CobordismOperations
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Symmetric monoidal functors on decorated cobordisms

The decorated cobordisms, without an admissibility condition, are the morphisms of the symmetric
monoidal category of surfaces and bordisms with coloured ribbon graphs of Reshetikhin and Turaev.
A functor on it is given on representatives.

## Main definitions

* `DGGPR.IsGraphFunctor obj map μ ε`: these data form a symmetric monoidal functor.
-/

open BordismB CategoryTheory MonoidalCategory

universe w w' v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The data `obj`, `map`, `μ`, `ε` form a symmetric monoidal functor to `V` from the category of
decorated surfaces and all decorated cobordisms: `map` is constant on diffeomorphism classes,
takes identity cylinders to identities and composites to composites, `μ` is natural, and `μ`, `ε`
agree with associators, unitors and symmetries, the mapping cylinders of the canonical
diffeomorphisms of disjoint unions.

See more: cmrss-reshetikhin-turaev-tqfts p.12
Convention: morphisms are given by representatives and every representative of each operation is taken; `f ≫ g` is `f` followed by `g`; `μ` and `ε` are isomorphisms. -/
structure IsGraphFunctor {V : Type w} [Category.{w'} V] [MonoidalCategory V] [BraidedCategory V]
    (obj : DecoratedSurface C → V)
    (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
    (μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T))
    (ε : 𝟙_ V ≅ obj DecoratedSurface.empty) : Prop where
  /-- Composites go to composites. -/
  map_comp : ∀ {S T U : DecoratedSurface C} (M₁ : DecoratedCobordism S T)
    (M₂ : DecoratedCobordism T U) (X : DecoratedCobordism S U),
    M₁.IsGluing M₂ X → map X = map M₁ ≫ map M₂
  /-- `μ` is natural. -/
  μ_natural : ∀ {S T S' T' : DecoratedSurface C} (M : DecoratedCobordism S T)
    (M' : DecoratedCobordism S' T') (X : DecoratedCobordism (S.sum S') (T.sum T')),
    M.IsDisjointUnion M' X → (map M ⊗ₘ map M') ≫ (μ T T').hom = (μ S S').hom ≫ map X
  /-- Diffeomorphic cobordisms have the same image. -/
  map_congr : ∀ {S T : DecoratedSurface C} (M M' : DecoratedCobordism S T),
    M.IsDiffeomorphic M' → map M = map M'
  /-- Identity cylinders go to identities. -/
  map_id : ∀ (S : DecoratedSurface C) (I : DecoratedCobordism S S),
    I.IsMappingCylinder (Diffeomorph.refl _ S.surface.carrier _) → map I = 𝟙 (obj S)
  /-- The associativity condition. -/
  associativity : ∀ (S T U : DecoratedSurface C)
    (A : DecoratedCobordism ((S.sum T).sum U) (S.sum (T.sum U))),
    A.IsMappingCylinder (ClosedOrientedManifold.sumAssoc S.surface T.surface U.surface) →
      ((μ S T).hom ▷ obj U) ≫ (μ (S.sum T) U).hom ≫ map A =
        (α_ (obj S) (obj T) (obj U)).hom ≫ (obj S ◁ (μ T U).hom) ≫ (μ S (T.sum U)).hom
  /-- The left unit condition. -/
  left_unitality : ∀ (S : DecoratedSurface C)
    (L : DecoratedCobordism (DecoratedSurface.empty.sum S) S),
    L.IsMappingCylinder (ClosedOrientedManifold.emptySum S.surface) →
      (λ_ (obj S)).hom = (ε.hom ▷ obj S) ≫ (μ DecoratedSurface.empty S).hom ≫ map L
  /-- The right unit condition. -/
  right_unitality : ∀ (S : DecoratedSurface C)
    (R : DecoratedCobordism (S.sum DecoratedSurface.empty) S),
    R.IsMappingCylinder (ClosedOrientedManifold.sumEmpty S.surface) →
      (ρ_ (obj S)).hom = (obj S ◁ ε.hom) ≫ (μ S DecoratedSurface.empty).hom ≫ map R
  /-- The symmetry condition. -/
  braided : ∀ (S T : DecoratedSurface C) (B : DecoratedCobordism (S.sum T) (T.sum S)),
    B.IsMappingCylinder (ClosedOrientedManifold.sumComm S.surface T.surface) →
      (μ S T).hom ≫ map B = (β_ (obj S) (obj T)).hom ≫ (μ T S).hom

end DGGPR
