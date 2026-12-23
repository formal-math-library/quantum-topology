/-
Symmetric monoidal functors on admissible decorated cobordisms.
-/
import Canon.Bordism.SumDiffeomorph
import Canon.DGGPR.CobordismOperations
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Symmetric monoidal functors on admissible decorated cobordisms

The admissible decorated cobordisms are the morphisms of a symmetric monoidal category.  A functor
on it is given on representatives, respecting the relations that define the operations.

## Main definitions

* `DGGPR.IsAdmissibleTQFT obj map μ ε`: these data form a symmetric monoidal functor.
-/

open BordismB CategoryTheory MonoidalCategory

universe w' w v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The data `obj`, `map`, `μ`, `ε` form a symmetric monoidal functor from the category of
admissible decorated cobordisms, with disjoint union and the empty surface, to `V`: `map` is
constant on diffeomorphism classes, takes identity cylinders to identities and composites to
composites, `μ` is natural, and `μ`, `ε` agree with associators, unitors and symmetries, which
are the mapping cylinders of the canonical diffeomorphisms of disjoint unions.

See more: rggpr-3-dimensional-tqfts p.28
See more: rggpr-3-dimensional-tqfts p.36
See more: cmrss-reshetikhin-turaev-tqfts p.12
Convention: a morphism is given by its representatives and every representative of each operation is taken; graphs are ribbon graphs with edges labelled by objects and coupons by morphisms of `C`, so the bichrome graphs without red edges; `C` is any category in which such graphs can be coloured and `V` any symmetric monoidal category, for the source a finite ribbon category and the vector spaces; `f ≫ g` is `f` followed by `g`. -/
structure IsAdmissibleTQFT {V : Type w} [Category.{w'} V] [MonoidalCategory V] [SymmetricCategory V]
    (obj : DecoratedSurface C → V)
    (map : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
      M.IsAdmissible → (obj S ⟶ obj T))
    (μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T))
    (ε : 𝟙_ V ≅ obj DecoratedSurface.empty) : Prop where
  /-- Composites go to composites. -/
  map_comp : ∀ {S T U : DecoratedSurface C} (M₁ : DecoratedCobordism S T)
    (M₂ : DecoratedCobordism T U) (X : DecoratedCobordism S U) (h₁ : M₁.IsAdmissible)
    (h₂ : M₂.IsAdmissible) (h : X.IsAdmissible),
    M₁.IsGluing M₂ X → map X h = map M₁ h₁ ≫ map M₂ h₂
  /-- `μ` is natural. -/
  μ_natural : ∀ {S T S' T' : DecoratedSurface C} (M : DecoratedCobordism S T)
    (M' : DecoratedCobordism S' T') (X : DecoratedCobordism (S.sum S') (T.sum T'))
    (hM : M.IsAdmissible) (hM' : M'.IsAdmissible) (hX : X.IsAdmissible),
    M.IsDisjointUnion M' X →
      (map M hM ⊗ₘ map M' hM') ≫ (μ T T').hom = (μ S S').hom ≫ map X hX
  /-- Diffeomorphic cobordisms have the same image. -/
  map_congr : ∀ {S T : DecoratedSurface C} (M M' : DecoratedCobordism S T)
    (h : M.IsAdmissible) (h' : M'.IsAdmissible), M.IsDiffeomorphic M' → map M h = map M' h'
  /-- Identity cylinders go to identities. -/
  map_id : ∀ (S : DecoratedSurface C) (I : DecoratedCobordism S S) (h : I.IsAdmissible),
    I.IsMappingCylinder (Diffeomorph.refl _ S.surface.carrier _) → map I h = 𝟙 (obj S)
  /-- The associativity condition. -/
  associativity : ∀ (S T U : DecoratedSurface C)
    (A : DecoratedCobordism ((S.sum T).sum U) (S.sum (T.sum U))) (h : A.IsAdmissible),
    A.IsMappingCylinder (ClosedOrientedManifold.sumAssoc S.surface T.surface U.surface) →
      ((μ S T).hom ▷ obj U) ≫ (μ (S.sum T) U).hom ≫ map A h =
        (α_ (obj S) (obj T) (obj U)).hom ≫ (obj S ◁ (μ T U).hom) ≫ (μ S (T.sum U)).hom
  /-- The left unit condition. -/
  left_unitality : ∀ (S : DecoratedSurface C)
    (L : DecoratedCobordism (DecoratedSurface.empty.sum S) S) (h : L.IsAdmissible),
    L.IsMappingCylinder (ClosedOrientedManifold.emptySum S.surface) →
      (λ_ (obj S)).hom =
        (ε.hom ▷ obj S) ≫ (μ DecoratedSurface.empty S).hom ≫ map L h
  /-- The right unit condition. -/
  right_unitality : ∀ (S : DecoratedSurface C)
    (R : DecoratedCobordism (S.sum DecoratedSurface.empty) S) (h : R.IsAdmissible),
    R.IsMappingCylinder (ClosedOrientedManifold.sumEmpty S.surface) →
      (ρ_ (obj S)).hom =
        (obj S ◁ ε.hom) ≫ (μ S DecoratedSurface.empty).hom ≫ map R h
  /-- The symmetry condition. -/
  braided : ∀ (S T : DecoratedSurface C) (B : DecoratedCobordism (S.sum T) (T.sum S))
    (h : B.IsAdmissible),
    B.IsMappingCylinder (ClosedOrientedManifold.sumComm S.surface T.surface) →
      (μ S T).hom ≫ map B h = (β_ (obj S) (obj T)).hom ≫ (μ T S).hom

end DGGPR
