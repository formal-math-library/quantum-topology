import Canon.Bordism.SumDiffeomorph
import Canon.DGGPR.CobordismOperations
import Canon.DGGPR.StateSpace
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Symmetric monoidal functors on admissible bichrome cobordisms

The admissible cobordisms with bichrome graphs are the morphisms of a symmetric monoidal category.
A functor on it is given on representatives, respecting the relations that define the operations.

## Main definitions

* `DGGPR.IsBichromeTQFT obj map μ ε`: these data form a symmetric monoidal functor.
-/

open BordismB CategoryTheory MonoidalCategory Set

universe w' w v u

namespace DGGPR

variable {C : Type u} [Category.{v} C]

/-- The blue marked points of a disjoint union are those of the two surfaces. -/
theorem DecoratedSurface.blue_sum (S T : DecoratedSurface C) :
    (S.sum T).blue = S.blue.sum T.blue := by
  have h (E : ExtendedSurface) {m m' : Set (MarkedPoint (BichromeColour C) E.surface)}
      (e : m = m') hf hf' hi hi' : DecoratedSurface.mk E m hf hi = ⟨E, m', hf', hi'⟩ := by
    subst e
    rfl
  refine h _ ((image_union _ _ _).trans (congrArg₂ (· ∪ ·) ?_ ?_)) _ _ _ _
  · exact (image_image _ _ _).trans (image_image MarkedPoint.inl MarkedPoint.blue _).symm
  · exact (image_image _ _ _).trans (image_image MarkedPoint.inr MarkedPoint.blue _).symm

variable [MonoidalCategory C] [RigidCategory C] {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}

/-- The data `obj`, `map`, `μ`, `ε` form a **symmetric monoidal functor** from the category of
admissible cobordisms with bichrome graphs, with disjoint union and the empty surface, to `V`:
`map` is constant on diffeomorphism classes, takes identity cylinders to identities and composites
to composites, `μ` is natural, and `μ`, `ε` agree with associators, unitors and symmetries, which
are the mapping cylinders of the canonical diffeomorphisms of disjoint unions.

See more: rggpr-3-dimensional-tqfts p.28
See more: rggpr-3-dimensional-tqfts p.36
Convention: a morphism is given by its representatives and every representative of each operation is taken; `V` is any symmetric monoidal category, for the source the vector spaces; `f ≫ g` is `f` followed by `g`. -/
structure IsBichromeTQFT {V : Type w} [Category.{w'} V] [MonoidalCategory V] [SymmetricCategory V]
    (obj : DecoratedSurface C → V)
    (map : ∀ {S T : DecoratedSurface C} (M : BichromeCobordism i S T),
      M.IsAdmissible → (obj S ⟶ obj T))
    (μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T))
    (ε : 𝟙_ V ≅ obj DecoratedSurface.empty) : Prop where
  /-- Composites go to composites. -/
  map_comp : ∀ {S T U : DecoratedSurface C} (M₁ : BichromeCobordism i S T)
    (M₂ : BichromeCobordism i T U) (X : BichromeCobordism i S U) (h₁ : M₁.IsAdmissible)
    (h₂ : M₂.IsAdmissible) (h : X.IsAdmissible),
    M₁.toDecorated.IsGluing M₂.toDecorated X.toDecorated → map X h = map M₁ h₁ ≫ map M₂ h₂
  /-- `μ` is natural. -/
  μ_natural : ∀ {S T S' T' : DecoratedSurface C} (M : BichromeCobordism i S T)
    (M' : BichromeCobordism i S' T') (X : BichromeCobordism i (S.sum S') (T.sum T'))
    (hM : M.IsAdmissible) (hM' : M'.IsAdmissible) (hX : X.IsAdmissible),
    M.toDecorated.IsDisjointUnion M'.toDecorated
      (cast (by rw [DecoratedSurface.blue_sum, DecoratedSurface.blue_sum]) X.toDecorated) →
      (map M hM ⊗ₘ map M' hM') ≫ (μ T T').hom = (μ S S').hom ≫ map X hX
  /-- Diffeomorphic cobordisms have the same image. -/
  map_congr : ∀ {S T : DecoratedSurface C} (M M' : BichromeCobordism i S T)
    (h : M.IsAdmissible) (h' : M'.IsAdmissible),
    M.toDecorated.IsDiffeomorphic M'.toDecorated → map M h = map M' h'
  /-- Identity cylinders go to identities. -/
  map_id : ∀ (S : DecoratedSurface C) (I : BichromeCobordism i S S) (h : I.IsAdmissible),
    I.IsMappingCylinder (Diffeomorph.refl _ _ _) → map I h = 𝟙 (obj S)
  /-- The associativity condition. -/
  associativity : ∀ (S T U : DecoratedSurface C)
    (A : BichromeCobordism i ((S.sum T).sum U) (S.sum (T.sum U))) (h : A.IsAdmissible),
    A.IsMappingCylinder (ClosedOrientedManifold.sumAssoc S.surface T.surface U.surface) →
      ((μ S T).hom ▷ obj U) ≫ (μ (S.sum T) U).hom ≫ map A h =
        (α_ (obj S) (obj T) (obj U)).hom ≫ (obj S ◁ (μ T U).hom) ≫ (μ S (T.sum U)).hom
  /-- The left unit condition. -/
  left_unitality : ∀ (S : DecoratedSurface C)
    (L : BichromeCobordism i (DecoratedSurface.empty.sum S) S) (h : L.IsAdmissible),
    L.IsMappingCylinder (ClosedOrientedManifold.emptySum S.surface) →
      (λ_ (obj S)).hom = (ε.hom ▷ obj S) ≫ (μ DecoratedSurface.empty S).hom ≫ map L h
  /-- The right unit condition. -/
  right_unitality : ∀ (S : DecoratedSurface C)
    (R : BichromeCobordism i (S.sum DecoratedSurface.empty) S) (h : R.IsAdmissible),
    R.IsMappingCylinder (ClosedOrientedManifold.sumEmpty S.surface) →
      (ρ_ (obj S)).hom = (obj S ◁ ε.hom) ≫ (μ S DecoratedSurface.empty).hom ≫ map R h
  /-- The symmetry condition. -/
  braided : ∀ (S T : DecoratedSurface C) (B : BichromeCobordism i (S.sum T) (T.sum S))
    (h : B.IsAdmissible),
    B.IsMappingCylinder (ClosedOrientedManifold.sumComm S.surface T.surface) →
      (μ S T).hom ≫ map B h = (β_ (obj S) (obj T)).hom ≫ (μ T S).hom

end DGGPR
