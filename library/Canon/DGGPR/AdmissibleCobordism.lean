/-
Admissible decorated cobordisms, and symmetric monoidal functors on them.
-/
import Canon.Bordism.SumDiffeomorph
import Canon.DGGPR.CobordismOperations
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The category of admissible decorated cobordisms

The morphisms of the admissible cobordism category are the decorated cobordisms with a projectively
coloured edge in every component away from the incoming boundary.  Over a semisimple category nothing
is asked, and every decorated cobordism is a morphism.

## Main definitions

* `DGGPR.DecoratedCobordism.IsAdmissibleCobordism`: the morphisms.
* `DGGPR.IsAdmissibleFunctor obj map μ ε`: these data form a symmetric monoidal functor.
-/

open BordismB CategoryTheory MonoidalCategory

universe w' w v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A decorated cobordism is a morphism of the admissible cobordism category if every component
disjoint from the incoming boundary contains an edge of the graph with a projective colour.  If every
object of `C` is projective, that is, if `C` is semisimple, the condition is void and every decorated
cobordism is one.

See more: rggpr-3-dimensional-tqfts p.28
See more: rggpr-3-dimensional-tqfts p.20 -/
def DecoratedCobordism.IsAdmissibleCobordism {S S' : DecoratedSurface C}
    (M : DecoratedCobordism S S') : Prop :=
  (∀ X : C, Projective X) ∨ M.IsAdmissible

/-- The data `obj`, `map`, `μ`, `ε` form a symmetric monoidal functor from the admissible cobordism
category, with disjoint union and the empty surface, to `V`: `map` is constant on diffeomorphism
classes, takes identity cylinders to identities and composites to composites, `μ` is natural, and `μ`,
`ε` agree with associators, unitors and symmetries, which are the mapping cylinders of the canonical
diffeomorphisms of disjoint unions.  If `C` is semisimple, this is a functor on all decorated cobordisms
(`DGGPR.isAdmissibleFunctor_iff_isGraphFunctor`).

See more: rggpr-3-dimensional-tqfts p.28
See more: rggpr-3-dimensional-tqfts p.36
Convention: a morphism is given by its representatives and every representative of each operation is taken; graphs are ribbon graphs with edges labelled by objects and coupons by morphisms of `C`, so the bichrome graphs without red edges; `V` is any symmetric monoidal category, for the source the vector spaces; `f ≫ g` is `f` followed by `g`. -/
structure IsAdmissibleFunctor {V : Type w} [Category.{w'} V] [MonoidalCategory V]
    [SymmetricCategory V] (obj : DecoratedSurface C → V)
    (map : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
      M.IsAdmissibleCobordism → (obj S ⟶ obj T))
    (μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T))
    (ε : 𝟙_ V ≅ obj DecoratedSurface.empty) : Prop where
  /-- Composites go to composites. -/
  map_comp : ∀ {S T U : DecoratedSurface C} (M₁ : DecoratedCobordism S T)
    (M₂ : DecoratedCobordism T U) (X : DecoratedCobordism S U) (h₁ : M₁.IsAdmissibleCobordism)
    (h₂ : M₂.IsAdmissibleCobordism) (h : X.IsAdmissibleCobordism),
    M₁.IsGluing M₂ X → map X h = map M₁ h₁ ≫ map M₂ h₂
  /-- `μ` is natural. -/
  μ_natural : ∀ {S T S' T' : DecoratedSurface C} (M : DecoratedCobordism S T)
    (M' : DecoratedCobordism S' T') (X : DecoratedCobordism (S.sum S') (T.sum T'))
    (hM : M.IsAdmissibleCobordism) (hM' : M'.IsAdmissibleCobordism) (hX : X.IsAdmissibleCobordism),
    M.IsDisjointUnion M' X →
      (map M hM ⊗ₘ map M' hM') ≫ (μ T T').hom = (μ S S').hom ≫ map X hX
  /-- Diffeomorphic cobordisms have the same image. -/
  map_congr : ∀ {S T : DecoratedSurface C} (M M' : DecoratedCobordism S T)
    (h : M.IsAdmissibleCobordism) (h' : M'.IsAdmissibleCobordism), M.IsDiffeomorphic M' →
      map M h = map M' h'
  /-- Identity cylinders go to identities. -/
  map_id : ∀ (S : DecoratedSurface C) (I : DecoratedCobordism S S) (h : I.IsAdmissibleCobordism),
    I.IsMappingCylinder (Diffeomorph.refl _ S.surface.carrier _) → map I h = 𝟙 (obj S)
  /-- The associativity condition. -/
  associativity : ∀ (S T U : DecoratedSurface C)
    (A : DecoratedCobordism ((S.sum T).sum U) (S.sum (T.sum U))) (h : A.IsAdmissibleCobordism),
    A.IsMappingCylinder (ClosedOrientedManifold.sumAssoc S.surface T.surface U.surface) →
      ((μ S T).hom ▷ obj U) ≫ (μ (S.sum T) U).hom ≫ map A h =
        (α_ (obj S) (obj T) (obj U)).hom ≫ (obj S ◁ (μ T U).hom) ≫ (μ S (T.sum U)).hom
  /-- The left unit condition. -/
  left_unitality : ∀ (S : DecoratedSurface C)
    (L : DecoratedCobordism (DecoratedSurface.empty.sum S) S) (h : L.IsAdmissibleCobordism),
    L.IsMappingCylinder (ClosedOrientedManifold.emptySum S.surface) →
      (λ_ (obj S)).hom =
        (ε.hom ▷ obj S) ≫ (μ DecoratedSurface.empty S).hom ≫ map L h
  /-- The right unit condition. -/
  right_unitality : ∀ (S : DecoratedSurface C)
    (R : DecoratedCobordism (S.sum DecoratedSurface.empty) S) (h : R.IsAdmissibleCobordism),
    R.IsMappingCylinder (ClosedOrientedManifold.sumEmpty S.surface) →
      (ρ_ (obj S)).hom =
        (obj S ◁ ε.hom) ≫ (μ S DecoratedSurface.empty).hom ≫ map R h
  /-- The symmetry condition. -/
  braided : ∀ (S T : DecoratedSurface C) (B : DecoratedCobordism (S.sum T) (T.sum S))
    (h : B.IsAdmissibleCobordism),
    B.IsMappingCylinder (ClosedOrientedManifold.sumComm S.surface T.surface) →
      (μ S T).hom ≫ map B h = (β_ (obj S) (obj T)).hom ≫ (μ T S).hom

end DGGPR
