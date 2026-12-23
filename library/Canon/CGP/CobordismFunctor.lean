/-
Functors and monoidal functors on the category of decorated cobordisms.
-/
import Canon.CGP.CobordismGluing
import Canon.CGP.StructureCylinder
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Functors on the category of decorated cobordisms

The decorated surfaces and the decorated cobordisms form a monoidal category `Cob`: its objects
are the decorated surfaces, its morphisms are the diffeomorphism classes of decorated
cobordisms, the composition is the gluing, the identities are the classes of the identity
cylinders, the tensor product is the disjoint union and the unit is the empty surface.

In the library the morphisms of `Cob` are handled by their representatives, the decorated
cobordisms, and its operations are relations between representatives
(`CGP.DecoratedCobordism.IsDiffeomorphic`, `CGP.DecoratedCobordism.IsGluing`,
`CGP.DecoratedCobordism.IsDisjointUnion`, the cylinders of `CGP.DecoratedCobordism.IsAssociator`
and of the unitors).  A functor from `Cob` is accordingly a map on decorated surfaces with a map
on decorated cobordisms which respects these relations.

## Main definitions

* `CGP.IsCobordismFunctor obj map`: `obj` and `map` form a functor from `Cob`.
* `CGP.IsMonoidalCobordismFunctor obj map μ ε`: with the coherence isomorphisms `μ` and `ε`,
  they form a monoidal functor from `Cob`.

## Main statements

* `CGP.IsCobordismFunctor.map_eq_of_eqvGen`: a functor from `Cob` takes one value on each
  diffeomorphism class of decorated cobordisms.
-/

open BordismB CategoryTheory MonoidalCategory

namespace CGP

variable {r : ℕ} [NeZero r]

/-- The map `obj` on decorated surfaces and the map `map` on decorated cobordisms form a
**functor from the category `Cob`** of decorated cobordisms to the category `C`.

The objects of `Cob` are the decorated surfaces and its morphisms are the diffeomorphism classes
of decorated cobordisms; the identity of `S` is the class of its identity cylinders, and the
composite of the classes of `M₁` and `M₂` is the class of their gluings.  So `map` sends a
decorated cobordism from `S` to `T` to a morphism from `obj S` to `obj T`, and

* diffeomorphic decorated cobordisms have the same image;
* the image of an identity cylinder of `S` is the identity of `obj S`;
* the image of a gluing of `M₁` and `M₂` is the composite of the images of `M₁` and `M₂`.

See more: bcgp-non-semisimple-tqft p.34
See more: bcgp-non-semisimple-tqft p.13
Convention: the morphisms of `Cob` are given by representatives: a functor is a map on decorated cobordisms constant on diffeomorphism classes; identities and composites are the relations `IsMappingCylinder` of the identity and `IsGluing`; `f ≫ g` is `f` followed by `g`. -/
structure IsCobordismFunctor {C : Type*} [Category C] (obj : DecoratedSurface r → C)
    (map : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T → (obj S ⟶ obj T)) : Prop where
  /-- Diffeomorphic decorated cobordisms have the same image. -/
  map_congr : ∀ {S T : DecoratedSurface r} (M M' : DecoratedCobordism S T),
    M.IsDiffeomorphic M' → map M = map M'
  /-- The image of an identity cylinder is an identity. -/
  map_id : ∀ (S : DecoratedSurface r) (I : DecoratedCobordism S S),
    I.IsMappingCylinder (Diffeomorph.refl _ S.surface.carrier _) → map I = 𝟙 (obj S)
  /-- The image of a gluing is the composite of the images. -/
  map_comp : ∀ {S T U : DecoratedSurface r} (M₁ : DecoratedCobordism S T)
    (M₂ : DecoratedCobordism T U) (X : DecoratedCobordism S U),
    M₁.IsGluing M₂ X → map X = map M₁ ≫ map M₂

/-- The functor `obj`, `map` from the category `Cob` of decorated cobordisms to the monoidal
category `C` is **monoidal with the coherence isomorphisms** `μ S T : obj S ⊗ obj T ≅ obj (S ⊔ T)`
and `ε : 𝟙 ≅ obj ∅`, for the monoidal structure of `Cob` whose tensor product is the disjoint
union and whose unit is the empty surface:

* `obj` and `map` form a functor from `Cob`;
* `μ` is natural: `μ ∘ (map M ⊗ map M') = map (M ⊔ M') ∘ μ` for every disjoint union `M ⊔ M'` of
  two decorated cobordisms;
* the associativity condition holds:
  `map a ∘ μ_{S ⊔ T, U} ∘ (μ_{S, T} ⊗ id) = μ_{S, T ⊔ U} ∘ (id ⊗ μ_{T, U}) ∘ α`, where `α` is the
  associator of `C` and `a` is any associator of the disjoint union of decorated surfaces;
* the left and right unit conditions hold: `map l ∘ μ_{∅, S} ∘ (ε ⊗ id)` is the left unitor of
  `obj S` and `map ρ ∘ μ_{S, ∅} ∘ (id ⊗ ε)` is its right unitor, where `l` and `ρ` are any left
  and right unitors of the disjoint union of decorated surfaces.

See more: bcgp-non-semisimple-tqft p.36
See more: bcgp-non-semisimple-tqft p.14
Convention: the conditions of Mathlib's `CategoryTheory.Functor.LaxMonoidal`, with isomorphisms `μ` and `ε`; the source's disjoint union is strict, here its associators and unitors are mapping cylinders of the canonical diffeomorphisms; every representative of them and of a disjoint union is taken. -/
structure IsMonoidalCobordismFunctor {C : Type*} [Category C] [MonoidalCategory C]
    (obj : DecoratedSurface r → C)
    (map : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T → (obj S ⟶ obj T))
    (μ : ∀ S T : DecoratedSurface r, obj S ⊗ obj T ≅ obj (S.sum T))
    (ε : 𝟙_ C ≅ obj (DecoratedSurface.empty r)) : Prop
    extends IsCobordismFunctor obj map where
  /-- The isomorphisms `μ` are natural with respect to decorated cobordisms. -/
  μ_natural : ∀ {S T S' T' : DecoratedSurface r} (M : DecoratedCobordism S T)
    (M' : DecoratedCobordism S' T') (X : DecoratedCobordism (S.sum S') (T.sum T')),
    M.IsDisjointUnion M' X → (map M ⊗ₘ map M') ≫ (μ T T').hom = (μ S S').hom ≫ map X
  /-- The associativity condition. -/
  associativity : ∀ (S T U : DecoratedSurface r)
    (A : DecoratedCobordism ((S.sum T).sum U) (S.sum (T.sum U))), A.IsAssociator →
      (μ S T).hom ▷ obj U ≫ (μ (S.sum T) U).hom ≫ map A =
        (α_ (obj S) (obj T) (obj U)).hom ≫ obj S ◁ (μ T U).hom ≫ (μ S (T.sum U)).hom
  /-- The left unit condition. -/
  left_unitality : ∀ (S : DecoratedSurface r)
    (L : DecoratedCobordism ((DecoratedSurface.empty r).sum S) S), L.IsLeftUnitor →
      (λ_ (obj S)).hom = ε.hom ▷ obj S ≫ (μ (DecoratedSurface.empty r) S).hom ≫ map L
  /-- The right unit condition. -/
  right_unitality : ∀ (S : DecoratedSurface r)
    (R : DecoratedCobordism (S.sum (DecoratedSurface.empty r)) S), R.IsRightUnitor →
      (ρ_ (obj S)).hom = obj S ◁ ε.hom ≫ (μ S (DecoratedSurface.empty r)).hom ≫ map R

/-- A functor from `Cob` is defined on the morphisms of `Cob`: decorated cobordisms joined by a
chain of diffeomorphisms, taken in either direction, have the same image. -/
theorem IsCobordismFunctor.map_eq_of_eqvGen {C : Type*} [Category C]
    {obj : DecoratedSurface r → C}
    {map : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    (h : IsCobordismFunctor obj map) {S T : DecoratedSurface r} {M M' : DecoratedCobordism S T}
    (hM : Relation.EqvGen DecoratedCobordism.IsDiffeomorphic M M') : map M = map M' := by
  induction hM with
  | rel _ _ h' => exact h.map_congr _ _ h'
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end CGP
