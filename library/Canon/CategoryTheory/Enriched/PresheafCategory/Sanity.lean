import Canon.CategoryTheory.Enriched.PresheafCategory
import Canon.CategoryTheory.Enriched.PresheafCategory.Representable
import Canon.CategoryTheory.Enriched.FreeCocompletion.Sanity

namespace CategoryTheory

universe w u

open MonoidalCategory Limits Opposite FreeCocompletionSanity

attribute [local instance] MonoidalClosed.enrichedCategorySelf

section General

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
  [MonoidalClosed V] {C : Type w} [EnrichedCategory V C]
  [∀ F G : EnrichedFunctor V Cᵒᵖ V, HasEnrichedEnd F G]

/-- The hom-object of `Free(C)` from `F` to `G` is the enriched end `∫_c V(F c, G c)`. -/
theorem enrichedPresheafCategory_hom (F G : EnrichedFunctor V Cᵒᵖ V) :
    (enrichedPresheafCategory V C).Hom F G = enrichedEnd F G :=
  rfl

/-- The identity of `F` in `Free(C)` is, at each `c`, the identity of `F c`. -/
theorem enrichedPresheafCategory_id_π (F : EnrichedFunctor V Cᵒᵖ V) (c : Cᵒᵖ) :
    (enrichedPresheafCategory V C).id F ≫ enrichedEnd.π F F c = eId V (F.obj c) :=
  FreeCocompletion.endLift_π _ c

/-- The composition of `Free(C)` is, at each `c`, the composition of `V` on the components. -/
theorem enrichedPresheafCategory_comp_π (F G H : EnrichedFunctor V Cᵒᵖ V) (c : Cᵒᵖ) :
    (enrichedPresheafCategory V C).comp F G H ≫ enrichedEnd.π F H c =
      (enrichedEnd.π F G c ⊗ₘ enrichedEnd.π G H c) ≫ eComp V (F.obj c) (G.obj c) (H.obj c) :=
  FreeCocompletion.endLift_π _ c

/-- The universal property of the hom-objects of `Free(C)`: a `V`-natural family of morphisms
`A ⟶ V(F c, G c)` is the family of components of exactly one morphism from `A` to the hom-object
from `F` to `G`. -/
theorem existsUnique_hom_enrichedPresheafCategory (F G : EnrichedFunctor V Cᵒᵖ V) {A : V}
    (σ : GradedNatTrans ((Center.ofBraided V).obj A) F G) :
    ∃! f : A ⟶ (enrichedPresheafCategory V C).Hom F G,
      ∀ c, f ≫ enrichedEnd.π F G c = σ.app c :=
  ⟨FreeCocompletion.endLift σ, fun c => FreeCocompletion.endLift_π σ c, fun f hf =>
    FreeCocompletion.enrichedEnd_ext fun c => by rw [hf c, FreeCocompletion.endLift_π]⟩

/-- The components of a morphism into a hom-object of `Free(C)` are `V`-natural: the two
composites `A ⊗ Cᵒᵖ(c, c') ⟶ V(F c, G c')`, through the action of `F` and through the action of
`G`, agree. -/
theorem enrichedPresheafCategory_hom_naturality (F G : EnrichedFunctor V Cᵒᵖ V) {A : V}
    (f : A ⟶ (enrichedPresheafCategory V C).Hom F G) (c c' : Cᵒᵖ) :
    (β_ A (c ⟶[V] c')).hom ≫ (F.map c c' ⊗ₘ (f ≫ enrichedEnd.π F G c')) ≫ eComp V _ _ _ =
      ((f ≫ enrichedEnd.π F G c) ⊗ₘ G.map c c') ≫ eComp V _ _ _ :=
  ((enrichedNatTransYoneda F G).map f.op (enrichedNatTransYoneda F G).reprx).naturality c c'

/-- `Free(C)` is the enriched functor category `V^{Cᵒᵖ}`: every structure of `V`-category on the
`V`-functors `Cᵒᵖ ⥤ V` whose composition and identities are componentwise on the ends (a term of
`EnrichedFunctorCategory V Cᵒᵖ V`) is the `V`-category `enrichedPresheafCategory V C`. -/
theorem enrichedCategory_eq_enrichedPresheafCategory (S : EnrichedFunctorCategory V Cᵒᵖ V) :
    (EnrichedFunctorCategory.enrichedCategory S : EnrichedCategory V (EnrichedFunctor V Cᵒᵖ V)) =
      enrichedPresheafCategory V C := by
  have hid : (enrichedPresheafCategory V C).id = S.id := funext fun F =>
    FreeCocompletion.enrichedEnd_ext fun c => by
      rw [S.id_π]
      exact enrichedPresheafCategory_id_π F c
  have hcomp : (enrichedPresheafCategory V C).comp = S.comp :=
    funext fun F => funext fun G => funext fun H => FreeCocompletion.enrichedEnd_ext fun c => by
      rw [S.comp_π]
      exact enrichedPresheafCategory_comp_π F G H c
  obtain ⟨c, hc, i, hi, l, r, a⟩ := S
  subst hid hcomp
  rfl

end General

section Complete

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
  [MonoidalClosed V] [HasLimits V] {C : Type w} [EnrichedCategory V C]

/-- In the source's setting, where `V` has all small limits, `Free(C)` is defined for every small
`V`-category `C`, and its hom-object from `F` to `G` is the classical end: the equalizer of the
two morphisms `∏_c V(F c, G c) ⇉ ∏_{c, c'} [Cᵒᵖ(c, c'), V(F c, G c')]` given by the action of
`F` and by the action of `G`. -/
theorem nonempty_enrichedPresheafCategory_hom_iso_equalizer (F G : EnrichedFunctor V Cᵒᵖ V) :
    Nonempty ((enrichedPresheafCategory V C).Hom F G ≅ equalizer (endLeft F G) (endRight F G)) :=
  ⟨(Functor.representableBy _).uniqueUpToIso (endRepresentableBy F G)⟩

end Complete

section Yoneda

variable {C : Type w} [Category.{w} C]

attribute [local instance low] TypePresheaf.enriched

/-- The family of the Yoneda lemma over sets, `y ↦ (p ↦ F(p) y)` from `F c₀` to the maps
`C(c, c₀) → F c`, is natural in `c` (plumbing for `nonempty_hom_representable_iso`). -/
def yonedaFamily (c₀ : C) (F : EnrichedFunctor (Type w) Cᵒᵖ (Type w)) :
    GradedNatTrans ((Center.ofBraided (Type w)).obj (F.obj (op c₀))) (TypePresheaf.representable c₀) F where
  app c := ↾fun y => ↾fun (p : c.unop ⟶ c₀) => (F.map (op c₀) c p).hom y
  naturality X Y := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine ConcreteCategory.hom_ext (C := Type w) _ _ fun p => ?_
    exact types_congr_hom (types_congr_hom (F.map_comp (op c₀) X Y) (p, x.2)) x.1

/-- The Yoneda lemma in `Free(C)` over sets, for a small category `C`: the hom-object from the
representable presheaf `C(-, c₀)` to a presheaf `F` is the set `F c₀`. -/
theorem nonempty_hom_representable_iso (c₀ : C) (F : EnrichedFunctor (Type w) Cᵒᵖ (Type w)) :
    Nonempty ((enrichedPresheafCategory (Type w) C).Hom (TypePresheaf.representable c₀) F ≅
      F.obj (op c₀)) := by
  refine ⟨{ hom := ↾fun x => ((enrichedEnd.π (TypePresheaf.representable c₀) F (op c₀)) x).hom (𝟙 c₀)
            inv := FreeCocompletion.endLift (yonedaFamily c₀ F)
            hom_inv_id := ?_
            inv_hom_id := ?_ }⟩
  · refine FreeCocompletion.enrichedEnd_ext fun c => ?_
    rw [Category.assoc, FreeCocompletion.endLift_π, Category.id_comp]
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine ConcreteCategory.hom_ext (C := Type w) _ _ fun p => ?_
    have h : (enrichedEnd.π (TypePresheaf.representable c₀) F c x).hom (p ≫ 𝟙 c₀) =
        (F.map (op c₀) c p).hom ((enrichedEnd.π (TypePresheaf.representable c₀) F (op c₀) x).hom (𝟙 c₀)) :=
      types_congr_hom (types_congr_hom
        ((enrichedNatTransYoneda (TypePresheaf.representable c₀) F).reprx.naturality (op c₀) c) (x, p))
        (𝟙 c₀)
    rw [Category.comp_id] at h
    exact h.symm
  · refine ConcreteCategory.hom_ext _ _ fun y => ?_
    have h : (enrichedEnd.π (TypePresheaf.representable c₀) F (op c₀))
        (FreeCocompletion.endLift (yonedaFamily c₀ F) y) = (yonedaFamily c₀ F).app (op c₀) y :=
      types_congr_hom (FreeCocompletion.endLift_π (yonedaFamily c₀ F) (op c₀)) y
    have h' : ((enrichedEnd.π (TypePresheaf.representable c₀) F (op c₀))
        (FreeCocompletion.endLift (yonedaFamily c₀ F) y)).hom (𝟙 c₀) = y := by
      rw [h]
      exact types_congr_hom (types_congr_hom (F.map_id (op c₀)) PUnit.unit) y
    exact h'

/-- The two parallel arrows of the parallel pair. -/
def parallelArrowsEquivBool : (WalkingParallelPair.zero ⟶ WalkingParallelPair.one) ≃ Bool where
  toFun f := match f with
    | .left => true
    | .right => false
  invFun b := if b then .left else .right
  left_inv f := by cases f <;> rfl
  right_inv b := by cases b <;> rfl

/-- `Free(• ⇉ •)` over sets is the category of directed graphs.  The hom-object from the graph
with one vertex and no edge (the representable presheaf of the source object of the parallel
pair) to the walking edge (the representable presheaf of the target object) has two elements,
the two vertices of the edge. -/
theorem card_hom_representable_zero_one :
    Nat.card ((enrichedPresheafCategory Type WalkingParallelPair).Hom
      (TypePresheaf.representable WalkingParallelPair.zero) (TypePresheaf.representable WalkingParallelPair.one)) =
        2 := by
  obtain ⟨e⟩ := nonempty_hom_representable_iso WalkingParallelPair.zero
    (TypePresheaf.representable WalkingParallelPair.one)
  rw [Nat.card_congr (e.toEquiv.trans parallelArrowsEquivBool), Nat.card_eq_fintype_card,
    Fintype.card_bool]

/-- The hom-objects of `Free(C)` have a direction: from the walking edge to the graph with one
vertex and no edge the hom-object is empty, there being no edge to send the edge to. -/
theorem isEmpty_hom_representable_one_zero :
    IsEmpty ((enrichedPresheafCategory Type WalkingParallelPair).Hom
      (TypePresheaf.representable WalkingParallelPair.one) (TypePresheaf.representable WalkingParallelPair.zero)) := by
  obtain ⟨e⟩ := nonempty_hom_representable_iso WalkingParallelPair.one
    (TypePresheaf.representable WalkingParallelPair.zero)
  exact ⟨fun x => nomatch (e.hom x : WalkingParallelPair.one ⟶ WalkingParallelPair.zero)⟩

end Yoneda

end CategoryTheory
