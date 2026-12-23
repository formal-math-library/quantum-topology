import Canon.CategoryTheory.Enriched.FunctorTensorProduct
import Canon.CategoryTheory.Enriched.FunctorCategory.Sanity
import Canon.CategoryTheory.Enriched.Tensored.Sanity
import Canon.Lemmas.CategoryTheory.Enriched.TypeConstantPresheaf

/-!
# Tests of the functor tensor product

The functor tensor product carries the cowedge that is universal in the underlying category, so it
is the enriched coend when cotensors exist; over sets co-Yoneda gives it two and three elements
for the representables of the walking arrow and the arrow `Fin 2 → Fin 3`, and the one-element
diagrams on the walking arrow have a product of one element.
-/

section Tests

universe w u u₁ u₂

open CategoryTheory MonoidalCategory Opposite Limits

namespace CategoryTheory.FunctorTensorProductSanity

open scoped MonoidalClosed

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  {M : Type u₁} [EnrichedCategory V M]

/-- The identity of a tensor corresponds to its unit. -/
theorem homEquiv_id {v : V} {m : M} (T : EnrichedTensor V v m) :
    T.homEquiv T.obj (𝟙 _) = T.unit := by
  have e : ForgetEnrichment.homTo V (𝟙 (ForgetEnrichment.of V T.obj)) = eId V T.obj :=
    ForgetEnrichment.homTo_id ..
  refine (congrArg (fun g => T.unit ≫ (ρ_ _).inv ≫ _ ◁ g ≫ eComp V m T.obj T.obj) e).trans ?_
  exact (congrArg (T.unit ≫ ·) (e_comp_id V m T.obj)).trans (Category.comp_id _)

/-- The correspondence is natural in the target. -/
theorem homEquiv_comp {v : V} {m n n' : M} (T : EnrichedTensor V v m)
    (f : ForgetEnrichment.of V T.obj ⟶ ForgetEnrichment.of V n)
    (h : ForgetEnrichment.of V n ⟶ ForgetEnrichment.of V n') :
    T.homEquiv n' (f ≫ h) =
      T.homEquiv n f ≫ (ρ_ _).inv ≫ _ ◁ ForgetEnrichment.homTo V h ≫ eComp V m n n' := by
  have hcomp := eHomWhiskerLeft_comp V (ForgetEnrichment.of V m) f h
  simp only [eHomWhiskerLeft] at hcomp
  exact (congrArg (T.unit ≫ ·) hcomp).trans (Category.assoc _ _ _).symm

theorem exists_isColimit_cofork_of_eq {C : Type u₁} [Category.{w} C] [HasCoequalizers C]
    {X Y : C} {f g f' g' : X ⟶ Y} (hf : f' = f) (hg : g' = g) :
    ∃ (s : Cofork f' g') (_ : IsColimit s), s.pt = coequalizer f g := by
  subst hf hg
  exact ⟨_, colimit.isColimit _, rfl⟩

variable [BraidedCategory V] {D : Type u₂} [EnrichedCategory V D]
  [EnrichedCategory.Tensored V M] (G : EnrichedFunctor V Dᵒᵖ V) (F : EnrichedFunctor V D M)
  [HasCoproduct (G.tensorSummand F)] [HasCoproduct (G.tensorPairSummand F)]
  [HasCoequalizers (ForgetEnrichment V M)]

/-- The functor tensor product is the object of a cowedge with the universal property of the
enriched coend in the underlying category. -/
theorem exists_isUnderlyingUniversal :
    ∃ c : EnrichedCowedge G F,
      c.pt = enrichedFunctorTensorProduct G F ∧ c.IsUnderlyingUniversal := by
  let T : V → M → M := fun A x => (enrichedTensorChoice V A x).obj
  let tens : ∀ (A : V) (x m : M),
      (ForgetEnrichment.of V (T A x) ⟶ ForgetEnrichment.of V m) ≃ (A ⟶ (x ⟶[V] m)) :=
    fun A x m => (enrichedTensorChoice V A x).homEquiv m
  have htens : ∀ (A : V) (x m m' : M) (f : ForgetEnrichment.of V (T A x) ⟶ ForgetEnrichment.of V m)
      (h : ForgetEnrichment.of V m ⟶ ForgetEnrichment.of V m'),
      tens A x m' (f ≫ h) =
        tens A x m f ≫ (ρ_ _).inv ≫ _ ◁ ForgetEnrichment.homTo V h ≫ eComp V x m m' :=
    fun A x m m' f h => homEquiv_comp _ f h
  have : HasCoproduct fun d : D => ForgetEnrichment.of V (T (G.obj (op d)) (F.obj d)) :=
    inferInstanceAs (HasCoproduct (G.tensorSummand F))
  have : HasCoproduct fun p : D × D =>
      ForgetEnrichment.of V (T ((p.1 ⟶[V] p.2) ⊗ G.obj (op p.2)) (F.obj p.1)) :=
    inferInstanceAs (HasCoproduct (G.tensorPairSummand F))
  obtain ⟨s, hs, hpt⟩ := exists_isColimit_cofork_of_eq
    (f := Sigma.desc fun p : D × D => G.tensorContra F p ≫ Sigma.ι (G.tensorSummand F) p.1)
    (g := Sigma.desc fun p : D × D => G.tensorCo F p ≫ Sigma.ι (G.tensorSummand F) p.2)
    (f' := Sigma.desc fun p : D × D =>
      (tens ((p.1 ⟶[V] p.2) ⊗ G.obj (op p.2)) (F.obj p.1) _).symm
          (G.contraAction p.1 p.2 ≫ tens (G.obj (op p.1)) (F.obj p.1) _ (𝟙 _)) ≫
        Sigma.ι (fun d : D => ForgetEnrichment.of V (T (G.obj (op d)) (F.obj d))) p.1)
    (g' := Sigma.desc fun p : D × D =>
      (tens ((p.1 ⟶[V] p.2) ⊗ G.obj (op p.2)) (F.obj p.1) _).symm
          ((F.map p.1 p.2 ⊗ₘ tens (G.obj (op p.2)) (F.obj p.2) _ (𝟙 _)) ≫ eComp V _ _ _) ≫
        Sigma.ι (fun d : D => ForgetEnrichment.of V (T (G.obj (op d)) (F.obj d))) p.2)
    (by simp only [tens, T, homEquiv_id, EnrichedFunctor.tensorContra])
    (by simp only [tens, T, homEquiv_id, EnrichedFunctor.tensorCo])
  obtain ⟨c, hc, hu⟩ := EnrichedCowedge.exists_isUnderlyingUniversal_of_isColimit_cofork T tens
    htens G F s hs
  exact ⟨c, hc.trans (congrArg (ForgetEnrichment.to V) hpt), hu⟩

/-- In a cotensored `M` the functor tensor product is the enriched coend. -/
theorem iso_enrichedCoend (cot : V → M → M) (e : ∀ (A : V) (m : M), A ⟶ (cot A m ⟶[V] m))
    (he : ∀ (A : V) (m : M), Enriched.IsCotensor A m (cot A m) (e A m)) :
    ∃ _ : HasEnrichedCoend G F,
      Nonempty (ForgetEnrichment.of V (enrichedCoend G F) ≅
        ForgetEnrichment.of V (enrichedFunctorTensorProduct G F)) := by
  obtain ⟨c, hc, hu⟩ := exists_isUnderlyingUniversal G F
  have : HasEnrichedCoend G F := ⟨⟨c, hu.isUniversal_of_isCotensor cot e he⟩⟩
  obtain ⟨i, -, -⟩ := EnrichedCowedge.IsUnderlyingUniversal.existsUnique_iso
    (c := enrichedCoendCowedge G F)
    (Classical.choose_spec (HasEnrichedCoend.exists_isUniversal (G := G) (F := F))).underlying hu
  exact ⟨inferInstance, ⟨i ≪≫ eqToIso (congrArg (ForgetEnrichment.of V) hc)⟩⟩

/-- Other choices of tensors and of the coequalizer give an isomorphic object: every cowedge
universal in the underlying category has the functor tensor product as its object. -/
theorem iso_of_isUnderlyingUniversal {c' : EnrichedCowedge G F} (hc' : c'.IsUnderlyingUniversal) :
    Nonempty (ForgetEnrichment.of V c'.pt ≅
      ForgetEnrichment.of V (enrichedFunctorTensorProduct G F)) := by
  obtain ⟨c, hc, hu⟩ := exists_isUnderlyingUniversal G F
  obtain ⟨i, -, -⟩ := EnrichedCowedge.IsUnderlyingUniversal.existsUnique_iso hc' hu
  exact ⟨i ≪≫ eqToIso (congrArg (ForgetEnrichment.of V) hc)⟩

end CategoryTheory.FunctorTensorProductSanity

namespace CategoryTheory.FunctorTensorProductSanity

open EnrichedFunctorCategoryModels CategoryTheory.EnrichedSanity.PrepWitness
open scoped MonoidalClosed

/-- Sets are tensored over themselves. -/
local instance tensored_type : EnrichedCategory.Tensored (Type) (Type) :=
  TensoredSanity.tensored_closed

instance hasColimitsOfShape_type (J : Type) [SmallCategory J] :
    HasColimitsOfShape J (ForgetEnrichment (Type) (Type)) :=
  Adjunction.hasColimitsOfShape_of_equivalence (ForgetEnrichment.equiv (Type) (D := Type)).functor

/-- Co-Yoneda over the walking arrow and sets: `[1](-, 1) ⊗ (Fin 2 → Fin 3)` has three elements,
not the five of `∐_d G d × F d`. -/
theorem card_coYoneda_one :
    Nat.card (show Type from
      enrichedFunctorTensorProduct (representable (1 : Fin 2)) arrowFunctor) = 3 := by
  obtain ⟨c, hc, hu⟩ := exists_isUnderlyingUniversal (representable (1 : Fin 2)) arrowFunctor
  obtain ⟨f, f', hf, hf', -⟩ := isUniversal_pt_iso_legs (EnrichedCowedge.isUniversal_of_type c hu)
    (coYonedaCowedge_isUniversal 1 arrowFunctor)
  let u : c.pt ⟶ arrowFunctor.obj 1 := f
  let u' : arrowFunctor.obj 1 ⟶ c.pt := f'
  have h₁ : u ≫ u' = 𝟙 _ := hf
  have h₂ : u' ≫ u = 𝟙 _ := hf'
  rw [← hc, Nat.card_congr (β := arrowFunctor.obj 1) ⟨u, u', fun x => ConcreteCategory.congr_hom h₁ x,
    fun y => ConcreteCategory.congr_hom h₂ y⟩]
  change Nat.card (Fin 3) = 3
  simp

/-- Co-Yoneda at the other object: `[1](-, 0) ⊗ (Fin 2 → Fin 3)` has two elements. -/
theorem card_coYoneda_zero :
    Nat.card (show Type from
      enrichedFunctorTensorProduct (representable (0 : Fin 2)) arrowFunctor) = 2 := by
  obtain ⟨c, hc, hu⟩ := exists_isUnderlyingUniversal (representable (0 : Fin 2)) arrowFunctor
  rw [← hc]
  exact EnrichedSanity.isUniversal_card_pt c (EnrichedCowedge.isUniversal_of_type c hu)

section Constant

attribute [local instance low] TypePresheaf.enriched

/-- The one-element weight and diagram on the walking arrow have a functor tensor product with one
element: the arrow glues the two summands. -/
theorem card_const_arrow :
    Nat.card (show Type from enrichedFunctorTensorProduct (TypePresheaf.const (Fin 2) PUnit)
      (TypePresheaf.coconst (Fin 2) PUnit)) = 1 := by
  let G := TypePresheaf.const (Fin 2) PUnit
  let F := TypePresheaf.coconst (Fin 2) PUnit
  obtain ⟨c, hc, hu⟩ := exists_isUnderlyingUniversal G F
  let c₀ : EnrichedCowedge G F :=
    { pt := PUnit
      ι := fun _ => ↾fun _ => ↾fun _ => PUnit.unit
      condition := fun _ _ => rfl }
  have key : c₀.IsUniversal := by
    refine EnrichedCowedge.isUniversal_of_type _ fun c' => ?_
    refine ⟨↾fun _ => c'.ι 0 PUnit.unit, fun d => ?_, fun g hg => ?_⟩
    · obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
      · rfl
      · ext x
        have h := ConcreteCategory.congr_hom (c'.condition 0 1)
          ⟨(homOfLE (by decide) : (0 : Fin 2) ⟶ 1), x⟩
        exact h
    · refine ConcreteCategory.hom_ext _ _ fun u => ?_
      exact ConcreteCategory.congr_hom (hg 0) PUnit.unit
  obtain ⟨f, f', hf, hf', -⟩ :=
    isUniversal_pt_iso_legs (EnrichedCowedge.isUniversal_of_type c hu) key
  let u : c.pt ⟶ PUnit := f
  let u' : PUnit ⟶ c.pt := f'
  have h₁ : u ≫ u' = 𝟙 _ := hf
  have h₂ : u' ≫ u = 𝟙 _ := hf'
  rw [← hc, Nat.card_congr (β := PUnit) ⟨u, u', fun x => ConcreteCategory.congr_hom h₁ x,
    fun y => ConcreteCategory.congr_hom h₂ y⟩]
  simp

end Constant

end CategoryTheory.FunctorTensorProductSanity

end Tests
