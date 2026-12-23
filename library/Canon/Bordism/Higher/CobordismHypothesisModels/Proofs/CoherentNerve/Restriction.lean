import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.CoherentNerve.FibrantObjects

/-!
# Restriction of injectively fibrant values as a simplicial functor

A functor between categories of diagrams that is, up to a natural isomorphism, restriction along a
functor of indices gives a simplicial functor of the objects with injectively fibrant values, as
soon as the restriction keeps injective fibrancy.

## Main definitions and results

* `CobordismGeneral.Models.FibrantObj.restrict`: the simplicial functor.
* `CobordismGeneral.Models.FibrantObj.underlying_restrict_comp_ι`: the functor underlying it.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismGeneral.Models

variable {A : Type (u + 1)} [Category.{u} A] {E : Type} [SmallCategory E]
  {U : A ⥤ E ⥤ SSet.{u}} [U.Full] [U.Faithful]
  {A' : Type (u + 1)} [Category.{u} A'] {E' : Type} [SmallCategory E']
  {U' : A' ⥤ E' ⥤ SSet.{u}} [U'.Full] [U'.Faithful] {R : A ⥤ A'} {r : E' ⥤ E}

/-- Restriction of mapping spaces along a functor of indices. -/
def restrictMapSpace (r : E' ⥤ E) (X Y : E ⥤ SSet.{u}) :
    Canon.mapSpace X Y ⟶ Canon.mapSpace (r ⋙ X) (r ⋙ Y) where
  app _ := ↾fun φ ↦ Functor.whiskerLeft r φ
  naturality _ _ _ := rfl

/-- A composite of parametrised maps is conjugated factor by factor. -/
theorem comp_lift_comp_eq {X X' Y Y' Z Z' K : SSet.{u}} (a : X' ⟶ X) (φ : X ⊗ K ⟶ Y)
    (ψ : Y ⊗ K ⟶ Z) {i : Y ⟶ Y'} {i' : Y' ⟶ Y} (h : i ≫ i' = 𝟙 Y) (c : Z ⟶ Z') :
    a ▷ K ≫ (lift φ (snd _ _) ≫ ψ) ≫ c =
      lift (a ▷ K ≫ φ ≫ i) (snd _ _) ≫ i' ▷ K ≫ ψ ≫ c := by
  rw [lift_whiskerRight_assoc, Category.assoc, Category.assoc, Category.assoc, h, comp_lift_assoc,
    whiskerRight_snd, Category.comp_id]

namespace FibrantObj

variable (β : R ⋙ U' ≅ U ⋙ (Functor.whiskeringLeft E' E SSet.{u}).obj r)
  (hr : ∀ Z : E ⥤ SSet.{u}, Canon.IsInjectivelyFibrant Z → Canon.IsInjectivelyFibrant (r ⋙ Z))

/-- Restriction of diagrams, as a simplicial functor. -/
def restrict : EnrichedFunctor SSet.{u} (FibrantObj U) (FibrantObj U') where
  obj X := ⟨R.obj X.obj, isInjectivelyFibrant_of_iso (β.app X.obj).symm (hr _ X.fibrant)⟩
  map X Y := restrictMapSpace r (U.obj X.obj) (U.obj Y.obj) ≫
    Canon.mapSpace.precomp (β.hom.app X.obj) _ ≫
      Canon.mapSpace.postcomp (U'.obj (R.obj X.obj)) (β.inv.app Y.obj)
  map_id X := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
      NatTrans.ext (funext fun j ↦ ?_)
    change (β.hom.app X.obj).app j ▷ _ ≫ fst _ _ ≫ (β.inv.app X.obj).app j = fst _ _
    rw [whiskerRight_fst_assoc, ← NatTrans.comp_app, Iso.hom_inv_id_app]
    exact Category.comp_id _
  map_comp X Y Z := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun p ↦
      NatTrans.ext (funext fun j ↦ ?_)
    exact comp_lift_comp_eq (K := SSet.stdSimplex.obj l.unop) _ (p.1.app (r.obj j))
      (p.2.app (r.obj j)) (NatTrans.congr_app (β.inv_hom_id_app Y.obj) j) _

/-- On maps of `A` restriction is the given functor. -/
theorem underlying_restrict_map {X Y : FibrantObj U} (f : X ⟶ Y) :
    (CoherentNerve.underlying (restrict β hr)).map f = R.map f := by
  rw [CoherentNerve.underlying_map]
  refine (SimplicialCategory.homEquiv' _ _).symm_apply_eq.2 (NatTrans.ext (funext fun j ↦ ?_))
  change (β.hom.app X.obj).app j ▷ _ ≫ (fst _ _ ≫ (U.map f).app (r.obj j)) ≫
    (β.inv.app Y.obj).app j = fst _ _ ≫ (U'.map (R.map f)).app j
  rw [Category.assoc, whiskerRight_fst_assoc]
  exact congrArg (fst _ _ ≫ ·)
    (NatTrans.congr_app (NatIso.naturality_2 β (show X.obj ⟶ Y.obj from f)) j)

/-- The functor underlying a restriction. -/
theorem underlying_restrict_comp_ι :
    CoherentNerve.underlying (restrict β hr) ⋙ ι U' = ι U ⋙ R :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦
    (underlying_restrict_map β hr f).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

end FibrantObj

end CobordismGeneral.Models
