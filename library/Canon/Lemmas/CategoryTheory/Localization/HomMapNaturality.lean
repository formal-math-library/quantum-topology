import Mathlib.CategoryTheory.Localization.HomEquiv

/-!
# Natural transformations and maps of morphisms between localized categories

A natural transformation that is given on the source of a localization is natural for all the
morphisms of the localized category.

## Main results

* `CategoryTheory.LocalizerMorphism.map_homEquiv_comp_app`.
-/

noncomputable section

namespace CategoryTheory.LocalizerMorphism

variable {C₁ C₂ D₁ D₁' D₂ D₂' E : Type*} [Category* C₁] [Category* C₂] [Category* D₁]
  [Category* D₁'] [Category* D₂] [Category* D₂'] [Category* E]
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂} (Φ : LocalizerMorphism W₁ W₂)
  (L₁ : C₁ ⥤ D₁) [L₁.IsLocalization W₁] (L₁' : C₁ ⥤ D₁') [L₁'.IsLocalization W₁]
  (L₂ : C₂ ⥤ D₂) [L₂.IsLocalization W₂] (L₂' : C₂ ⥤ D₂') [L₂'.IsLocalization W₂]
  {F₁ : D₁' ⥤ E} {F₂ : D₂' ⥤ E}

/-- A natural transformation given on the source of a localization commutes with all morphisms
of the localized category, read in any pair of localized categories. -/
theorem map_homEquiv_comp_app (τ : L₁' ⋙ F₁ ⟶ Φ.functor ⋙ L₂' ⋙ F₂) {X Y : C₁}
    (g : L₁.obj X ⟶ L₁.obj Y) :
    F₁.map (Localization.homEquiv W₁ L₁ L₁' g) ≫ τ.app Y =
      τ.app X ≫ F₂.map (Localization.homEquiv W₂ L₂ L₂' (Φ.homMap L₁ L₂ g)) := by
  have h : Localization.homEquiv W₂ L₂ L₂' (Φ.homMap L₁ L₂ g) =
      Φ.homMap L₁' L₂' (Localization.homEquiv W₁ L₁ L₁' g) :=
    (homMap_homMap Φ (id W₂) L₁ L₂ L₂' g).trans (homMap_homMap (id W₁) Φ L₁ L₁' L₂' g).symm
  rw [h]
  generalize Localization.homEquiv W₁ L₁ L₁' g = f
  let G := Φ.localizedFunctor L₁' L₂'
  let e : Φ.functor ⋙ L₂' ≅ L₁' ⋙ G := CatCommSq.iso _ _ _ _
  let τ' : L₁' ⋙ F₁ ⟶ L₁' ⋙ G ⋙ F₂ := τ ≫ Functor.whiskerRight e.hom F₂
  let : Localization.Lifting L₁' W₁ (L₁' ⋙ F₁) F₁ := ⟨Iso.refl _⟩
  let : Localization.Lifting L₁' W₁ (L₁' ⋙ G ⋙ F₂) (G ⋙ F₂) := ⟨Iso.refl _⟩
  let t := Localization.liftNatTrans L₁' W₁ _ _ F₁ (G ⋙ F₂) τ'
  have ht : ∀ Z, t.app (L₁'.obj Z) = τ.app Z ≫ F₂.map (e.hom.app Z) := fun Z => by
    simp [t, τ']
  have key := t.naturality f
  rw [ht, ht, Functor.comp_map] at key
  rw [Φ.homMap_apply L₁' L₂' G e, Functor.map_comp, Functor.map_comp]
  refine Eq.trans ?_ ((congrArg (· ≫ F₂.map (e.inv.app Y)) key).trans
    ((Category.assoc _ _ _).trans (Category.assoc _ _ _)))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (F₁.map f ≫ ·) (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact ((congrArg (τ.app Y ≫ ·) ((F₂.map_comp _ _).symm.trans
    ((congrArg F₂.map (e.hom_inv_id_app Y)).trans (F₂.map_id _)))).trans (Category.comp_id _)).symm

end CategoryTheory.LocalizerMorphism

end
