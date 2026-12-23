/-
Naturality of the associator for bifunctors on complexes.
-/
import Mathlib.Algebra.Homology.BifunctorAssociator

/-!
# Naturality of the associator for bifunctors on complexes

The associator of total complexes given by an associator of bifunctors is natural in the three
complexes.

## Main results

* `HomologicalComplex.mapBifunctorAssociator_naturality`
-/

open CategoryTheory Limits

noncomputable section

namespace HomologicalComplex

variable {C₁ C₂ C₁₂ C₂₃ C₃ C₄ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
  [Category* C₄] [Category* C₁₂] [Category* C₂₃]
  [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [HasZeroMorphisms C₃]
  [Preadditive C₁₂] [Preadditive C₂₃] [Preadditive C₄]
  {F₁₂ : C₁ ⥤ C₂ ⥤ C₁₂} {G : C₁₂ ⥤ C₃ ⥤ C₄}
  {F : C₁ ⥤ C₂₃ ⥤ C₄} {G₂₃ : C₂ ⥤ C₃ ⥤ C₂₃}
  [F₁₂.PreservesZeroMorphisms] [∀ X₁, (F₁₂.obj X₁).PreservesZeroMorphisms]
  [G.Additive] [∀ X₁₂, (G.obj X₁₂).PreservesZeroMorphisms]
  [G₂₃.PreservesZeroMorphisms] [∀ X₂, (G₂₃.obj X₂).PreservesZeroMorphisms]
  [F.PreservesZeroMorphisms] [∀ X₁, (F.obj X₁).Additive]
  (associator : bifunctorComp₁₂ F₁₂ G ≅ bifunctorComp₂₃ F G₂₃)
  {ι₁ ι₂ ι₃ ι₁₂ ι₂₃ ι₄ : Type*} [DecidableEq ι₁₂] [DecidableEq ι₂₃] [DecidableEq ι₄]
  {c₁ : ComplexShape ι₁} {c₂ : ComplexShape ι₂} {c₃ : ComplexShape ι₃}
  {K₁ L₁ : HomologicalComplex C₁ c₁} {K₂ L₂ : HomologicalComplex C₂ c₂}
  {K₃ L₃ : HomologicalComplex C₃ c₃}
  (f₁ : K₁ ⟶ L₁) (f₂ : K₂ ⟶ L₂) (f₃ : K₃ ⟶ L₃)
  (c₁₂ : ComplexShape ι₁₂) (c₂₃ : ComplexShape ι₂₃) (c₄ : ComplexShape ι₄)
  [TotalComplexShape c₁ c₂ c₁₂] [TotalComplexShape c₁₂ c₃ c₄]
  [TotalComplexShape c₂ c₃ c₂₃] [TotalComplexShape c₁ c₂₃ c₄]
  [HasMapBifunctor K₁ K₂ F₁₂ c₁₂] [HasMapBifunctor K₂ K₃ G₂₃ c₂₃]
  [HasMapBifunctor L₁ L₂ F₁₂ c₁₂] [HasMapBifunctor L₂ L₃ G₂₃ c₂₃]
  [ComplexShape.Associative c₁ c₂ c₃ c₁₂ c₂₃ c₄]
  [HasMapBifunctor (mapBifunctor K₁ K₂ F₁₂ c₁₂) K₃ G c₄]
  [HasMapBifunctor K₁ (mapBifunctor K₂ K₃ G₂₃ c₂₃) F c₄]
  [HasMapBifunctor (mapBifunctor L₁ L₂ F₁₂ c₁₂) L₃ G c₄]
  [HasMapBifunctor L₁ (mapBifunctor L₂ L₃ G₂₃ c₂₃) F c₄]

set_option backward.isDefEq.respectTransparency false in
theorem ι₁₂_mapBifunctorMap (i₁ : ι₁) (i₂ : ι₂) (i₃ : ι₃) (j : ι₄)
    (h : ComplexShape.r c₁ c₂ c₃ c₁₂ c₄ (i₁, i₂, i₃) = j) :
    mapBifunctor₁₂.ι F₁₂ G K₁ K₂ K₃ c₁₂ c₄ i₁ i₂ i₃ j h ≫
        (mapBifunctorMap (mapBifunctorMap f₁ f₂ F₁₂ c₁₂) f₃ G c₄).f j =
      (G.map ((F₁₂.map (f₁.f i₁)).app (K₂.X i₂) ≫ (F₁₂.obj (L₁.X i₁)).map (f₂.f i₂))).app
          (K₃.X i₃) ≫
        (G.obj ((F₁₂.obj (L₁.X i₁)).obj (L₂.X i₂))).map (f₃.f i₃) ≫
          mapBifunctor₁₂.ι F₁₂ G L₁ L₂ L₃ c₁₂ c₄ i₁ i₂ i₃ j h := by
  rw [mapBifunctor₁₂.ι_eq F₁₂ G K₁ K₂ K₃ c₁₂ c₄ i₁ i₂ i₃ _ j rfl h,
    mapBifunctor₁₂.ι_eq F₁₂ G L₁ L₂ L₃ c₁₂ c₄ i₁ i₂ i₃ _ j rfl h,
    Category.assoc, ι_mapBifunctorMap, ← NatTrans.comp_app_assoc, ← G.map_comp,
    ι_mapBifunctorMap, ← Category.assoc ((F₁₂.map (f₁.f i₁)).app (K₂.X i₂)), G.map_comp,
    NatTrans.comp_app, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [← Category.assoc, ← (G.map _).naturality, Category.assoc]

omit [DecidableEq ι₁₂] in
set_option backward.isDefEq.respectTransparency false in
theorem ι₂₃_mapBifunctorMap (i₁ : ι₁) (i₂ : ι₂) (i₃ : ι₃) (j : ι₄)
    (h : ComplexShape.r c₁ c₂ c₃ c₁₂ c₄ (i₁, i₂, i₃) = j) :
    mapBifunctor₂₃.ι F G₂₃ K₁ K₂ K₃ c₁₂ c₂₃ c₄ i₁ i₂ i₃ j h ≫
        (mapBifunctorMap f₁ (mapBifunctorMap f₂ f₃ G₂₃ c₂₃) F c₄).f j =
      (F.map (f₁.f i₁)).app ((G₂₃.obj (K₂.X i₂)).obj (K₃.X i₃)) ≫
        (F.obj (L₁.X i₁)).map ((G₂₃.map (f₂.f i₂)).app (K₃.X i₃) ≫
          (G₂₃.obj (L₂.X i₂)).map (f₃.f i₃)) ≫
          mapBifunctor₂₃.ι F G₂₃ L₁ L₂ L₃ c₁₂ c₂₃ c₄ i₁ i₂ i₃ j h := by
  have h' : ComplexShape.π c₁ c₂₃ c₄ (i₁, ComplexShape.π c₂ c₃ c₂₃ (i₂, i₃)) = j := by
    rw [← h, ← ComplexShape.assoc c₁ c₂ c₃ c₁₂ c₂₃ c₄]
    rfl
  rw [mapBifunctor₂₃.ι_eq F G₂₃ K₁ K₂ K₃ c₁₂ c₂₃ c₄ i₁ i₂ i₃ _ j rfl h',
    mapBifunctor₂₃.ι_eq F G₂₃ L₁ L₂ L₃ c₁₂ c₂₃ c₄ i₁ i₂ i₃ _ j rfl h',
    Category.assoc, ι_mapBifunctorMap]
  rw [← NatTrans.naturality_assoc, ← Functor.map_comp_assoc, ι_mapBifunctorMap]
  simp only [Functor.map_comp, Category.assoc, NatTrans.naturality_assoc]

variable
  [HasGoodTrifunctor₁₂Obj F₁₂ G K₁ K₂ K₃ c₁₂ c₄]
  [HasGoodTrifunctor₂₃Obj F G₂₃ K₁ K₂ K₃ c₁₂ c₂₃ c₄]
  [HasGoodTrifunctor₁₂Obj F₁₂ G L₁ L₂ L₃ c₁₂ c₄]
  [HasGoodTrifunctor₂₃Obj F G₂₃ L₁ L₂ L₃ c₁₂ c₂₃ c₄]

set_option backward.isDefEq.respectTransparency false in
/-- **The associator is natural in the three complexes.** -/
theorem mapBifunctorAssociator_naturality :
    mapBifunctorMap (mapBifunctorMap f₁ f₂ F₁₂ c₁₂) f₃ G c₄ ≫
        (mapBifunctorAssociator associator L₁ L₂ L₃ c₁₂ c₂₃ c₄).hom =
      (mapBifunctorAssociator associator K₁ K₂ K₃ c₁₂ c₂₃ c₄).hom ≫
        mapBifunctorMap f₁ (mapBifunctorMap f₂ f₃ G₂₃ c₂₃) F c₄ := by
  ext j : 1
  refine mapBifunctor₁₂.hom_ext fun i₁ i₂ i₃ h => ?_
  rw [comp_f, comp_f, ← Category.assoc, ι₁₂_mapBifunctorMap, Category.assoc, Category.assoc]
  show _ ≫ _ ≫ _ ≫ (mapBifunctorAssociatorX associator L₁ L₂ L₃ c₁₂ c₂₃ c₄ j).hom =
    _ ≫ (mapBifunctorAssociatorX associator K₁ K₂ K₃ c₁₂ c₂₃ c₄ j).hom ≫ _
  rw [ι_mapBifunctorAssociatorX_hom, ι_mapBifunctorAssociatorX_hom_assoc, ι₂₃_mapBifunctorMap]
  have e₁ := NatTrans.naturality_app_app associator.hom (f₁.f i₁) (K₂.X i₂) (K₃.X i₃)
  have e₂ := NatTrans.naturality_app (associator.hom.app (L₁.X i₁)) (K₃.X i₃) (f₂.f i₂)
  have e₃ := ((associator.hom.app (L₁.X i₁)).app (L₂.X i₂)).naturality (f₃.f i₃)
  dsimp [bifunctorComp₁₂, bifunctorComp₁₂Obj, bifunctorComp₂₃, bifunctorComp₂₃Obj] at e₁ e₂ e₃
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [reassoc_of% e₃, reassoc_of% e₂, reassoc_of% e₁]

end HomologicalComplex

end
