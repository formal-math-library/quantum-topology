/-
The cells of maps of colours: composites and comparisons of maps.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Basic
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Respects

/-!
# Cells of maps of colours

The cell by which a map of colours carries open forests is functorial: that of a composite is
composed of the two cells, and a cell between two maps which respects every colour and the cups
carries one to the other.

## Main definitions

* `Push.Forest.mapped`: a colouring carried by a map, with its cell.

## Main results

* `Push.Forest.mapped_comp`, `Push.Forest.mapCell_congr`.
-/

universe o w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : unit ⟶ a} {q q' q'' : ℕ}

/-- A colouring carried by a map of colours, with the cell of the open forests. -/
abbrev mapped (F : ColourMap m q q') (h : addAll i q ≫ F.hom ≅ addAll i q')
    {L : List PUnit.{o + 1}} (cs : NestColouring q L) :
    Σ ds : NestColouring q' L, openForest m i q cs ≫ F.hom ≅ openForest m i q' ds :=
  ⟨cs.map F.toFun, mapCell F h cs⟩

section Cells

variable {X Y Z W : M} {p : tensorObj a X ⟶ X} {p' : tensorObj a Y ⟶ Y}
  {p'' : tensorObj a Z ⟶ Z} {O : W ⟶ X} {O' : W ⟶ Y} {O'' : W ⟶ Z} {F : X ⟶ Y} {G : Y ⟶ Z}

/-- A cell of open 1-morphisms past a further letter. -/
abbrev mapStep (e : Carries p p' F) (z : O ≫ F ≅ O') :
    (tensorHom (𝟙 a) O ≫ p) ≫ F ≅ tensorHom (𝟙 a) O' ≫ p' :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ e.symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) z) _

/-- Past a further letter composites give composites. -/
theorem mapStep_comp (e : Carries p p' F) (e' : Carries p' p'' G) (z : O ≫ F ≅ O')
    (z' : O' ≫ G ≅ O'') :
    mapStep (e.comp e') ((α_ _ _ _).symm ≪≫ whiskerRightIso z G ≪≫ z') =
      (α_ _ _ _).symm ≪≫ whiskerRightIso (mapStep e z) G ≪≫ mapStep e' z' := by
  have hT : ∀ {x y : M} {k k₁ k₂ : x ⟶ y} (η : k ⟶ k₁) (θ : k₁ ⟶ k₂),
      tensorHom₂ (𝟙 (𝟙 a)) (η ≫ θ) = tensorHom₂ (𝟙 (𝟙 a)) η ≫ tensorHom₂ (𝟙 (𝟙 a)) θ := by
    intro x y k k₁ k₂ η θ
    rw [← HomFunctor.tensorHom₂_comp, Category.id_comp]
  have hn := HomFunctor.compTensorLeft_natural_left a z.hom G
  have hA : (compTensorLeft a O (F ≫ G)).hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (α_ O F G).inv =
      tensorHom (𝟙 a) O ◁ (compTensorLeft a F G).inv ≫ (α_ _ _ _).inv ≫
        (compTensorLeft a O F).hom ▷ tensorHom (𝟙 a) G ≫ (compTensorLeft a (O ≫ F) G).hom := by
    refine (Iso.cancel_iso_hom_right _ _ (tensorIso (Iso.refl (𝟙 a)) (α_ O F G))).1 ?_
    change ((compTensorLeft a O (F ≫ G)).hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (α_ O F G).inv) ≫
        tensorHom₂ (𝟙 (𝟙 a)) (α_ O F G).hom = (_ ◁ (compTensorLeft a F G).inv ≫
      (α_ _ _ _).inv ≫ (compTensorLeft a O F).hom ▷ _ ≫ (compTensorLeft a (O ≫ F) G).hom) ≫
        tensorHom₂ (𝟙 (𝟙 a)) (α_ O F G).hom
    simp only [Category.assoc]
    rw [compTensorLeft_assoc a O F G, ← hT, Iso.inv_hom_id, HomFunctor.tensorHom₂_id,
      Category.comp_id, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
  ext
  simp only [mapStep, Carries.comp, BicatSquare.changeSides, BicatSquare.comp]
  generalize compTensorLeft a O (F ≫ G) = C₀, compTensorLeft a F G = C₁,
    compTensorLeft a O F = C₂, compTensorLeft a (O ≫ F) G = C₃,
    compTensorLeft a O' G = C₄ at hA hn ⊢
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, hT, comp_whiskerRight, Category.assoc,
    Bicategory.whiskerLeft_id, Category.id_comp,
    Bicategory.whiskerLeft_comp]
  have hA' := congrArg (fun η => η ▷ p'') hA
  have hn' := congrArg (fun η => η ▷ p'') hn
  simp only [comp_whiskerRight] at hA' hn'
  rw [reassoc_of% hA', ← reassoc_of% hn']
  generalize hζ : tensorHom₂ (𝟙 (𝟙 a)) z.hom = ζ
  change _ = _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ tensorHom₂ (𝟙 (𝟙 a)) z.hom ▷ p' ▷ G ≫ _ ≫ _ ≫ _ ≫ _ ≫
    tensorHom₂ (𝟙 (𝟙 a)) z'.hom ▷ p''
  rw [hζ]
  calc
    _ = 𝟙 _ ⊗≫ tensorHom (𝟙 a) O ◁ e.inv ▷ G ⊗≫
          tensorHom (𝟙 a) O ◁ tensorHom (𝟙 a) F ◁ e'.inv ⊗≫
            (tensorHom (𝟙 a) O ◁ (C₁.hom ≫ C₁.inv)) ▷ p'' ⊗≫
              (C₂.hom ≫ ζ) ▷ tensorHom (𝟙 a) G ▷ p'' ⊗≫
                (C₄.hom ▷ p'' ≫ tensorHom₂ (𝟙 (𝟙 a)) z'.hom ▷ p'') := by bicategory
    _ = 𝟙 _ ⊗≫ tensorHom (𝟙 a) O ◁ e.inv ▷ G ⊗≫
          ((tensorHom (𝟙 a) O ≫ tensorHom (𝟙 a) F) ◁ e'.inv ≫
            (C₂.hom ≫ ζ) ▷ (tensorHom (𝟙 a) G ≫ p'')) ⊗≫
              (C₄.hom ▷ p'' ≫ tensorHom₂ (𝟙 (𝟙 a)) z'.hom ▷ p'') := by
      rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- A cell respecting a colour is carried past a further letter. -/
theorem mapStep_congr {F' : X ⟶ Y} {φ : F ≅ F'} {e : Carries p p' F} {e' : Carries p p' F'}
    (hφ : Respects φ e e') (z : O ≫ F' ≅ O') :
    mapStep e (whiskerLeftIso O φ ≪≫ z) = whiskerLeftIso _ φ ≪≫ mapStep e' z := by
  have hT : tensorHom₂ (𝟙 (𝟙 a)) (O ◁ φ.hom ≫ z.hom) =
      tensorHom₂ (𝟙 (𝟙 a)) (O ◁ φ.hom) ≫ tensorHom₂ (𝟙 (𝟙 a)) z.hom := by
    rw [← HomFunctor.tensorHom₂_comp, Category.id_comp]
  have hn : tensorHom (𝟙 a) O ◁ tensorHom₂ (𝟙 (𝟙 a)) φ.hom ≫ (compTensorLeft a O F').hom =
      (compTensorLeft a O F).hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (O ◁ φ.hom) :=
    HomFunctor.compTensorLeft_natural_right a O φ.hom
  have hn' := congrArg (fun η => η ▷ p') hn
  have he : tensorHom₂ (𝟙 (𝟙 a)) φ.hom ▷ p' ≫ e'.hom = e.hom ≫ p ◁ φ.hom := by
    simp only [Respects, BicatSquare.IsNatural] at hφ
    exact hφ
  have he' : e.inv ≫ tensorHom₂ (𝟙 (𝟙 a)) φ.hom ▷ p' = p ◁ φ.hom ≫ e'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, he]
  ext
  simp only [mapStep]
  generalize compTensorLeft a O F = C, compTensorLeft a O F' = C' at hn hn' ⊢
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.refl_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, comp_whiskerRight] at hn' ⊢
  change _ ≫ _ ≫ _ ≫ _ ≫ tensorHom₂ (𝟙 (𝟙 a)) (O ◁ φ.hom ≫ z.hom) ▷ p' =
    _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ tensorHom₂ (𝟙 (𝟙 a)) z.hom ▷ p'
  rw [hT, comp_whiskerRight, ← reassoc_of% hn']
  generalize tensorHom₂ (𝟙 (𝟙 a)) φ.hom = ψ at he' hn' ⊢
  generalize tensorHom₂ (𝟙 (𝟙 a)) z.hom = ζ
  calc
    _ = 𝟙 _ ⊗≫ tensorHom (𝟙 a) O ◁ (e.inv ≫ ψ ▷ p') ⊗≫ (C'.hom ▷ p' ≫ ζ ▷ p') := by
      bicategory
    _ = _ := by rw [he']; bicategory

end Cells

/-- A composite of maps carries by the two cells. -/
theorem mapped_comp (F : ColourMap m q q') (h : addAll i q ≫ F.hom ≅ addAll i q')
    (G : ColourMap m q' q'') (h' : addAll i q' ≫ G.hom ≅ addAll i q'') :
    ∀ {L : List PUnit.{o + 1}} (cs : NestColouring q L),
      mapped (F.comp G) ((α_ _ _ _).symm ≪≫ whiskerRightIso h _ ≪≫ h') cs =
        ⟨(mapped G h' (cs.map F.toFun)).1,
          (α_ _ _ _).symm ≪≫ whiskerRightIso (mapCell F h cs) _ ≪≫
            (mapped G h' (cs.map F.toFun)).2⟩
  | [], _ => rfl
  | x :: L, (c, cs) => by
    let step : (Σ ds : NestColouring q'' L,
          openForest m i q cs ≫ (F.comp G).hom ≅ openForest m i q'' ds) →
        Σ ds : NestColouring q'' (x :: L),
          openForest m i q (L := x :: L) (c, cs) ≫ (F.comp G).hom ≅ openForest m i q'' ds :=
      fun z => ⟨((F.comp G).toFun c, z.1), mapStep ((F.comp G).carries c) z.2⟩
    refine (congrArg step (mapped_comp F h G h' cs)).trans ?_
    exact Sigma.ext rfl (heq_of_eq (mapStep_comp (F.carries c) (G.carries (F.toFun c)) _ _))

/-- Maps related by a cell which respects each colour and the cups carry by the same cells. -/
theorem mapCell_congr {f : Fin q → Fin q'} {F G : slots a q ⟶ slots a q'}
    (eF : ∀ c, Carries (act m q c) (act m q' (f c)) F)
    (eG : ∀ c, Carries (act m q c) (act m q' (f c)) G) (φ : F ≅ G)
    (hφ : ∀ c, Respects φ (eF c) (eG c)) (h : addAll i q ≫ G ≅ addAll i q') :
    ∀ {L : List PUnit.{o + 1}} (cs : NestColouring q L),
      mapCell ⟨f, F, eF⟩ (whiskerLeftIso _ φ ≪≫ h) cs =
        whiskerLeftIso _ φ ≪≫ mapCell ⟨f, G, eG⟩ h cs
  | [], _ => rfl
  | _ :: _, (c, cs) => by
    change mapStep (eF c) (mapCell ⟨f, F, eF⟩ (whiskerLeftIso _ φ ≪≫ h) cs) = _
    rw [mapCell_congr eF eG φ hφ h cs]
    exact mapStep_congr (hφ c) _

end BordismPresentation.Push.Forest
