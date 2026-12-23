/-
Loops at letters of fresh colours.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Planar.Loops
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Products
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Steps

/-!
# Loops at fresh colours

A letter of a fresh colour in front of an open forest is, by the right unit, that letter beside
the forest.  So a loop at the slot of the older of two fresh colours is the loop at their second
letter, and maps of colours carry loops at letters to loops at the same letters.

## Main definitions

* `Push.Forest.freshCell`: a letter of a fresh colour beside an open forest.

## Main results

* `Push.Forest.outLoop_secondSlot`: a loop at the slot of a fresh colour is one at its letter.
-/

universe w v u₁ u

open CategoryTheory Bicategory CategoryTheory.Prod
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (nest tensorHom tensorHom₂ tensorId tensorIso tensorObj
  compTensorLeft)

noncomputable section

namespace BordismPresentation.Push.Forest

section Cells

variable {M : Type u₁} [Bicategory.{w, v} M] [Canon.SymmetricMonoidalBicategory M] {a : M}

/-- Cells of two factors pass the comparison of composites behind the first. -/
theorem compTensorLeft_natural_cells {X Y Z : M} {f f' : X ⟶ Y} (η : 𝟙 a ⟶ 𝟙 a) (y : f ⟶ f')
    (g : Y ⟶ Z) :
    tensorHom₂ η y ▷ tensorHom (𝟙 a) g ≫ (compTensorLeft a f' g).hom =
      (compTensorLeft a f g).hom ≫ tensorHom₂ η (y ▷ g) := by
  have k := Canon.HomFunctor.tensorComp_natural η y (𝟙 (𝟙 a)) (𝟙 g)
  simp only [Canon.HomFunctor.tensorHom₂_id, Bicategory.whiskerLeft_id, Category.comp_id] at k
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [reassoc_of% k, Category.assoc]
  erw [← Canon.HomFunctor.tensorHom₂_comp, ← Canon.HomFunctor.tensorHom₂_comp]
  simp [unitors_equal]

/-- Cells of two factors pass the comparison followed by a cell behind the first. -/
theorem compTensorLeft_trans_natural {X Y Z : M} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Z}
    (K : f ≫ g ≅ f') (η : 𝟙 a ⟶ 𝟙 a) {y : f ⟶ f} {y' : f' ⟶ f'}
    (e : y ▷ g ≫ K.hom = K.hom ≫ y') :
    tensorHom₂ η y ▷ tensorHom (𝟙 a) g ≫
        (compTensorLeft a f g ≪≫ tensorIso (Iso.refl _) K).hom =
      (compTensorLeft a f g ≪≫ tensorIso (Iso.refl _) K).hom ≫ tensorHom₂ η y' := by
  have n := compTensorLeft_natural_cells η y g
  generalize compTensorLeft a f g = C at n ⊢
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [reassoc_of% n, Category.assoc]
  refine congrArg (C.hom ≫ ·) ?_
  erw [← Canon.HomFunctor.tensorHom₂_comp, ← Canon.HomFunctor.tensorHom₂_comp]
  simp [e]

omit [Canon.SymmetricMonoidalBicategory M] in
/-- Cells pass an inserted identity absorbed on one side. -/
theorem absorbed_natural {X Z Y : M} {O : X ⟶ Z} {O' : X ⟶ Y} {U : Z ⟶ Y} {P : Y ⟶ Z}
    (R : 𝟙 Z ≅ U ≫ P) (K : O ≫ U ≅ O') {y : O ⟶ O} {y' : O' ⟶ O'}
    (e : y ▷ U ≫ K.hom = K.hom ≫ y') :
    y ≫ ((ρ_ O).symm ≪≫ whiskerLeftIso O R ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso K P).hom =
      ((ρ_ O).symm ≪≫ whiskerLeftIso O R ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso K P).hom ≫
        y' ▷ P := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight, ← comp_whiskerRight, e]

variable {m : tensorObj a a ⟶ a} {i : Canon.SymmetricMonoidalBicategoryData.unit ⟶ a} {q r : ℕ}
  {F : ColourMap m q r} {h : addAll i q ≫ F.hom ≅ addAll i r}

/-- A map of colours carries cells at a letter to cells at that letter. -/
theorem mapCell_natural {L : List PUnit.{u + 1}} (c : Fin q) (cs : NestColouring q L)
    (η : 𝟙 a ⟶ 𝟙 a) {y : openForest m i q cs ⟶ openForest m i q cs}
    {y' : openForest m i r (cs.map F.toFun) ⟶ openForest m i r (cs.map F.toFun)}
    (e : y ▷ F.hom ≫ (mapCell F h cs).hom = (mapCell F h cs).hom ≫ y') :
    (tensorHom₂ η y ▷ act m q c) ▷ F.hom ≫
        (mapCell F h (L := PUnit.unit :: L) (c, cs)).hom =
      (mapCell F h (L := PUnit.unit :: L) (c, cs)).hom ≫
        tensorHom₂ η y' ▷ act m r (F.toFun c) := by
  have n := compTensorLeft_trans_natural (mapCell F h cs) η e
  simp only [mapCell]
  generalize compTensorLeft a (openForest m i q cs) F.hom ≪≫
    tensorIso (Iso.refl _) (mapCell F h cs) = C at n ⊢
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight, ← comp_whiskerRight, n]

variable (r₀ : tensorHom (𝟙 a) i ≫ m ≅ (Canon.SymmetricMonoidalBicategoryData.rightUnitor a).inv)

/-- A letter beside an open forest is that letter with a fresh colour. -/
def freshCell {L : List PUnit.{u + 1}} (cs : NestColouring q L) :
    tensorHom (𝟙 a) (openForest m i q cs) ≅
      openForest m i (q + 1) (L := PUnit.unit :: L) (0, cs.map Fin.succ) :=
  (ρ_ _).symm ≪≫ whiskerLeftIso _ (pantsRightUnit r₀ (slots a q)).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (compTensorLeft a _ _ ≪≫
      tensorIso (Iso.refl _) (mapCell (ColourMap.add m i q) (Iso.refl _) cs)) _

/-- Cells at the letter and behind it pass the fresh colour. -/
theorem freshCell_natural {L : List PUnit.{u + 1}} (cs : NestColouring q L) (η : 𝟙 a ⟶ 𝟙 a)
    {y : openForest m i q cs ⟶ openForest m i q cs}
    {y' : openForest m i (q + 1) (cs.map Fin.succ) ⟶ openForest m i (q + 1) (cs.map Fin.succ)}
    (e : y ▷ (ColourMap.add m i q).hom ≫ (mapCell (ColourMap.add m i q) (Iso.refl _) cs).hom =
      (mapCell (ColourMap.add m i q) (Iso.refl _) cs).hom ≫ y') :
    tensorHom₂ η y ≫ (freshCell r₀ cs).hom =
      (freshCell r₀ cs).hom ≫ tensorHom₂ η y' ▷ act m (q + 1) 0 := by
  refine absorbed_natural (pantsRightUnit r₀ (slots a q)).symm
    (compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _)
      (mapCell (ColourMap.add m i q) (Iso.refl _) cs)) ?_
  exact compTensorLeft_trans_natural (mapCell (ColourMap.add m i q) (Iso.refl _) cs) η e

end Cells

attribute [local instance] Canon.Bridge.symMon

open Planar

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) {q : ℕ} {L : List PUnit.{u + 1}}

/-- **A loop at the slot of a fresh colour is that loop at its letter.** -/
theorem outLoop_secondSlot (z : 𝟙 D.obj ⟶ 𝟙 D.obj) (cs : NestColouring q L) :
    outLoop
        (openForest D.mul D.unit (q + 2) (L := PUnit.unit :: PUnit.unit :: L)
          (0, NestColouring.map (L := PUnit.unit :: L) Fin.succ
            ((0 : Fin (q + 1)), cs.map Fin.succ)))
        ((joinUnit D q).inv ≫ tensorHom₂ (𝟙 (𝟙 D.obj))
          (tensorHom₂ z (𝟙 (𝟙 (slots D.obj q)))) ≫ (joinUnit D q).hom) =
      tensorHom₂ (𝟙 (𝟙 D.obj))
          (tensorHom₂ z (𝟙 (openForest D.mul D.unit (q + 2) ((cs.map Fin.succ).map Fin.succ))) ▷
            act D.mul (q + 2) (Fin.succ 0)) ▷ act D.mul (q + 2) 0 := by
  let T := N.monoidal.toTensorAssociator
  let c₁ : NestColouring (q + 1) (PUnit.unit :: L) := ((0 : Fin (q + 1)), cs.map Fin.succ)
  let x : 𝟙 (slots D.obj (q + 1)) ⟶ 𝟙 (slots D.obj (q + 1)) :=
    (tensorId D.obj (slots D.obj q)).inv ≫ tensorHom₂ z (𝟙 (𝟙 (slots D.obj q))) ≫
      (tensorId D.obj (slots D.obj q)).hom
  let y : openForest D.mul D.unit (q + 1) c₁ ⟶ openForest D.mul D.unit (q + 1) c₁ :=
    tensorHom₂ z (𝟙 (openForest D.mul D.unit (q + 1) (cs.map Fin.succ))) ▷ act D.mul (q + 1) 0
  have e₁ : outLoop (openForest D.mul D.unit (q + 1) c₁) x = y := by
    have k := freshCell_natural D.rightUnit cs z (y := 𝟙 _) (y' := 𝟙 _)
      ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm))
    have kx : outLoop (tensorHom (𝟙 D.obj) (openForest D.mul D.unit q cs)) x =
        tensorHom₂ z (𝟙 (openForest D.mul D.unit q cs)) := by
      have e := tensorMap₂_outLoop T (𝟙 D.obj) z (openForest D.mul D.unit q cs) (𝟙 (𝟙 _))
      rw [outLoop_id, outLoop_one, show inLoop z (𝟙 D.obj) = z by
        simp [inLoop, unitors_equal]] at e
      exact e.symm
    rw [← cancel_epi (freshCell D.rightUnit cs).hom, ← outLoop_natural, kx]
    exact k
  have e₂ : outLoop (tensorHom (𝟙 D.obj) (openForest D.mul D.unit (q + 1) c₁))
      ((joinUnit D q).inv ≫ tensorHom₂ (𝟙 (𝟙 D.obj))
          (tensorHom₂ z (𝟙 (𝟙 (slots D.obj q)))) ≫ (joinUnit D q).hom) =
      tensorHom₂ (𝟙 (𝟙 D.obj)) y := by
    have hZ : (joinUnit D q).inv ≫ tensorHom₂ (𝟙 (𝟙 D.obj))
        (tensorHom₂ z (𝟙 (𝟙 (slots D.obj q)))) ≫ (joinUnit D q).hom =
        (tensorId D.obj (slots D.obj (q + 1))).inv ≫ tensorHom₂ (𝟙 (𝟙 D.obj)) x ≫
          (tensorId D.obj (slots D.obj (q + 1))).hom := by
      simp only [joinUnit, x, Iso.trans_inv, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom,
        PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
        Category.assoc]
      refine congrArg ((tensorId D.obj (slots D.obj (q + 1))).inv ≫ ·) ?_
      rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ (tensorId D.obj (slots D.obj (q + 1))).hom) ?_
      erw [← Canon.HomFunctor.tensorHom₂_comp, ← Canon.HomFunctor.tensorHom₂_comp]
      simp
    rw [hZ]
    have e := tensorMap₂_outLoop T (𝟙 D.obj) (𝟙 (𝟙 D.obj))
      (openForest D.mul D.unit (q + 1) c₁) x
    rw [outLoop_id, e₁] at e
    exact e.symm
  have k₂ := freshCell_natural D.rightUnit c₁ (𝟙 (𝟙 D.obj)) (y := y)
    (mapCell_natural (0 : Fin (q + 1)) (cs.map Fin.succ) z (y := 𝟙 _) (y' := 𝟙 _)
      ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm)))
  rw [← cancel_epi (freshCell D.rightUnit c₁).hom, ← outLoop_natural, e₂]
  exact k₂

end BordismPresentation.Push.Forest
