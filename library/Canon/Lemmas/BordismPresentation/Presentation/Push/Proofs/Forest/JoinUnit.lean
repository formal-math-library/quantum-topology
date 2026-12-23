/-
A new colour joined with the newest respects every colour.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HeadsNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.JoinSlide
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.MapLaws
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Natural

/-!
# A new colour joined

A new colour joined with the newest is the identity by the left unit.  This respects an older
colour when transpositions are natural, and the newest when the reversed passage of the join
keeps the absorption of a cup, which is the compatibility of the braiding with the unit.  So the
cells of open forests of the two agree.

## Main definitions

* `Push.Forest.BraidUnit`: the compatibility of the braiding with the unit at the head.

## Main results

* `Push.Forest.respects_unit_of_flip`: the criterion.
* `Push.Forest.mapped_add_join`: the cells of open forests.
-/

universe o w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push.Forest

section Abstract

variable {B : Type u} [Bicategory.{w, v} B] {A T X : B} {p : A ⟶ X} {U : X ⟶ A} {P : A ⟶ X}
  {tU : A ⟶ T} {σ : T ⟶ T} {tp : T ⟶ A} {tP : T ⟶ A} {U' : A ⟶ T} {tUP t₁ : A ⟶ A}

/-- An absorption compatible along a flipped passage is a respected unit. -/
theorem flipUnit_eq (slide : BicatSquare tU U' (𝟙 A) σ) (n : BicatSquare U' U p tp)
    (ι : σ ≫ σ ≅ 𝟙 T)
    (hι : IsZigzag ι ι) (C : BicatSquare (σ ≫ tp) p tP P) (F : BicatSquare (σ ≫ tP) P tp p)
    (hF : F = ((λ_ (tp ≫ P)).symm ≪≫ whiskerRightIso ι.symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ C.symm) ≪≫ (α_ _ _ _).symm))
    (L : U ≫ P ≅ 𝟙 X) (cL : tU ≫ tP ≅ tUP) (tL : tUP ≅ t₁) (tid : t₁ ≅ 𝟙 A)
    (h : BicatSquare.IsCompatible (BicatSquare.paste n F) (BicatSquare.id p)
      ((α_ U' σ tP).symm ≪≫ whiskerRightIso (whiskerRightIso ((λ_ U').symm ≪≫ slide) σ ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso _ ι ≪≫ ρ_ _) tP ≪≫ cL ≪≫ tL ≪≫ tid) L) :
    BicatSquare.IsNatural
      (BicatSquare.changeSides cL (Iso.refl _)
        (BicatSquare.comp
          (BicatSquare.changeEnds (λ_ p) (Iso.refl (σ ≫ tp))
            (BicatSquare.paste (Iso.symm slide : BicatSquare (𝟙 A) σ tU U')
              (Iso.symm n : BicatSquare p tp U' U))) C))
      (BicatSquare.changeSides tid.symm (Iso.refl _) (BicatSquare.idSides p)) tL.hom L.hom := by
  subst hF
  simp only [BicatSquare.IsNatural, BicatSquare.IsCompatible, BicatSquare.paste, BicatSquare.id,
    BicatSquare.changeSides, BicatSquare.changeEnds, BicatSquare.comp, BicatSquare.idSides,
    Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, Bicategory.whiskerLeft_id, Category.id_comp,
    Category.comp_id, Category.assoc] at h ⊢
  simp only [IsZigzag] at hι
  have hι' : σ ◁ ι.hom ≫ (ρ_ σ).hom = (α_ σ σ σ).inv ≫ ι.hom ▷ σ ≫ (λ_ σ).hom := by
    rw [hι, Iso.inv_hom_id_assoc]
  have hn : n.inv ▷ P ≫ (α_ p U P).hom ≫ p ◁ L.hom =
      (α_ U' tp P).hom ≫ U' ◁ ((λ_ _).inv ≫ ι.inv ▷ (tp ≫ P) ≫ (α_ _ _ _).hom ≫
        σ ◁ ((α_ _ _ _).inv ≫ C.inv) ≫ (α_ _ _ _).inv) ≫
      (α_ U' (σ ≫ tP) p).inv ≫
        ((α_ U' σ tP).inv ≫ ((λ_ U').inv ≫ slide.hom) ▷ σ ▷ tP ≫ (α_ tU σ σ).hom ▷ tP ≫
          (tU ◁ ι.hom) ▷ tP ≫ (ρ_ tU).hom ▷ tP ≫ cL.hom ≫ tL.hom ≫ tid.hom) ▷ p ≫
        (λ_ p).hom ≫ (ρ_ p).inv := by
    rw [← cancel_epi (n.hom ▷ P), hom_inv_whiskerRight_assoc, ← cancel_epi (α_ p U P).inv,
      Iso.inv_hom_id_assoc]
    calc _ = (p ◁ L.hom ≫ (ρ_ p).hom ≫ (λ_ p).inv) ≫ (λ_ p).hom ≫ (ρ_ p).inv := by simp
      _ = _ := by rw [h]; bicategory
  calc _ = 𝟙 _ ⊗≫ cL.inv ▷ p ⊗≫ tU ◁ (C.hom ≫ C.inv) ⊗≫ cL.hom ▷ p ⊗≫
        tL.hom ▷ p ⊗≫ tid.hom ▷ p ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]
        calc _ = 𝟙 _ ⊗≫ (cL.inv ≫ cL.hom) ▷ p ⊗≫ tL.hom ▷ p ⊗≫ tid.hom ▷ p ⊗≫ 𝟙 _ := by
              rw [Iso.inv_hom_id]; bicategory
          _ = _ := by bicategory
    _ = 𝟙 _ ⊗≫ cL.inv ▷ p ⊗≫ tU ◁ C.hom ⊗≫ tU ◁ σ ◁ (ι.inv ≫ ι.hom) ▷ (tp ≫ P) ⊗≫
        tU ◁ C.inv ⊗≫ cL.hom ▷ p ⊗≫ tL.hom ▷ p ⊗≫ tid.hom ▷ p ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ cL.inv ▷ p ⊗≫ tU ◁ C.hom ⊗≫ tU ◁ σ ◁ ι.inv ▷ (tp ≫ P) ⊗≫
        tU ◁ (σ ◁ ι.hom ≫ (ρ_ σ).hom) ▷ (tp ≫ P) ⊗≫
        tU ◁ C.inv ⊗≫ cL.hom ▷ p ⊗≫ tL.hom ▷ p ⊗≫ tid.hom ▷ p ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ cL.inv ▷ p ⊗≫ tU ◁ C.hom ⊗≫ (slide.inv ≫ slide.hom) ▷ (tp ≫ P) ⊗≫
        tU ◁ σ ◁ ι.inv ▷ (tp ≫ P) ⊗≫
        tU ◁ (ι.hom ▷ (σ ≫ tp ≫ P) ≫ 𝟙 T ◁ ((α_ _ _ _).inv ≫ C.inv)) ⊗≫
        cL.hom ▷ p ⊗≫ tL.hom ▷ p ⊗≫ tid.hom ▷ p ⊗≫ 𝟙 _ := by
        rw [hι', Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ cL.inv ▷ p ⊗≫ tU ◁ C.hom ⊗≫ slide.inv ▷ (tp ≫ P) ⊗≫
        (slide.hom ▷ (𝟙 T ≫ tp ≫ P) ≫ (tU ≫ σ) ◁ ι.inv ▷ (tp ≫ P)) ⊗≫
        (tU ≫ σ ≫ σ) ◁ ((α_ _ _ _).inv ≫ C.inv) ⊗≫ tU ◁ ι.hom ▷ (tP ≫ p) ⊗≫
        cL.hom ▷ p ⊗≫ tL.hom ▷ p ⊗≫ tid.hom ▷ p ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange ι.hom]; bicategory
    _ = 𝟙 _ ⊗≫ cL.inv ▷ p ⊗≫ tU ◁ C.hom ⊗≫ slide.inv ▷ (tp ≫ P) ⊗≫
        U' ◁ ι.inv ▷ (tp ≫ P) ⊗≫
        (slide.hom ▷ σ ▷ (σ ≫ tp ≫ P) ≫ ((tU ≫ σ) ≫ σ) ◁ ((α_ _ _ _).inv ≫ C.inv)) ⊗≫
        tU ◁ ι.hom ▷ (tP ≫ p) ⊗≫ cL.hom ▷ p ⊗≫ tL.hom ▷ p ⊗≫ tid.hom ▷ p ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ cL.inv ▷ p ⊗≫ tU ◁ C.hom ⊗≫ slide.inv ▷ (tp ≫ P) ⊗≫
        ((α_ U' tp P).hom ≫ U' ◁ ((λ_ _).inv ≫ ι.inv ▷ (tp ≫ P) ≫ (α_ _ _ _).hom ≫
          σ ◁ ((α_ _ _ _).inv ≫ C.inv) ≫ (α_ _ _ _).inv) ≫
        (α_ U' (σ ≫ tP) p).inv ≫
          ((α_ U' σ tP).inv ≫ ((λ_ U').inv ≫ slide.hom) ▷ σ ▷ tP ≫ (α_ tU σ σ).hom ▷ tP ≫
            (tU ◁ ι.hom) ▷ tP ≫ (ρ_ tU).hom ▷ tP ≫ cL.hom ≫ tL.hom ≫ tid.hom) ▷ p ≫
          (λ_ p).hom ≫ (ρ_ p).inv) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (η := slide.hom ▷ σ)]; bicategory
    _ = _ := by rw [← hn]; bicategory

end Abstract

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X : M}
  {m : tensorObj a a ⟶ a} {i : unit ⟶ a}
  (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m)
  (l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom) (β : m ≅ braiding a a ≫ m)

/-- A new cup multiplied into the first factor of a product behind a further one, as the left unit
there. -/
abbrev absorbSecond (c : M) :
    cupHead i (tensorObj a (tensorObj a c)) ≫ shift (pantsHead m c) ≅
      𝟙 (tensorObj a (tensorObj a c)) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (cupSwap i (tensorObj a c)) _ ≪≫ compTensorLeft a _ _ ≪≫
    tensorIso (Iso.refl _) (pantsLeftUnit l c) ≪≫ tensorId a _

variable {α l} in
/-- The unit respects an action when the flip of its passage keeps the absorption. -/
theorem respects_unit_of_flip {c : M} {p : tensorObj a (tensorObj a c) ⟶ tensorObj a c}
    (C : Carries (shift p) p (pantsHead m c))
    (h : BicatSquare.IsCompatible (BicatSquare.paste (cupHeadNat i p) C.flip) (BicatSquare.id p)
      (absorbSecond l c) (pantsLeftUnit l c)) :
    Respects (pantsLeftUnit l c) ((cupCarries i p).comp C) (Carries.id p) :=
  flipUnit_eq (cupSlide i (tensorObj a c)) (cupHeadNat i p) (swapHeadInvolution a a _)
    (isZigzag_swapHeadInvolution a a _) C C.flip rfl (pantsLeftUnit l c)
    (compTensorLeft a _ _) (tensorIso (Iso.refl _) (pantsLeftUnit l c)) (tensorId a _) h

/-- The braiding is compatible with the unit at the head: the reversed passage of a join keeps
the absorption of a cup. -/
def BraidUnit : Prop :=
  ∀ q : ℕ, BicatSquare.IsCompatible
    (BicatSquare.paste (cupHeadNat i (pantsHead m (slots a q)))
      (passSelf m α β (q + 1) 0).flip)
    (BicatSquare.id (pantsHead m (slots a q))) (absorbSecond l (slots a q))
    (pantsLeftUnit l (slots a q))

variable {α l β}

/-- A new colour joined with the newest respects every colour. -/
theorem respects_add_join (hb : BraidUnit α l β) {q : ℕ}
    (ht : (ColourMap.transpose (m := m) q).IsNatural α l) (c : Fin (q + 1)) :
    Respects (pantsLeftUnit l (slots a q))
      (((ColourMap.add (i := i) m (q + 1)).comp (ColourMap.join α β q)).carries c)
      (Carries.id (act m (q + 1) c)) := by
  induction c using Fin.cases with
  | zero => exact respects_unit_of_flip (passSelf m α β (q + 1) 0) (hb q)
  | succ c =>
    refine respects_unit_of_flip (pantsCarries m (act m q c)) ?_
    have h₀ : BicatSquare.IsCompatible
        (BicatSquare.paste (cupHeadNat i (swapHead a a (slots a q)))
          (pantsSwapBack m (slots a q)))
        (BicatSquare.id (swapHead a a (slots a q))) (absorbSecond l (slots a q))
        (pantsLeftUnit l (slots a (q + 1))) := ht.absorb (Fin.succ 0)
    have h := h₀.comp (pantsLeftUnit_natural (act m q c) l)
    rw [← BicatSquare.comp_paste, BicatSquare.id_comp] at h
    rw [pantsCarries_flip]
    change BicatSquare.IsCompatible
      (BicatSquare.paste (cupHeadNat i (swapHead a a (slots a q) ≫ tensorHom (𝟙 a) _))
        ((pantsSwapBack m (slots a q)).comp (pantsHeadNat m (act m q c))))
      (BicatSquare.id (swapHead a a (slots a q) ≫ tensorHom (𝟙 a) _))
      (absorbSecond l (slots a q)) (pantsLeftUnit l (slots a q))
    rw [cupHeadNat_comp, Carries.comp, BicatSquare.paste_changeSides,
      BicatSquare.changeSides_refl]
    exact h

/-- Past a further letter the unitor gives the unitor. -/
theorem mapStep_id {W Y : M} (O : W ⟶ Y) (p : tensorObj a Y ⟶ Y) :
    mapStep (Carries.id p) (ρ_ O) = ρ_ (tensorHom (𝟙 a) O ≫ p) := by
  have h : (compTensorLeft a O (𝟙 Y)).hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (ρ_ O).hom =
      tensorHom (𝟙 a) O ◁ (tensorId a Y).hom ≫ (ρ_ (tensorHom (𝟙 a) O)).hom := by
    have h' := compTensorLeft_comp_id a O
    rw [← h', whiskerLeft_hom_inv_assoc]
  have hp : (Carries.id p).inv =
      p ◁ (𝟙 (𝟙 Y)) ≫ (ρ_ p).hom ≫ (λ_ p).inv ≫ (tensorId a Y).inv ▷ p := by
    simp [BicatSquare.idSides]
  ext
  simp only [mapStep, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  change _ ≫ _ ≫ _ ≫ ((compTensorLeft a O (𝟙 Y)).hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (ρ_ O).hom) ▷ p = _
  rw [h, hp]
  calc _ = 𝟙 _ ⊗≫ tensorHom (𝟙 a) O ◁ ((tensorId a Y).inv ≫ (tensorId a Y).hom) ▷ p ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The cells of open forests of the identity map. -/
theorem mapped_id {q : ℕ} : ∀ {L : List PUnit.{o + 1}} (cs : NestColouring q L),
    mapped (ColourMap.id (m := m) q) (ρ_ (addAll i q)) cs = ⟨cs, ρ_ (openForest m i q cs)⟩
  | [], _ => rfl
  | x :: L, (c, cs) => by
    let step : (Σ ds : NestColouring q L, openForest m i q cs ≫ (ColourMap.id (m := m) q).hom ≅
          openForest m i q ds) →
        Σ ds : NestColouring q (x :: L),
          openForest m i q (L := x :: L) (c, cs) ≫ (ColourMap.id (m := m) q).hom ≅
            openForest m i q ds :=
      fun z => ⟨(c, z.1), mapStep (Carries.id (act m q c)) z.2⟩
    refine (congrArg step (mapped_id cs)).trans (Sigma.ext rfl (heq_of_eq ?_))
    refine mapStep_id (openForest m i q cs) (act m q c)

/-- A new colour joined with the newest gives the cell of the left unit. -/
theorem mapped_add_join (hb : BraidUnit α l β) {q : ℕ}
    (ht : (ColourMap.transpose (m := m) q).IsNatural α l) {L : List PUnit.{o + 1}}
    (cs : NestColouring (q + 1) L) :
    (⟨(cs.map Fin.succ).map (joinFun q), (α_ _ _ _).symm ≪≫
        whiskerRightIso (mapCell (ColourMap.add m i (q + 1)) (Iso.refl _) cs) _ ≪≫
        mapCell (ColourMap.join α β q) (addJoin l q) (cs.map Fin.succ)⟩ :
      Σ ds : NestColouring (q + 1) L,
        openForest m i (q + 1) cs ≫ cupHead i (slots a (q + 1)) ≫ pantsHead m (slots a q) ≅
          openForest m i (q + 1) ds) =
      ⟨cs, whiskerLeftIso _ (pantsLeftUnit l (slots a q)) ≪≫ ρ_ _⟩ := by
  have h := mapped_comp (ColourMap.add m i (q + 1)) (Iso.refl _) (ColourMap.join α β q)
    (addJoin l q) cs
  refine h.symm.trans ?_
  have e : (α_ (addAll i (q + 1)) (cupHead i (slots a (q + 1))) (pantsHead m (slots a q))).symm ≪≫
      whiskerRightIso (Iso.refl _) _ ≪≫ addJoin l q =
      whiskerLeftIso _ (pantsLeftUnit l (slots a q)) ≪≫ ρ_ _ := by
    ext
    simp [addJoin]
  have key := mapCell_congr
    (fun c => ((ColourMap.add (i := i) m (q + 1)).comp (ColourMap.join α β q)).carries c)
    (fun c => Carries.id (act m (q + 1) c)) (pantsLeftUnit l (slots a q))
    (respects_add_join hb ht) (ρ_ (addAll i (q + 1))) cs
  have h' := congrArg (fun z : Σ ds : NestColouring (q + 1) L,
      openForest m i (q + 1) cs ≫ 𝟙 _ ≅ openForest m i (q + 1) ds =>
    (⟨z.1, whiskerLeftIso _ (pantsLeftUnit l (slots a q)) ≪≫ z.2⟩ :
      Σ ds : NestColouring (q + 1) L,
        openForest m i (q + 1) cs ≫ cupHead i (slots a (q + 1)) ≫ pantsHead m (slots a q) ≅
          openForest m i (q + 1) ds)) (mapped_id cs)
  refine Eq.trans ?_ h'
  have hf : ((ColourMap.add (i := i) m (q + 1)).comp (ColourMap.join α β q)).toFun = id :=
    funext fun c => rfl
  refine Sigma.ext (congrArg (fun f => cs.map f) hf) ?_
  refine (heq_of_eq ?_).trans (heq_of_eq key)
  exact congrArg (fun z => mapCell _ z cs) e

end BordismPresentation.Push.Forest
