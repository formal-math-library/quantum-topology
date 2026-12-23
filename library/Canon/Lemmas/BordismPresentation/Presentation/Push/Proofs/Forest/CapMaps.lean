/-
The cap at the head along maps of colours.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HeadMaps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.MapLaws
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.RightUnitNatural

/-!
# The cap at the head along maps of colours

A new colour commutes with every map of colours, which keeps it as the newest.  So the cap at the
head of an open forest, which adds a colour of one letter and drops it, is carried along maps of
colours to the map behind a further slot.

## Main definitions

* `Push.Forest.capCellOf`: the cap in front of an open forest, given the cell of the new colour.

## Main results

* `Push.Forest.mapped_add_behind`, `Push.Forest.isCompatible_mapSquare_cap`.
-/

universe o w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : unit ⟶ a} (e : a ⟶ unit)
  (r : tensorHom (𝟙 a) i ≫ m ≅ (rightUnitor a).inv) {q q' : ℕ} (F : ColourMap m q q')
  (h : addAll i q ≫ F.hom ≅ addAll i q') {L : List PUnit.{o + 1}}

/-- The cap in front of an open forest, given the cell of the new colour. -/
abbrev capCellOf {cs : NestColouring q L} {ds : NestColouring (q + 1) L}
    (X : openForest m i q cs ≫ cupHead i (slots a q) ≅ openForest m i (q + 1) ds) :
    capHead e (nest (letterObj a) L) ≫ openForest m i q cs ≅
      openForest m i (q + 1) (L := PUnit.unit :: L) (0, ds) ≫ capHead e (slots a q) :=
  (capHeadNat e (openForest m i q cs)).symm ≪≫
    whiskerRightIso ((ρ_ _).symm ≪≫ whiskerLeftIso _ (pantsRightUnit r (slots a q)).symm ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (compTensorLeft a _ _ ≪≫
        tensorIso (Iso.refl _) X) _) _

variable (i) in
/-- The cell of a new colour after a map, read through the map behind the new colour. -/
abbrev movedAdd (cs : NestColouring q L) :
    openForest m i q' (cs.map F.toFun) ≫ cupHead i (slots a q') ≅
      openForest m i (q' + 1) ((cs.map Fin.succ).map F.behind.toFun) :=
  whiskerRightIso (mapCell F h cs).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (cupHeadNat i F.hom) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (mapCell (ColourMap.add m i q) (Iso.refl _) cs) _ ≪≫
        mapCell F.behind (addBehind i h) (cs.map Fin.succ)

/-- A new colour commutes with maps of colours. -/
theorem mapped_add_behind (cs : NestColouring q L) :
    mapped (ColourMap.add m i q') (Iso.refl _) (cs.map F.toFun) =
      ⟨(cs.map Fin.succ).map F.behind.toFun, movedAdd i F h cs⟩ := by
  let φ : F.hom ≫ cupHead i (slots a q') ≅ cupHead i (slots a q) ≫ tensorHom (𝟙 a) F.hom :=
    cupHeadNat i F.hom
  let k : addAll i q ≫ cupHead i (slots a q) ≫ tensorHom (𝟙 a) F.hom ≅ addAll i (q' + 1) :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso (Iso.refl (addAll i (q + 1))) _ ≪≫ addBehind i h
  have e₁ := mapped_comp F h (ColourMap.add m i q') (Iso.refl _) cs
  have e₂ := mapped_comp (ColourMap.add m i q) (Iso.refl _) F.behind (addBehind i h) cs
  have hk : ((α_ _ _ _).symm ≪≫ whiskerRightIso h _ ≪≫ Iso.refl _ :
      addAll i q ≫ F.hom ≫ cupHead i (slots a q') ≅ addAll i (q' + 1)) =
        whiskerLeftIso _ φ ≪≫ k := by
    ext
    simp [k, φ, addBehind]
  have hc : mapCell (F.comp (ColourMap.add m i q'))
        ((α_ _ _ _).symm ≪≫ whiskerRightIso h _ ≪≫ Iso.refl _) cs =
      whiskerLeftIso _ φ ≪≫ mapCell ((ColourMap.add m i q).comp F.behind) k cs := by
    rw [show ((α_ _ _ _).symm ≪≫ whiskerRightIso h _ ≪≫ Iso.refl _ :
      addAll i q ≫ (F.comp (ColourMap.add m i q')).hom ≅ addAll i (q' + 1)) =
        whiskerLeftIso _ φ ≪≫ k from hk]
    exact mapCell_congr (f := fun c => (F.toFun c).succ)
      (fun c => (F.carries c).comp (cupCarries i (act m q' (F.toFun c))))
      (fun c => (cupCarries i (act m q c)).comp (F.carries c).shift) φ
      (fun c => respects_cupHeadNat i (F.carries c)) k cs
  let conj : (Σ ds : NestColouring (q' + 1) L,
        openForest m i q cs ≫ cupHead i (slots a q) ≫ tensorHom (𝟙 a) F.hom ≅
          openForest m i (q' + 1) ds) →
      Σ ds : NestColouring (q' + 1) L,
        openForest m i q' (cs.map F.toFun) ≫ cupHead i (slots a q') ≅
          openForest m i (q' + 1) ds :=
    fun z => ⟨z.1, whiskerRightIso (mapCell F h cs).symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ φ ≪≫ z.2⟩
  refine Eq.trans ?_ (congrArg conj e₂)
  let conj' : (Σ ds : NestColouring (q' + 1) L,
        openForest m i q cs ≫ F.hom ≫ cupHead i (slots a q') ≅ openForest m i (q' + 1) ds) →
      Σ ds : NestColouring (q' + 1) L,
        openForest m i q' (cs.map F.toFun) ≫ cupHead i (slots a q') ≅
          openForest m i (q' + 1) ds :=
    fun z => ⟨z.1, whiskerRightIso (mapCell F h cs).symm _ ≪≫ α_ _ _ _ ≪≫ z.2⟩
  refine Eq.trans (Eq.symm ((congrArg conj' e₁).trans (Sigma.ext rfl (heq_of_eq ?_)))) ?_
  · have hcancel : ∀ {W X Y Z : M} {O : W ⟶ X} {O' : W ⟶ Y} {G : X ⟶ Y} {K : Y ⟶ Z}
        {T : W ⟶ Z} (P : O ≫ G ≅ O') (Q : O' ≫ K ≅ T),
        whiskerRightIso P.symm K ≪≫ α_ _ _ _ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso P K ≪≫ Q = Q :=
      fun P Q => by ext; simp
    exact hcancel (mapCell F h cs) _
  · exact Sigma.ext rfl (heq_of_eq
      (congrArg (fun z => whiskerRightIso (mapCell F h cs).symm _ ≪≫ α_ _ _ _ ≪≫ z) hc))

/-- A cell read after a cell of a map commutes with the squares of the maps. -/
theorem isCompatible_moved {B : Type u} [Bicategory.{w, v} B] {W X Y X₁ Y₁ : B} {O : W ⟶ X}
    {O' : W ⟶ Y} {K : X ⟶ X₁} {K' : Y ⟶ Y₁} {H : X ⟶ Y} {H₁ : X₁ ⟶ Y₁} {O₁ : W ⟶ X₁}
    {O₁' : W ⟶ Y₁} (P : O ≫ H ≅ O') (φ : BicatSquare K K' H H₁) (A : O ≫ K ≅ O₁)
    (B' : O₁ ≫ H₁ ≅ O₁') :
    BicatSquare.IsCompatible (BicatSquare.paste (λ_ _ ≪≫ P.symm : BicatSquare O O' (𝟙 W) H) φ)
      (λ_ _ ≪≫ B'.symm : BicatSquare O₁ O₁' (𝟙 W) H₁) A
      (whiskerRightIso P.symm K' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso O φ ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso A H₁ ≪≫ B') := by
  simp only [BicatSquare.IsCompatible]
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ P.inv ▷ K' ⊗≫ O ◁ φ.hom ⊗≫ A.hom ▷ H₁ ⊗≫ (B'.hom ≫ B'.inv) ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- The cell of a new colour commutes with the squares of maps. -/
theorem isCompatible_movedAdd (cs : NestColouring q L) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (mapSquare F h cs) (cupHeadNat i F.hom))
      (mapSquare F.behind (addBehind i h) (cs.map Fin.succ))
      (mapCell (ColourMap.add m i q) (Iso.refl _) cs) (movedAdd i F h cs) :=
  isCompatible_moved (mapCell F h cs) (cupHeadNat i F.hom)
    (mapCell (ColourMap.add m i q) (Iso.refl _) cs)
    (mapCell F.behind (addBehind i h) (cs.map Fin.succ))

/-- The cap at the head commutes with squares. -/
theorem isCompatible_capCellOf {L' : List PUnit.{o + 1}}
    {f : nest (letterObj a) L ⟶ nest (letterObj a) L'} {H : slots a q ⟶ slots a q'}
    {cs : NestColouring q L} {cs' : NestColouring q' L'} {ds : NestColouring (q + 1) L}
    {ds' : NestColouring (q' + 1) L'}
    {s : BicatSquare (openForest m i q cs) (openForest m i q' cs') f H}
    {s₁ : BicatSquare (openForest m i (q + 1) ds) (openForest m i (q' + 1) ds') f
      (tensorHom (𝟙 a) H)}
    {A : openForest m i q cs ≫ cupHead i (slots a q) ≅ openForest m i (q + 1) ds}
    {A' : openForest m i q' cs' ≫ cupHead i (slots a q') ≅ openForest m i (q' + 1) ds'}
    (hA : BicatSquare.IsCompatible (BicatSquare.paste s (cupHeadNat i H)) s₁ A A') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (capHeadNat e f) s)
      (BicatSquare.paste
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) s₁) (pantsHeadNat m H))
        (capHeadNat e H))
      (capCellOf e r A) (capCellOf e r A') := by
  dsimp only [capCellOf]
  refine IsCompatible.trans (isCompatible_capHeadNat_squares e s).symm ?_
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact (isCompatible_capHeadNat_squares e s).symm
      | exact (isCompatible_paste_id _).symm
      | exact (pantsRightUnit_natural r H).symm
      | exact isCompatible_compTensorLeft _ _ _
      | exact (isCompatible_refl _).tensor hA
      | apply IsCompatible.trans
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm

/-- A common change of the first side is undone. -/
theorem of_changeSides {B : Type u} [Bicategory.{w, v} B] {x x' y y' y₁ y₁' z z' : B}
    {f f₁ : x ⟶ x'} {g : y ⟶ y'} {g' : y₁ ⟶ y₁'} {k : z ⟶ z'} {u : x ⟶ y} {v : x' ⟶ y'}
    {u₁ : y ⟶ z} {v₁ : y' ⟶ z'} {p : x ⟶ y₁} {p' : x' ⟶ y₁'} {p₁ : y₁ ⟶ z} {p₁' : y₁' ⟶ z'}
    {j : f ≅ f₁}
    {s : BicatSquare u v f g} {t : BicatSquare u₁ v₁ g k} {s' : BicatSquare p p' f g'}
    {t' : BicatSquare p₁ p₁' g' k} {P : u ≫ u₁ ≅ p ≫ p₁} {Q : v ≫ v₁ ≅ p' ≫ p₁'}
    (hs : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.changeSides j (Iso.refl g) s) t)
      (BicatSquare.paste (BicatSquare.changeSides j (Iso.refl g') s') t') P Q) :
    BicatSquare.IsCompatible (BicatSquare.paste s t) (BicatSquare.paste s' t') P Q := by
  conv at hs => arg 1; arg 2; rw [← BicatSquare.changeSides_refl t]
  conv at hs => arg 2; arg 2; rw [← BicatSquare.changeSides_refl t']
  rw [BicatSquare.paste_changeSides, BicatSquare.paste_changeSides] at hs
  have k' := hs.changeSides j.symm (Iso.refl k)
  simpa only [BicatSquare.changeSides_changeSides, Iso.self_symm_id, Iso.refl_trans,
    BicatSquare.changeSides_refl] using k'

/-- The cap is carried to the map behind a further slot. -/
theorem isCompatible_mapSquare_cap (cs : NestColouring q L) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.idSides (capHead e (nest (letterObj a) L)))
        (mapSquare F h cs))
      (BicatSquare.paste
        (mapSquare F.behind (addBehind i h) (L := PUnit.unit :: L) (0, cs.map Fin.succ))
        (capHeadNat e F.hom))
      (capCell e r cs) (capCellOf e r (movedAdd i F h cs)) := by
  have k := isCompatible_capCellOf e r (isCompatible_movedAdd F h cs)
  have hs : BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a))
        (mapSquare F.behind (addBehind i h) (cs.map Fin.succ))) (pantsHeadNat m F.hom) =
      BicatSquare.changeSides (tensorId a _).symm (Iso.refl _)
        (mapSquare F.behind (addBehind i h) (L := PUnit.unit :: L) (0, cs.map Fin.succ)) :=
    stepSquare_mapSquare F.behind (addBehind i h) 0 (cs.map Fin.succ)
  rw [capHeadNat_id] at k
  exact of_changeSides (hs ▸ k)

end BordismPresentation.Push.Forest
