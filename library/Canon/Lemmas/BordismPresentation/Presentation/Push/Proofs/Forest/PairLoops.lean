/-
Loops of exchanges past a pair.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Composites
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.MapLaws
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.LiftSquares
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PairCarries

/-!
# Loops of exchanges past a pair

A pair at the head past a further letter is read with the exchanges of that letter with the two
colours of the pair.  Changing either exchange changes this reading by a loop of the open forest in
front: the loop of the two exchanges, for the second colour behind a further exchange.

## Main definitions

* `Push.Forest.stepLoop`, `Push.Forest.pairLoop`: the loops.

## Main results

* `Push.Forest.pairCell_eq_comp`, `Push.Forest.liftPair_eq`.
-/

universe o w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a W W' X Y : M}

section Steps

variable {p : tensorObj a X ⟶ X} {p' : tensorObj a Y ⟶ Y} {F : X ⟶ Y} (O : W ⟶ X)

/-- The loop by which two carrying cells differ past a further letter. -/
abbrev stepLoop (e e' : Carries p p' F) :
    tensorHom (𝟙 a) (O ≫ F) ≫ p' ≅ tensorHom (𝟙 a) (O ≫ F) ≫ p' :=
  (mapStep e (Iso.refl (O ≫ F))).symm ≪≫ mapStep e' (Iso.refl (O ≫ F))

/-- The loop of two carrying cells is whiskered by the forest. -/
theorem stepLoop_hom (e e' : Carries p p' F) :
    (stepLoop O e e').hom = (compTensorLeft a O F).inv ▷ p' ≫ (α_ _ _ _).hom ≫
      tensorHom (𝟙 a) O ◁ (e.hom ≫ e'.inv) ≫ (α_ _ _ _).inv ≫
        (compTensorLeft a O F).hom ▷ p' := by
  simp only [stepLoop, mapStep]
  generalize compTensorLeft a O F = C
  simp [tensorIso_refl]

/-- A composite as a square with an identity side. -/
abbrev compSquare : BicatSquare O (O ≫ F) (𝟙 W) F :=
  λ_ _

/-- A composite past a letter is the inverse step. -/
theorem stepSquare_compSquare (e : Carries p p' F) :
    (stepSquare (compSquare O) e).hom =
      (tensorId a W).hom ▷ (tensorHom (𝟙 a) (O ≫ F) ≫ p') ≫ (λ_ _).hom ≫
        (mapStep e (Iso.refl (O ≫ F))).inv := by
  have hC := compTensorLeft_id_comp a (O ≫ F)
  have h := tensor_id_hom (a := a) (compSquare (F := F) O)
  simp only [stepSquare, mapStep]
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 a)) (compSquare (F := F) O) = T at h ⊢
  change _ = _ ≫ tensorHom₂ (𝟙 (𝟙 a)) (λ_ (O ≫ F)).hom ≫ _ at h
  generalize tensorHom₂ (𝟙 (𝟙 a)) (λ_ (O ≫ F)).hom = l at hC h ⊢
  generalize compTensorLeft a (𝟙 W) (O ≫ F) = A at hC h ⊢
  generalize compTensorLeft a O F = C at h ⊢
  generalize tensorId a W = J at hC ⊢
  simp only [BicatSquare.paste, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, h]
  have hA : A.hom ≫ l = J.hom ▷ tensorHom (𝟙 a) (O ≫ F) ≫ (λ_ _).hom := by
    rw [← hC, hom_inv_whiskerRight_assoc]
  rw [reassoc_of% hA]
  simp [tensorIso_refl]

/-- Two carrying cells past a letter are carried to each other by a loop. -/
theorem isCompatible_stepSquare_mapStep (e e' : Carries p p' F)
    (x : tensorHom (𝟙 a) O ≫ p ≅ tensorHom (𝟙 a) O ≫ p) :
    BicatSquare.IsCompatible (stepSquare (compSquare O) e) (stepSquare (compSquare O) e') x
      ((mapStep e (Iso.refl (O ≫ F))).symm ≪≫ whiskerRightIso x F ≪≫
        mapStep e' (Iso.refl (O ≫ F))) := by
  simp only [BicatSquare.IsCompatible, stepSquare_compSquare]
  generalize mapStep e (Iso.refl (O ≫ F)) = P, mapStep e' (Iso.refl (O ≫ F)) = P'
  rw [whisker_exchange_assoc]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  simp only [leftUnitor_naturality_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable {p₁ : tensorObj a W ⟶ W} {O' : W' ⟶ Y} {g : W ⟶ W'}

/-- The exchange of a letter past a shifted action. -/
abbrev shiftCell (O : W ⟶ X) (p : tensorObj a X ⟶ X) :
    swapHead a a W ≫ tensorHom (𝟙 a) (tensorHom (𝟙 a) O ≫ p) ≅
      tensorHom (𝟙 a) (tensorHom (𝟙 a) O) ≫ shift p :=
  whiskerLeftIso _ (compTensorLeft a _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (swapHeadNat (𝟙 a) (𝟙 a) O).symm _ ≪≫ α_ _ _ _

/-- A shifted carrying cell is one behind an exchange. -/
theorem isCompatible_shiftCell (s : BicatSquare O O' g F) (e : Carries p p' F) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (swapHeadNat (𝟙 a) (𝟙 a) g)
        (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (stepSquare s e)))
      (stepSquare (BicatSquare.tensor (BicatSquare.id (𝟙 a)) s) e.shift)
      (shiftCell O p) (shiftCell O' p') := by
  dsimp only [shiftCell, stepSquare, Carries.shift]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact (isCompatible_swapHeadNat_squares _ _ s).symm
      | exact isCompatible_compTensorLeft _ _ _
      | exact (isCompatible_compTensorLeft _ _ _).symm
      | apply IsCompatible.trans
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm

/-- Carrying cells which differ by a loop differ by it behind an exchange when shifted. -/
theorem isCompatible_shiftLoop {s : BicatSquare O O' g F} {e e' : Carries p p' F}
    {y : tensorHom (𝟙 a) O' ≫ p' ≅ tensorHom (𝟙 a) O' ≫ p'}
    (h : BicatSquare.IsCompatible (stepSquare s e) (stepSquare s e') (Iso.refl _) y) :
    BicatSquare.IsCompatible
      (stepSquare (BicatSquare.tensor (BicatSquare.id (𝟙 a)) s) e.shift)
      (stepSquare (BicatSquare.tensor (BicatSquare.id (𝟙 a)) s) e'.shift) (Iso.refl _)
      ((shiftCell O' p').symm ≪≫
        whiskerLeftIso (swapHead a a W') (tensorIso (Iso.refl (𝟙 a)) y) ≪≫ shiftCell O' p') := by
  have k := (isCompatible_shiftCell O s e).symm.trans
    ((((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 a))).tensor h).pasteLeft
        (swapHeadNat (𝟙 a) (𝟙 a) g)).trans (isCompatible_shiftCell O s e'))
  convert k using 1
  rw [tensorIso_refl]
  generalize shiftCell O p = Φ
  ext
  simp

/-- A cell past a further letter is its square with a letter in front. -/
theorem stepSquare_eq (s : BicatSquare O O' g F) (e : Carries p p' F) :
    stepSquare s e =
      (α_ _ _ _).symm ≪≫
        whiskerRightIso (compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) s ≪≫
          (compTensorLeft a _ _).symm) _ ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso _ e ≪≫ (α_ _ _ _).symm := by
  have h : BicatSquare.tensor (BicatSquare.id (𝟙 a)) s =
      compTensorLeft a g O' ≪≫ tensorIso (Iso.refl _) s ≪≫ (compTensorLeft a O F).symm :=
    Iso.ext (tensor_id_hom s)
  simp only [stepSquare, BicatSquare.paste, h]

/-- Composites of squares with letters in front of them. -/
theorem stepSquare_comp {W'' Z : M} {O'' : W'' ⟶ Z} {g' : W' ⟶ W''} {G : Y ⟶ Z}
    {p'' : tensorObj a Z ⟶ Z} (s : BicatSquare O O' g F) (s' : BicatSquare O' O'' g' G)
    (e : Carries p p' F) (e' : Carries p' p'' G) :
    stepSquare (BicatSquare.comp s s') (e.comp e') =
      BicatSquare.changeSides (compTensorLeft a g g') (Iso.refl (F ≫ G))
        (BicatSquare.comp (stepSquare s e) (stepSquare s' e')) := by
  simp only [stepSquare, Carries.comp]
  conv_lhs => arg 1; arg 1; rw [id_eq_changeSides_comp a]
  conv_lhs => arg 1; arg 2; rw [← BicatSquare.changeSides_refl (BicatSquare.comp s s')]
  rw [BicatSquare.tensor_changeSides, BicatSquare.tensor_comp,
    BicatSquare.changeSides_changeSides]
  simp only [compTensorLeft]
  rw [BicatSquare.paste_changeSides, ← BicatSquare.comp_paste]

end Steps

variable {m : tensorObj a a ⟶ a} {i : unit ⟶ a} {q : ℕ} {L : List PUnit.{o + 1}}
  (k : unit ⟶ tensorObj a a) {x c d : Fin q} (cs : NestColouring q L)

/-- The sides of the squares of a pair at the head. -/
abbrev pairSide :
    coevHead k (nest (letterObj a) L) ≫
        tensorHom (𝟙 a) (𝟙 (tensorObj a (nest (letterObj a) L))) ≫ 𝟙 _ ≅
      coevHead k (nest (letterObj a) L) :=
  whiskerLeftIso _ (ρ_ _ ≪≫ tensorId a _) ≪≫ ρ_ _

/-- A pair at the head as three squares. -/
theorem pairCell_eq_comp (c d : Fin q) :
    pairCell k c d cs =
      BicatSquare.changeSides (pairSide k) (Iso.refl (pairAct m k c d))
        (BicatSquare.comp (coevHeadNat k (openForest m i q cs)).symm
          (BicatSquare.comp
            (BicatSquare.tensor (BicatSquare.id (𝟙 a))
              (compSquare (F := act m q d) (tensorHom (𝟙 a) (openForest m i q cs))))
            (compSquare (F := act m q c)
              (tensorHom (𝟙 a) (openForest m i q (L := PUnit.unit :: L) (d, cs)))))) := by
  have hC := compTensorLeft_id_comp a
    (tensorHom (𝟙 a) (openForest m i q cs) ≫ act m q d)
  have h := tensor_id_hom (a := a)
    (compSquare (F := act m q d) (tensorHom (𝟙 a) (openForest m i q cs)))
  simp only [pairCell, pairSide]
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 a))
    (compSquare (F := act m q d) (tensorHom (𝟙 a) (openForest m i q cs))) = T at h ⊢
  change _ = _ ≫ tensorHom₂ (𝟙 (𝟙 a))
    (λ_ (tensorHom (𝟙 a) (openForest m i q cs) ≫ act m q d)).hom ≫ _ at h
  generalize coevHeadNat k (openForest m i q cs) = n
  generalize tensorHom₂ (𝟙 (𝟙 a))
    (λ_ (tensorHom (𝟙 a) (openForest m i q cs) ≫ act m q d)).hom = l at hC h ⊢
  generalize compTensorLeft a (𝟙 (tensorObj a (nest (letterObj a) L)))
    (tensorHom (𝟙 a) (openForest m i q cs) ≫ act m q d) = A at hC h ⊢
  generalize compTensorLeft a (tensorHom (𝟙 a) (openForest m i q cs)) (act m q d) = C at h ⊢
  generalize tensorId a (tensorObj a (nest (letterObj a) L)) = J at hC ⊢
  have hA : A.hom ≫ l = J.hom ▷ _ ≫ (λ_ _).hom := by
    rw [← hC, hom_inv_whiskerRight_assoc]
  rw [reassoc_of% hA] at h
  ext
  simp only [BicatSquare.changeSides, BicatSquare.comp, compSquare, Iso.trans_hom,
    Iso.symm_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom,
    whiskerLeftIso_inv, Iso.refl_hom, Bicategory.whiskerLeft_id, Category.comp_id, Category.assoc,
    comp_whiskerRight, h]
  symm
  calc
    _ = 𝟙 _ ⊗≫ coevHead k (nest (letterObj a) L) ◁ ((J.inv ≫ J.hom) ▷
            tensorHom (𝟙 a) (tensorHom (𝟙 a) (openForest m i q cs) ≫ act m q d)) ▷ act m q c ⊗≫
          coevHead k (nest (letterObj a) L) ◁ C.inv ▷ act m q c ⊗≫
            n.inv ▷ (tensorHom (𝟙 a) (act m q d) ≫ act m q c) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A loop behind an exchange, whiskered. -/
theorem whiskered_loop {B : Type u} [Bicategory.{w, v} B] {U V Z Z' : B} {S : U ⟶ V}
    {A : V ⟶ Z} {G : U ⟶ Z} {F : Z ⟶ Z'} {H : U ⟶ Z'} (Φ : S ≫ A ≅ G) (Y : A ≅ A)
    (P P' : G ≫ F ≅ H) :
    (P.symm ≪≫ whiskerRightIso (Φ.symm ≪≫ whiskerLeftIso S Y ≪≫ Φ) F ≪≫ P').hom =
      ((α_ _ _ _).symm ≪≫ whiskerRightIso Φ F ≪≫ P).symm.hom ≫
        S ◁ (whiskerRightIso Y F).hom ≫ ((α_ _ _ _).symm ≪≫ whiskerRightIso Φ F ≪≫ P').hom := by
  simp

/-- An exchange at the head as an exchange past a shifted action and a step. -/
theorem exchangeCell_eq (p : Carries (shift (act m q x)) (act m q x) (act m q c)) :
    exchangeCell p cs =
      (α_ _ _ _).symm ≪≫ whiskerRightIso (shiftCell (openForest m i q cs) (act m q x)) _ ≪≫
        mapStep p (Iso.refl (tensorHom (𝟙 a) (openForest m i q cs) ≫ act m q c)) := by
  simp only [exchangeCell, shiftCell, mapStep]
  generalize compTensorLeft a (tensorHom (𝟙 a) (openForest m i q cs)) (act m q c) = C
  simp [tensorIso_refl]

/-- A loop of a letter and a forest behind one exchange and back along another. -/
abbrev pairLoop {p p' : Carries (shift (act m q x)) (act m q x) (act m q c)}
    (w : openForest m i q (L := PUnit.unit :: L) (x, cs) ≅
      openForest m i q (L := PUnit.unit :: L) (x, cs)) :
    openForest m i q (L := PUnit.unit :: PUnit.unit :: L) (x, c, cs) ≅
      openForest m i q (L := PUnit.unit :: PUnit.unit :: L) (x, c, cs) :=
  (exchangeCell p cs).symm ≪≫
    whiskerLeftIso _ (whiskerRightIso (tensorIso (Iso.refl (𝟙 a)) w) (act m q c)) ≪≫
      exchangeCell p' cs

/-- A pair past a further letter, with the exchanges changed, differs by a loop of the forest. -/
theorem liftPair_eq (pc pc' : Carries (shift (act m q x)) (act m q x) (act m q c))
    (pd pd' : Carries (shift (act m q x)) (act m q x) (act m q d)) :
    liftCellMap (L := L) (L' := PUnit.unit :: PUnit.unit :: L) (cs := (c, d, cs)) (cs' := cs) x
        (pairCarriesOf k pc pd) (pairCell (i := i) k c d cs) =
      whiskerLeftIso _ (pairLoop (L := PUnit.unit :: L) (d, cs) (p := pc) (p' := pc')
          (stepLoop (tensorHom (𝟙 a) (openForest m i q cs)) pd pd')) ≪≫
        liftCellMap (L := L) (L' := PUnit.unit :: PUnit.unit :: L) (cs := (c, d, cs)) (cs' := cs) x
          (pairCarriesOf k pc' pd') (pairCell (i := i) k c d cs) := by
  let A : BicatSquare (openForest m i q cs)
      (tensorHom (𝟙 a) (tensorHom (𝟙 a) (openForest m i q cs)))
      (coevHead k (nest (letterObj a) L)) (coevHead k (slots a q)) :=
    (coevHeadNat k (openForest m i q cs)).symm
  let B := BicatSquare.tensor (BicatSquare.id (𝟙 a))
    (compSquare (F := act m q d) (tensorHom (𝟙 a) (openForest m i q cs)))
  let E := compSquare (F := act m q c)
    (tensorHom (𝟙 a) (openForest m i q (L := PUnit.unit :: L) (d, cs)))
  let y := stepLoop (tensorHom (𝟙 a) (openForest m i q cs)) pd pd'
  let mid := (shiftCell (tensorHom (𝟙 a) (openForest m i q cs) ≫ act m q d) (act m q x)).symm ≪≫
    whiskerLeftIso _ (tensorIso (Iso.refl (𝟙 a)) y) ≪≫
      shiftCell (tensorHom (𝟙 a) (openForest m i q cs) ≫ act m q d) (act m q x)
  let C := pairShiftCarries k (act m q x)
  have hy := isCompatible_stepSquare_mapStep (tensorHom (𝟙 a) (openForest m i q cs)) pd pd'
    (Iso.refl _)
  have hB : BicatSquare.IsCompatible (stepSquare B pd.shift) (stepSquare B pd'.shift)
      (Iso.refl _) mid := by
    refine isCompatible_shiftLoop _ ?_
    convert hy using 1
    simp only [y, stepLoop]
    generalize mapStep pd (Iso.refl (tensorHom (𝟙 a) (openForest m i q cs) ≫ act m q d)) = P,
      mapStep pd' (Iso.refl (tensorHom (𝟙 a) (openForest m i q cs) ≫ act m q d)) = P'
    ext
    simp
  have hE := isCompatible_stepSquare_mapStep
    (tensorHom (𝟙 a) (openForest m i q (L := PUnit.unit :: L) (d, cs))) pc pc' mid
  have hA := BicatSquare.isCompatible_refl (stepSquare A C)
  have h₁ := (hB.comp hE).changeSides (compTensorLeft a _ _) (Iso.refl _)
  rw [← stepSquare_comp, ← stepSquare_comp] at h₁
  have h₂ := (hA.comp h₁).changeSides (compTensorLeft a _ _) (Iso.refl _)
  rw [← stepSquare_comp, ← stepSquare_comp] at h₂
  have h₃ := h₂.changeSides (tensorIso (Iso.refl (𝟙 a)) (pairSide k)) (Iso.refl _)
  rw [← stepSquare_changeSides, ← stepSquare_changeSides, ← pairCell_eq_comp] at h₃
  simp only [BicatSquare.IsCompatible] at h₃
  simp only [liftCellMap, ← stepSquare_eq, pairCarriesOf, pairLoop]
  ext
  simp only [Iso.refl_hom, id_whiskerRight, Category.comp_id] at h₃
  rw [exchangeCell_eq, exchangeCell_eq]
  exact h₃.symm.trans (congrArg (· ≫ _) (congrArg (_ ◁ ·) (whiskered_loop (B := M)
    (shiftCell (openForest m i q (L := PUnit.unit :: L) (d, cs)) (act m q x))
    (tensorIso (Iso.refl (𝟙 a)) y)
    (mapStep pc (Iso.refl (tensorHom (𝟙 a) (openForest m i q (L := PUnit.unit :: L) (d, cs)) ≫
      act m q c)))
    (mapStep pc' (Iso.refl (tensorHom (𝟙 a) (openForest m i q (L := PUnit.unit :: L) (d, cs)) ≫
      act m q c))))))

end BordismPresentation.Push.Forest
