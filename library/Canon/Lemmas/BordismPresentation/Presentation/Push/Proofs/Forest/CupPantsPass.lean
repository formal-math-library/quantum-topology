/-
A cup slid past the pants at the head.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CupCapExchange
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PantsNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Respects

/-!
# A cup and pants in either order

A cup behind the two factors of pants is, by the square of the pants, a cup behind their product,
and also, moved to the head past both factors, slid past the pants and moved back, one behind
the product.  These agree: between a unit and a product they are structural cells, and both are
natural in the cup and in the pants.  So the exchange carries what the cup carries at the head to
the pants behind it.

## Main results

* `Push.Forest.cupPantsSlide_eq`, `Push.Forest.respects_cupSwap_newest`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicategoricalCoherence BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b b' r c : M}

/-- A 1-morphism from a product applied to the first two factors. -/
abbrev pantsAt (m : tensorObj b b' ⟶ r) (c : M) :
    tensorObj b (tensorObj b' c) ⟶ tensorObj r c :=
  (associator b b' c).inv ≫ tensorHom m (𝟙 c)

/-- A factor `a` slides past the pants. -/
def pantsPassing (m : tensorObj b b' ⟶ r) (a c : M) :
    BicatSquare (tensorHom (𝟙 a) (pantsAt m c)) (pantsAt m (tensorObj a c))
      (swapPair a b b' c) (swapHead a r c) :=
  BicatSquare.changeEnds (compTensorLeft a _ _) (Iso.refl _)
    (BicatSquare.paste (swapPairSquare a b b' c) (swapElbowSquare m a c))

/-- A cup moved behind a factor. -/
def cupMoved (i : unit ⟶ a) (b c : M) :
    cupHead i (tensorObj b c) ≫ swapHead a b c ≅ tensorHom (𝟙 b) (cupHead i c) :=
  whiskerRightIso ((λ_ _).symm ≪≫ cupPassing i b c) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (swapHeadInvolution b a c) ≪≫ ρ_ _

variable (i : unit ⟶ a) (m : tensorObj b b' ⟶ r)

/-- A cup behind two factors moved to the head, slid past the pants and moved back. -/
def cupPantsSlide (c : M) :
    tensorHom (𝟙 b) (tensorHom (𝟙 b') (cupHead i c)) ≫ pantsAt m (tensorObj a c) ≅
      pantsAt m c ≫ tensorHom (𝟙 r) (cupHead i c) :=
  whiskerRightIso (tensorIso (Iso.refl _) (cupMoved i b' c).symm ≪≫
      (compTensorLeft b _ _).symm ≪≫ whiskerRightIso (cupMoved i b (tensorObj b' c)).symm _ ≪≫
        α_ _ _ _) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (pantsPassing m a c) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (cupHeadNat i (pantsAt m c)).symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (cupMoved i r c)

/-- The square of the pants at a cup. -/
def cupPantsSquare (c : M) :
    tensorHom (𝟙 b) (tensorHom (𝟙 b') (cupHead i c)) ≫ pantsAt m (tensorObj a c) ≅
      pantsAt m c ≫ tensorHom (𝟙 r) (cupHead i c) :=
  BicatSquare.paste (associatorInvNat (𝟙 b) (𝟙 b') (cupHead i c))
    (BicatSquare.tensor
      (whiskerRightIso (tensorId b b') m ≪≫ λ_ m ≪≫ (ρ_ m).symm : BicatSquare m m _ (𝟙 r))
      (BicatSquare.id (cupHead i c)))

section Natural

variable {a₁ b₁ b₁' r₁ X Y : M} {i} {m} {i₁ : unit ⟶ a₁} {m₁ : tensorObj b₁ b₁' ⟶ r₁}
  {g : a ⟶ a₁} {f : b ⟶ b₁} {f' : b' ⟶ b₁'} {h : r ⟶ r₁}
  (sI : BicatSquare i i₁ (𝟙 (unit : M)) g) (sM : BicatSquare m m₁ (tensorHom f f') h)

/-- The square of pants along a square of their 1-morphisms. -/
abbrev pantsNat (F : X ⟶ Y) :
    BicatSquare (pantsAt m X) (pantsAt m₁ Y) (tensorHom f (tensorHom f' F)) (tensorHom h F) :=
  BicatSquare.paste (associatorInvNat f f' F) (BicatSquare.tensor sM (BicatSquare.id F))

/-- A cup moved behind a factor is natural. -/
theorem cupMoved_natural (f : b ⟶ b₁) (F : X ⟶ Y) :
    IsCompatible
      (BicatSquare.paste (cupNat sI (tensorHom f F)) (swapHeadNat g f F))
      (BicatSquare.tensor (BicatSquare.id f) (cupNat sI F))
      (cupMoved i b X) (cupMoved i₁ b₁ Y) := by
  dsimp only [cupMoved]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact cupPassing_natural sI f F
      | exact swapHeadInvolution_natural _ _ _
      | exact isCompatible_paste_id _
      | exact (isCompatible_id_paste _).symm
      | apply IsCompatible.trans
    | exact isCompatible_paste_assoc _ _ _

/-- Rebracketing the exchanges with two factors is natural. -/
theorem swapPairSquare_natural (g : a ⟶ a₁) (F : X ⟶ Y) :
    IsCompatible
      (BicatSquare.paste
        (BicatSquare.paste (swapHeadNat g f (tensorHom f' F))
          (BicatSquare.tensor (BicatSquare.id f) (swapHeadNat g f' F)))
        (associatorInvNat f f' (tensorHom g F)))
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id g) (associatorInvNat f f' F))
        (swapHeadNat g (tensorHom f f') F))
      (swapPairSquare a b b' X) (swapPairSquare a₁ b₁ b₁' Y) := by
  dsimp only [swapPairSquare, bicategoricalIsoComp, bicategoricalIso]
  simp only [assoc_iso, assoc'_iso, refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, right_iso]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact blockExchange_natural _ _ _ _
      | apply IsCompatible.trans
      | exact isCompatible_refl _
      | exact isCompatible_id_paste _
      | exact isCompatible_paste_id _
      | exact (isCompatible_paste_id _).symm
      | exact (isCompatible_id_paste _).symm
      | exact (isCompatible_associator_unit _ _ _).symm
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm
    | exact isCompatible_refl _

/-- The slide past pants is natural in their 1-morphism. -/
theorem pantsPassing_natural (g : a ⟶ a₁) (F : X ⟶ Y) :
    IsCompatible
      (BicatSquare.paste
        (BicatSquare.paste (swapHeadNat g f (tensorHom f' F))
          (BicatSquare.tensor (BicatSquare.id f) (swapHeadNat g f' F)))
        (pantsNat sM (tensorHom g F)))
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id g) (pantsNat sM F))
        (swapHeadNat g h F))
      (pantsPassing m a X) (pantsPassing m₁ a₁ Y) := by
  have hE : IsCompatible
      (BicatSquare.paste (swapHeadNat g (tensorHom f f') F)
        (BicatSquare.tensor sM (BicatSquare.id (tensorHom g F))))
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id g) (BicatSquare.tensor sM (BicatSquare.id F)))
        (swapHeadNat g h F))
      (swapElbowSquare m a X) (swapElbowSquare m₁ a₁ Y) := by
    dsimp only [swapElbowSquare]
    refine IsCompatible.trans
      (((isCompatible_refl sM).tensor (isCompatible_tensor_id g F).symm).pasteLeft _) ?_
    exact (isCompatible_swapHeadNat_squares (BicatSquare.id g) sM (BicatSquare.id F)).symm
  exact ((isCompatible_refl _).symm.pasteLeft _).trans
    (((swapPairSquare_natural g F).pasteFaces hE).trans
      ((isCompatible_compTensorLeft g _ _).pasteRight _))

/-- The slide of a cup past pants is natural in both. -/
theorem cupPantsSlide_natural (F : X ⟶ Y) :
    IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id f)
          (BicatSquare.tensor (BicatSquare.id f') (cupNat sI F)))
        (pantsNat sM (tensorHom g F)))
      (BicatSquare.paste (pantsNat sM F) (BicatSquare.tensor (BicatSquare.id h) (cupNat sI F)))
      (cupPantsSlide i m X) (cupPantsSlide i₁ m₁ Y) := by
  dsimp only [cupPantsSlide]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact cupMoved_natural sI _ _
      | exact (cupMoved_natural sI _ _).symm
      | exact pantsPassing_natural sM g F
      | exact (isCompatible_cupNat sI (pantsNat sM F)).symm
      | exact isCompatible_compTensorLeft _ _ _
      | exact (isCompatible_compTensorLeft _ _ _).symm
      | apply IsCompatible.trans
      | apply IsCompatible.tensor
      | exact isCompatible_refl _
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm

/-- The square of pants at a cup is natural in both. -/
theorem cupPantsSquare_natural (F : X ⟶ Y) :
    IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id f)
          (BicatSquare.tensor (BicatSquare.id f') (cupNat sI F)))
        (pantsNat sM (tensorHom g F)))
      (BicatSquare.paste (pantsNat sM F) (BicatSquare.tensor (BicatSquare.id h) (cupNat sI F)))
      (cupPantsSquare i m X) (cupPantsSquare i₁ m₁ Y) := by
  have hS : IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id f) (BicatSquare.id f')) sM)
      (BicatSquare.paste sM (BicatSquare.id h))
      (whiskerRightIso (tensorId b b') m ≪≫ λ_ m ≪≫ (ρ_ m).symm)
      (whiskerRightIso (tensorId b₁ b₁') m₁ ≪≫ λ_ m₁ ≪≫ (ρ_ m₁).symm) :=
    ((isCompatible_tensor_id f f').pasteRight sM).trans
      ((isCompatible_id_paste sM).trans (isCompatible_paste_id sM).symm)
  have hu : IsCompatible (BicatSquare.paste (cupNat sI F) (BicatSquare.id (tensorHom g F)))
      (BicatSquare.paste (BicatSquare.id F) (cupNat sI F))
      (BicatSquare.id (cupHead i X)) (BicatSquare.id (cupHead i₁ Y)) :=
    (isCompatible_paste_id _).trans (isCompatible_id_paste _).symm
  have hT := (isCompatible_tensor_paste _ _ _ _).symm.trans
    ((hS.tensor hu).trans (isCompatible_tensor_paste _ _ _ _))
  have hA := isCompatible_associatorInvNat_squares (BicatSquare.id f) (BicatSquare.id f')
    (cupNat sI F)
  exact (isCompatible_paste_assoc _ _ _).symm.trans ((hA.pasteRight _).trans
    ((isCompatible_paste_assoc _ _ _).trans ((hT.pasteLeft _).trans
      (isCompatible_paste_assoc _ _ _).symm)))

end Natural

/-- Between a unit and a product the two agree, as structural cells do. -/
theorem cupPantsSlide_unit (b b' c : M) :
    cupPantsSlide (𝟙 (unit : M)) (𝟙 (tensorObj b b')) c =
      cupPantsSquare (𝟙 (unit : M)) (𝟙 (tensorObj b b')) c := by
  let l := CobordismLow.Named.letter fun o : Option Bool => o.elim c fun t => cond t b b'
  exact Iso.ext (Eq.mp (by rfl) (CobordismLow.Named.val_hom_eq
    (cupPantsSlide (𝟙 unit) (𝟙 (tensorObj (l (some true)) (l (some false)))) (l none))
    (cupPantsSquare (𝟙 unit) (𝟙 (tensorObj (l (some true)) (l (some false)))) (l none))))

/-- The square of pants at a cup is the slide of the cup past them. -/
theorem cupPantsSlide_eq (c : M) : cupPantsSlide i m c = cupPantsSquare i m c := by
  have h₁ : cupPantsSlide (𝟙 (unit : M)) m c = cupPantsSquare (𝟙 (unit : M)) m c := by
    let sI := BicatSquare.idSides (𝟙 (unit : M))
    let sM : BicatSquare (𝟙 (tensorObj b b')) m (tensorHom (𝟙 b) (𝟙 b')) m :=
      whiskerRightIso (tensorId b b') m
    have h := cupPantsSlide_natural sI sM (𝟙 c)
    rw [cupPantsSlide_unit] at h
    exact isCompatible_eq_snd (tensorIso (Iso.refl _) (tensorId b' c) ≪≫ tensorId b _) h
      (cupPantsSquare_natural sI sM (𝟙 c))
  let sI : BicatSquare (𝟙 (unit : M)) i (𝟙 (unit : M)) i := Iso.refl _
  let sM := BicatSquare.changeSides (tensorId b b').symm (Iso.refl _) (BicatSquare.idSides m)
  have h := cupPantsSlide_natural sI sM (𝟙 c)
  rw [h₁] at h
  exact isCompatible_eq_snd (tensorIso (Iso.refl _) (tensorId b' c) ≪≫ tensorId b _) h
    (cupPantsSquare_natural sI sM (𝟙 c))

/-- The exchange carries what a cup carries at the head to the pants behind it. -/
theorem respects_cupSwap_newest {d X : M} (i : unit ⟶ d) (m : tensorObj d d ⟶ d) :
    Respects (cupSwap i X) ((cupCarries i (pantsHead m X)).comp (pantsSwapBack m X))
      (pantsHeadNat m (cupHead i X)) := by
  have h : pantsHeadNat m (cupHead i X) = cupPantsSlide i m X := (cupPantsSlide_eq i m X).symm
  have h₁ : ∀ Y : M, cupMoved i d Y = cupSwap i Y := fun _ => rfl
  have h₂ : pantsPassing m d X = pantsSlide m X := rfl
  rw [h]
  simp only [Respects, BicatSquare.IsNatural, cupPantsSlide, h₁, h₂]
  rw [show tensorIso (Iso.refl (𝟙 d)) (cupSwap i X).symm =
    (tensorIso (Iso.refl (𝟙 d)) (cupSwap i X)).symm from rfl]
  generalize tensorIso (Iso.refl (𝟙 d)) (cupSwap i X) = φ'
  generalize cupSwap i X = φ
  simp only [cupSwap, cupCarries, pantsSwapBack, Carries.comp]
  generalize compTensorLeft d (cupHead i (tensorObj d X)) (swapHead d d X) = C
  generalize cupHeadNat i (pantsHead m X) = N
  generalize pantsSlide m X = P
  generalize cupSlide i (tensorObj d X) = S
  generalize swapHeadInvolution d d (tensorObj d X) = I
  dsimp [whiskerLeftIso, whiskerRightIso]
  rw [comp_whiskerRight, Category.assoc, hom_inv_whiskerRight_assoc]
  calc
    _ = 𝟙 _ ⊗≫ C.inv ▷ pantsHead m (tensorObj d X) ⊗≫
          tensorHom (𝟙 d) (cupHead i (tensorObj d X)) ◁
            I.inv ▷ (tensorHom (𝟙 d) (swapHead d d X) ≫ pantsHead m (tensorObj d X)) ⊗≫
          (S.inv ▷ ((swapHead d d (tensorObj d X) ≫ tensorHom (𝟙 d) (swapHead d d X)) ≫
              pantsHead m (tensorObj d X)) ≫
            (𝟙 _ ≫ cupHead i (tensorObj d (tensorObj d X))) ◁ P.hom) ⊗≫
          N.inv ▷ swapHead d d X ⊗≫ pantsHead m X ◁ φ.hom ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

end BordismPresentation.Push.Forest
