/-
A pair carrying the absorption of a colour.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CupAssocPass
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PairShiftPass
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.ActMap
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapCells
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Transpose.CupCups
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.ExchangeCoev

/-!
# The pair and the absorptions behind it

A pair at the head is a cup followed by a rebracketing, and a cup passes both by the exchange of
the slots. So a colour past a pair carries its absorption behind the two new slots to its
absorption, as soon as the absorption goes along the actions of colours.

## Main results

* `Push.Forest.isCompatible_pairShiftAbsorb`, `Push.Forest.isCompatible_pairAbsorb`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b b' c X : M}

/-- A cup passes another as the exchange of their slots says, whatever their objects. -/
theorem isCompatible_cupPassing_cupMoved (i : unit ⟶ a) (k : unit ⟶ b) (X : M) :
    IsCompatible
      (BicatSquare.paste (cupHeadNat i (cupHead k X))
        (Iso.symm (cupPassing k a X) :
          BicatSquare (𝟙 (tensorObj a X)) (swapHead a b X) (tensorHom (𝟙 a) (cupHead k X))
            (cupHead k (tensorObj a X))))
      (Iso.symm (cupHeadNat k (cupHead i X)) :
        BicatSquare (cupHead i X) (tensorHom (𝟙 b) (cupHead i X)) (cupHead k X)
          (cupHead k (tensorObj a X)))
      (ρ_ _) (cupMoved i b X) := by
  have e : exchangeCupCup k i X = whiskerLeftIso _ ((λ_ _).symm ≪≫ cupPassing k a X) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (cupHeadNat i (cupHead k X)).symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (cupMoved i b X) := rfl
  rw [show cupHeadNat k (cupHead i X) = exchangeCupCup k i X from
    (exchangeCupCup_eq k i X).symm, e]
  simp only [IsCompatible]
  generalize cupHeadNat i (cupHead k X) = N, cupPassing k a X = C, cupMoved i b X = S
  dsimp [BicatSquare.paste, whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ cupHead k X ◁ (S.hom ≫ S.inv) ⊗≫ N.hom ▷ swapHead a b X ⊗≫
          cupHead i X ◁ C.inv ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- A cup passes a rebracketing by the exchanges with the two factors. -/
theorem isCompatible_cupAssoc_cupMoved (i : unit ⟶ a) (b b' X : M) :
    IsCompatible
      (BicatSquare.paste (cupHeadNat i (associator b b' X).hom) (swapPairForward a b b' X))
      (Iso.symm (associatorNatThird b b' (cupHead i X)) :
        BicatSquare (tensorHom (𝟙 (tensorObj b b')) (cupHead i X))
          (tensorHom (𝟙 b) (tensorHom (𝟙 b') (cupHead i X))) (associator b b' X).hom
          (associator b b' (tensorObj a X)).hom)
      (cupMoved i (tensorObj b b') X) (cupMovedPair i b b' X) := by
  have e : associatorNatThird b b' (cupHead i X) = cupAssocSquare i b b' X := by
    ext; simp [cupAssocSquare]
  rw [e, ← cupAssocSlide_eq, cupAssocSlide]
  simp only [IsCompatible]
  generalize cupHeadNat i (associator b b' X).hom = N, swapPairForward a b b' X = F,
    cupMoved i (tensorObj b b') X = S, cupMovedPair i b b' X = S'
  dsimp [BicatSquare.paste, whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ (associator b b' X).hom ◁ (S'.hom ≫ S'.inv) ⊗≫ N.hom ▷ swapPair a b b' X ⊗≫
          cupHead i (tensorObj (tensorObj b b') X) ◁ F.hom ⊗≫
            S.hom ▷ (associator b b' (tensorObj a X)).hom ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

variable (k : unit ⟶ tensorObj b b') (i : unit ⟶ a)

/-- A lifted pair, read as a lifted cup and rebracketing. -/
theorem comp₃TensorLeft_eq_cup :
    (whiskerRightIso (compTensorLeft a (leftUnitor X).inv (tensorHom k (𝟙 X))).symm _ ≪≫
        α_ _ _ _ ≪≫ comp₃TensorLeft a (leftUnitor X).inv (tensorHom k (𝟙 X))
          (associator b b' X).hom) =
      compTensorLeft a (cupHead k X) (associator b b' X).hom ≪≫
        tensorIso (Iso.refl (𝟙 a)) (α_ _ _ _) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    comp₃TensorLeft]
  rw [← cancel_epi ((compTensorLeft a (leftUnitor X).inv (tensorHom k (𝟙 X))).hom ▷
    tensorHom (𝟙 a) (associator b b' X).hom), hom_inv_whiskerRight_assoc]
  exact (compTensorLeft_assoc a _ _ _).symm

/-- The slide past a pair is the passage past its cup and the rebracketing. -/
theorem coevPassage_eq :
    (Iso.symm (coevHeadPass k a X) :
      BicatSquare (𝟙 (tensorObj a X)) (swapPair a b b' X) (tensorHom (𝟙 a) (coevHead k X))
        (coevHead k (tensorObj a X))) =
    BicatSquare.changeSides
      (compTensorLeft a (cupHead k X) (associator b b' X).hom ≪≫
        tensorIso (Iso.refl (𝟙 a)) (α_ _ _ _))
      (α_ _ _ _)
      (BicatSquare.comp
        (Iso.symm (cupPassing k a X) :
          BicatSquare (𝟙 (tensorObj a X)) (swapHead a (tensorObj b b') X)
            (tensorHom (𝟙 a) (cupHead k X)) (cupHead k (tensorObj a X)))
        (swapPairForward a b b' X)) := by
  have h₁ := (BicatSquare.isCompatible_changeEnds (compTensorLeft a _ _) (Iso.refl _)
    (BicatSquare.paste
      (λ_ _ ≪≫ (leftUnitorInvSwapHead a X).symm :
        BicatSquare (tensorHom (𝟙 a) (leftUnitor X).inv) (leftUnitor (tensorObj a X)).inv
          (𝟙 (tensorObj a X)) (swapHead a unit X))
      (swapElbowSquare k a X))).symm
  have h := ((h₁.pasteRight ((swapPairForward a b b' X).symm :
      BicatSquare (tensorHom (𝟙 a) (associator b b' X).hom)
        (associator b b' (tensorObj a X)).hom (swapHead a (tensorObj b b') X)
        (swapPair a b b' X))).trans
    ((isCompatible_paste_assoc _ _ _).trans
      (isCompatible_layers_coevHeadPass k a X))).isNatural_symm
  rw [BicatSquare.paste_symm, Iso.symm_symm_eq, comp₃TensorLeft_eq_cup] at h
  refine BicatSquare.eq_changeSides ?_
  generalize compTensorLeft a (cupHead k X) (associator b b' X).hom ≪≫
    tensorIso (Iso.refl (𝟙 a)) (α_ _ _ _) = P at h ⊢
  simp only [IsNatural] at h
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv,
    id_whiskerRight, Category.id_comp, Category.comp_id] at h
  exact h

/-- A cup passes a pair at the head by the exchanges with the two slots of the pair. -/
theorem isCompatible_cupMovedPair_coev :
    IsCompatible
      (BicatSquare.paste (cupHeadNat i (coevHead k X))
        (Iso.symm (coevHeadPass k a X) :
          BicatSquare (𝟙 (tensorObj a X)) (swapPair a b b' X) (tensorHom (𝟙 a) (coevHead k X))
            (coevHead k (tensorObj a X))))
      (Iso.symm (coevHeadNat k (cupHead i X)) :
        BicatSquare (cupHead i X) (tensorHom (𝟙 b) (tensorHom (𝟙 b') (cupHead i X)))
          (coevHead k X) (coevHead k (tensorObj a X)))
      (ρ_ _) (cupMovedPair i b b' X) := by
  have hL : cupHeadNat i (coevHead k X) =
      BicatSquare.changeSides (α_ _ _ _)
        (compTensorLeft a (cupHead k X) (associator b b' X).hom ≪≫
          tensorIso (Iso.refl (𝟙 a)) (α_ _ _ _))
        (BicatSquare.comp (cupHeadNat i (cupHead k X))
          (cupHeadNat i (associator b b' X).hom)) := by
    have e : cupHeadNat i (coevHead k X) = BicatSquare.changeSides
        (α_ (SymmetricMonoidalBicategoryData.leftUnitor X).inv (tensorHom k (𝟙 X))
          (associator b b' X).hom)
        (tensorIso (Iso.refl (𝟙 a)) (α_ _ _ _))
        (cupHeadNat i (cupHead k X ≫ (associator b b' X).hom)) :=
      BicatSquare.eq_changeSides (cupHeadNat_natural i (Iso.hom
        (α_ (SymmetricMonoidalBicategoryData.leftUnitor X).inv (tensorHom k (𝟙 X))
          (associator b b' X).hom)))
    rw [e, cupHeadNat_comp, BicatSquare.changeSides_changeSides, Iso.refl_trans]
  have hR : (Iso.symm (coevHeadNat k (cupHead i X)) :
        BicatSquare (cupHead i X) (tensorHom (𝟙 b) (tensorHom (𝟙 b') (cupHead i X)))
          (coevHead k X) (coevHead k (tensorObj a X))) =
      BicatSquare.changeSides (α_ _ _ _) (α_ _ _ _)
        (BicatSquare.comp
          (Iso.symm (cupHeadNat k (cupHead i X)) :
            BicatSquare (cupHead i X) (tensorHom (𝟙 (tensorObj b b')) (cupHead i X))
              (cupHead k X) (cupHead k (tensorObj a X)))
          (Iso.symm (associatorNatThird b b' (cupHead i X)) :
            BicatSquare (tensorHom (𝟙 (tensorObj b b')) (cupHead i X))
              (tensorHom (𝟙 b) (tensorHom (𝟙 b') (cupHead i X))) (associator b b' X).hom
              (associator b b' (tensorObj a X)).hom)) := by
    have h := (BicatSquare.isCompatible_paste_assoc (leftUnitorNat (cupHead i X)).mate
      (elbowExchangeSquare k (cupHead i X))
      (associatorNatThird b b' (cupHead i X))).isNatural_symm
    rw [← coevHeadNat_eq_layers, BicatSquare.paste_symm] at h
    exact BicatSquare.eq_changeSides h
  rw [hL, coevPassage_eq, hR, BicatSquare.paste_changeSides, BicatSquare.comp_paste]
  exact ((isCompatible_cupPassing_cupMoved i k X).comp
    (isCompatible_cupAssoc_cupMoved i b b' X)).changeSides _ _

/-- Two factors moved past a lifted composite, one after the other and together. -/
theorem liftTwice_assoc {p q r s z : M} (x : M) {u : p ⟶ q} (σ : q ⟶ r) {g : r ⟶ s}
    {v : p ⟶ r} (e : u ≫ σ ≅ v) {U : tensorObj x p ⟶ z}
    {W : z ⟶ tensorObj x q} (E : U ≫ W ≅ tensorHom (𝟙 x) u)
    {t : p ⟶ s} (f : v ≫ g ≅ t) :
    (whiskerLeftIso U (α_ W (tensorHom (𝟙 x) σ) (tensorHom (𝟙 x) g) ≪≫
        whiskerLeftIso W (compTensorLeft x σ g)).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso E _ ≪≫
        compTensorLeft x u σ ≪≫ tensorIso (Iso.refl _) e) _ ≪≫
      compTensorLeft x v g ≪≫ tensorIso (Iso.refl (𝟙 x)) f).hom =
    ((α_ _ _ _).symm ≪≫ whiskerRightIso E _ ≪≫ compTensorLeft x u (σ ≫ g) ≪≫
      tensorIso (Iso.refl _) ((α_ _ _ _).symm ≪≫ whiskerRightIso e g ≪≫ f)).hom := by
  have hI : ∀ {Y Z : M} {h h' : Y ⟶ Z} (η : h ≅ h'),
      (tensorIso (Iso.refl (𝟙 x)) η).hom = tensorHom₂ (𝟙 (𝟙 x)) η.hom := fun _ => rfl
  have ha := compTensorLeft_assoc x u σ g
  have hn := HomFunctor.compTensorLeft_natural_left x e.hom g
  have hT : tensorHom₂ (𝟙 (𝟙 x)) ((α_ u σ g).inv ≫ e.hom ▷ g ≫ f.hom) =
      tensorHom₂ (𝟙 (𝟙 x)) (α_ u σ g).inv ≫ tensorHom₂ (𝟙 (𝟙 x)) (e.hom ▷ g) ≫
        tensorHom₂ (𝟙 (𝟙 x)) f.hom := by
    rw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]; simp
  have hi : tensorHom₂ (𝟙 (𝟙 x)) (α_ u σ g).hom ≫ tensorHom₂ (𝟙 (𝟙 x)) (α_ u σ g).inv = 𝟙 _ := by
    rw [← HomFunctor.tensorHom₂_comp]; simpa using HomFunctor.tensorHom₂_id (𝟙 x) ((u ≫ σ) ≫ g)
  generalize compTensorLeft x u σ = C₁, compTensorLeft x σ g = C₂,
    compTensorLeft x u (σ ≫ g) = C₃, compTensorLeft x (u ≫ σ) g = C₄,
    compTensorLeft x v g = C₅ at ha hn ⊢
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, hI, hT, comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ ((U ≫ W) ◁ C₂.inv ≫ E.hom ▷ (tensorHom (𝟙 x) σ ≫
          tensorHom (𝟙 x) g)) ⊗≫ (C₁.hom ▷ tensorHom (𝟙 x) g ≫
            (tensorHom₂ (𝟙 (𝟙 x)) e.hom ▷ tensorHom (𝟙 x) g ≫ C₅.hom) ≫
              tensorHom₂ (𝟙 (𝟙 x)) f.hom) := by bicategory
    _ = 𝟙 _ ⊗≫ ((U ≫ W) ◁ C₂.inv ≫ E.hom ▷ (tensorHom (𝟙 x) σ ≫
          tensorHom (𝟙 x) g)) ⊗≫ (((C₁.hom ▷ tensorHom (𝟙 x) g ≫ C₄.hom ≫
            tensorHom₂ (𝟙 (𝟙 x)) (α_ u σ g).hom) ≫ tensorHom₂ (𝟙 (𝟙 x)) (α_ u σ g).inv) ≫
              tensorHom₂ (𝟙 (𝟙 x)) (e.hom ▷ g) ≫ tensorHom₂ (𝟙 (𝟙 x)) f.hom) := by
      rw [hn]; simp only [Category.assoc, reassoc_of% hi]
    _ = 𝟙 _ ⊗≫ E.hom ▷ tensorHom (𝟙 x) (σ ≫ g) ⊗≫
          tensorHom (𝟙 x) u ◁ (C₂.inv ≫ C₂.hom) ⊗≫ (C₃.hom ≫
            tensorHom₂ (𝟙 (𝟙 x)) (α_ u σ g).inv ≫ tensorHom₂ (𝟙 (𝟙 x)) (e.hom ▷ g) ≫
              tensorHom₂ (𝟙 (𝟙 x)) f.hom) := by
      rw [ha, whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

section Colours

variable {m : tensorObj a a ⟶ a} {i : unit ⟶ a}
  {α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m}
  {l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom} {β : m ≅ braiding a a ≫ m} {q : ℕ}

/-- An action past a pair carries its absorption behind the two new slots to its absorption. -/
theorem isCompatible_pairShiftAbsorb (k : unit ⟶ tensorObj a a) (c : Fin q) :
    IsCompatible
      (BicatSquare.paste (cupHeadNat i (coevHead k (slots a q)))
        (pairShiftCarries k (act m q c)))
      (BicatSquare.id (coevHead k (slots a q)))
      (absorb m l q c) (absorb m l (q + 2) c.succ.succ) := by
  let A := act m q c
  let H : BicatSquare A (tensorHom (𝟙 a) (tensorHom (𝟙 a) A)) (coevHead k (slots a (q + 1)))
      (coevHead k (slots a q)) :=
    (coevHeadNat k A).symm
  have h₁ := (((isCompatible_pairShiftCarries_layers k A).pasteLeft
    (cupHeadNat i (coevHead k (slots a q)))).symm.trans
      (BicatSquare.isCompatible_paste_assoc _ _ _).symm).trans
    ((isCompatible_cupMovedPair_coev (a := a) (X := slots a q) k i).pasteRight H)
  have hN := (BicatSquare.isNatural_changeSides
    (BicatSquare.comp (coevHeadNat k (cupHead i (slots a q))) (coevHeadNat k A))
    (Iso.refl _) (tensorComp _ _ _ _ ≪≫
      tensorIso (λ_ (𝟙 a)) (compTensorLeft a _ _))).isCompatible_symm
  rw [← coevHeadNat_comp, BicatSquare.comp_symm] at hN
  have h₂ := (h₁.trans hN).trans (BicatSquare.IsNatural.isCompatible_symm
    (p := absorb m l q c)
    (q := tensorIso (Iso.refl (𝟙 a)) (tensorIso (Iso.refl (𝟙 a)) (absorb m l q c)))
    (coevHeadNat_natural k (absorb m l q c).hom))
  have h₃ : IsCompatible
      (Iso.symm (coevHeadNat k (𝟙 (slots a q))) :
        BicatSquare (𝟙 (slots a q)) (tensorHom (𝟙 a) (tensorHom (𝟙 a) (𝟙 (slots a q))))
          (coevHead k (slots a q)) (coevHead k (slots a q)))
      (BicatSquare.id (coevHead k (slots a q))) (Iso.refl _)
      (tensorIso (Iso.refl _) (tensorId a (slots a q)) ≪≫ tensorId a _) := by
    rw [coevHeadNat_id]
    simp only [BicatSquare.IsCompatible]
    dsimp [BicatSquare.changeSides, BicatSquare.idSides, BicatSquare.id, whiskerLeftIso,
      whiskerRightIso]
    simp
  refine (congrArg₂ (fun p q => IsCompatible _ _ p q) ?_ ?_).mp (h₂.trans h₃)
  · ext
    simp [A]
  · ext
    change _ = ((α_ _ _ _).symm ≪≫ whiskerRightIso (cupSwap i (slots a (q + 1))) _ ≪≫
      compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) ((α_ _ _ _).symm ≪≫
        whiskerRightIso (cupSwap i (slots a q)) _ ≪≫ compTensorLeft a _ _ ≪≫
          tensorIso (Iso.refl _) (absorb m l q c) ≪≫ tensorId _ _) ≪≫ tensorId _ _).hom
    simp only [shiftTwice, cupMovedPair, tensorComp_tensorIso]
    rw [show cupMoved i a (tensorObj a (slots a q)) = cupSwap i (slots a (q + 1)) from rfl,
      show cupMoved i a (slots a q) = cupSwap i (slots a q) from rfl]
    have hL : ∀ {Y Z : M} {f f' f'' : Y ⟶ Z} (η : f ≅ f') (θ : f' ≅ f''),
        tensorIso (Iso.refl (𝟙 a)) η ≪≫ tensorIso (Iso.refl (𝟙 a)) θ =
          tensorIso (Iso.refl (𝟙 a)) (η ≪≫ θ) := fun η θ => by
      ext; simp [← PrelaxFunctor.map₂_comp]
    have e := congrArg (fun z => z ≫ (tensorId a (tensorObj a (slots a q))).hom)
      (liftTwice_assoc a (swapHead a a (slots a q)) (cupSwap i (slots a q))
        (cupSwap i (slots a (q + 1))) (compTensorLeft a (cupHead i (slots a q)) A ≪≫
          tensorIso (Iso.refl (𝟙 a)) (absorb m l q c) ≪≫ tensorId a (slots a q)))
    simp only [compTensorLeftTwice, Iso.trans_hom, Category.assoc, ← hL] at e ⊢
    exact e

/-- A colour past a pair carries the absorption of a colour behind it to its absorption. -/
theorem isCompatible_pairAbsorb (ht : ∀ q, (ColourMap.transpose (m := m) q).IsNatural α l)
    (hj : ∀ q, (ColourMap.join α β q).IsNatural α l) (k : unit ⟶ tensorObj a a)
    (x y c : Fin q) :
    IsCompatible
      (BicatSquare.paste (cupHeadNat i (pairAct m k x y)) (pairCarries m α β k x y c))
      (BicatSquare.id (pairAct m k x y)) (absorb m l q c) (absorb m l q c) := by
  have hs : IsCompatible
      (BicatSquare.paste (cupHeadNat i (tensorHom (𝟙 a) (act m q y)))
        (pass m α β q c y).shift)
      (BicatSquare.id (tensorHom (𝟙 a) (act m q y)))
      (absorb m l (q + 2) c.succ.succ) (absorb m l (q + 1) c.succ) := by
    have h := (cupSwap_natural i (act m q y)).pasteRight
      (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pass m α β q c y))
    exact (isCompatible_paste_assoc _ _ _).symm.trans (h.trans
      ((isCompatible_compTensorLeft _ _ _).trans
        (((isCompatible_refl _).tensor (isCompatible_absorb_pass ht hj q c y)).trans
          (isCompatible_tensor_id _ _))))
  have h₂₃ : IsCompatible
      (BicatSquare.paste (cupHeadNat i (tensorHom (𝟙 a) (act m q y) ≫ act m q x))
        ((pass m α β q c y).shift.comp (pass m α β q c x)))
      (BicatSquare.id (tensorHom (𝟙 a) (act m q y) ≫ act m q x))
      (absorb m l (q + 2) c.succ.succ) (absorb m l q c) := by
    have h := hs.comp (isCompatible_absorb_pass ht hj q c x)
    rw [← BicatSquare.comp_paste, BicatSquare.id_comp] at h
    rw [cupHeadNat_comp, Carries.comp, BicatSquare.paste_changeSides,
      BicatSquare.changeSides_refl]
    exact h
  have h := (isCompatible_pairShiftAbsorb (l := l) k c).comp h₂₃
  rw [← BicatSquare.comp_paste, BicatSquare.id_comp] at h
  rw [pairCarries_eq]
  change IsCompatible
    (BicatSquare.paste
      (cupHeadNat i (coevHead k (slots a q) ≫ tensorHom (𝟙 a) (act m q y) ≫ act m q x))
      ((pairShiftCarries k (act m q c)).comp
        ((pass m α β q c y).shift.comp (pass m α β q c x))))
    (BicatSquare.id (coevHead k (slots a q) ≫ tensorHom (𝟙 a) (act m q y) ≫ act m q x))
    (absorb m l q c) (absorb m l q c)
  rw [cupHeadNat_comp, Carries.comp, BicatSquare.paste_changeSides, BicatSquare.changeSides_refl]
  exact h

end Colours

end BordismPresentation.Push.Forest
