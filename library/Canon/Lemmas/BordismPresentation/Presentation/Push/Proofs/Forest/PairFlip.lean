/-
A pair of exchanges, flipped, is a colour past the pair.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Composites
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Flip
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PairCarries
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PairShifted
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.CompCancel

/-!
# An action past a pair, read from the pair

When two actions carry each other's shifts, an action past a pair of them is, read from the pair,
the square of the pair along the action: each exchange is flipped back and the exchanges cancel.

## Main results

* `Push.Forest.isCompatible_pairRunSquare_flip`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

/-- An insertion slid back past two exchanges, then exchanges which cancel with them. -/
theorem isCompatible_insert_cancel {B : Type u} [Bicategory.{w, v} B] {W V V' E Y : B}
    {U : W ⟶ V} {sp : V ⟶ V'} {pull : V' ⟶ V} {c' : W ⟶ V'} {c : Y ⟶ E} {P : V' ⟶ E}
    {L : E ⟶ Y} {L' : V' ⟶ W} {L₁ : V ⟶ W} {q : W ⟶ Y} (N : BicatSquare c' c q P)
    (S : U ≫ sp ≅ c') (η : 𝟙 V ≅ sp ≫ pull) (X : pull ≫ L₁ ≅ L') (b : BicatSquare L' L P q) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (N ≪≫ whiskerRightIso S.symm P ≪≫ α_ _ _ _ : BicatSquare U c q (sp ≫ P))
        (BicatSquare.changeSides (Iso.refl _) (λ_ q)
          (BicatSquare.comp (whiskerLeftIso sp X.symm ≪≫ (α_ _ _ _).symm ≪≫
              whiskerRightIso η.symm L₁ ≪≫ λ_ _ ≪≫ (ρ_ _).symm :
                BicatSquare L₁ L' sp (𝟙 W)) b)))
      (BicatSquare.paste N b)
      (whiskerRightIso ((ρ_ _).symm ≪≫ whiskerLeftIso U η ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso S pull) L₁ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso c' X)
      (Iso.refl _) := by
  simp only [BicatSquare.IsCompatible]
  dsimp [whiskerLeftIso, whiskerRightIso]
  symm
  calc
    _ = 𝟙 _ ⊗≫ N.hom ▷ L ⊗≫ S.inv ▷ (P ≫ L) ⊗≫ U ◁ sp ◁ b.hom ⊗≫
          U ◁ sp ◁ X.inv ▷ q ⊗≫ U ◁ (η.inv ≫ η.hom) ▷ (L₁ ≫ q) ⊗≫
          (S.hom ▷ (pull ≫ L₁) ≫ c' ◁ X.hom) ▷ q ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ N.hom ▷ L ⊗≫ S.inv ▷ (P ≫ L) ⊗≫ U ◁ sp ◁ b.hom ⊗≫
          U ◁ sp ◁ (X.inv ≫ X.hom) ▷ q ⊗≫ S.hom ▷ (L' ≫ q) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ N.hom ▷ L ⊗≫ S.inv ▷ (P ≫ L) ⊗≫
          ((U ≫ sp) ◁ b.hom ≫ S.hom ▷ (L' ≫ q)) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ N.hom ▷ L ⊗≫ (S.inv ≫ S.hom) ▷ (P ≫ L) ⊗≫ c' ◁ b.hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The image of a cancellation in front of a 1-morphism. -/
theorem mapPseudofunctor_unshift {B C : Type u} [Bicategory.{w, v} B] [Bicategory.{w, v} C]
    (Φ : B ⥤ᵖ C) {x z : B} {s : x ⟶ x} (ι : s ≫ s ≅ 𝟙 x) (P : x ⟶ z) :
    BicatSquare.changeSides (Iso.refl _) (Φ.mapId z)
        (mapPseudofunctor Φ ((α_ _ _ _).symm ≪≫ whiskerRightIso ι _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm :
          BicatSquare P (s ≫ P) s (𝟙 z))) =
      whiskerLeftIso _ (Φ.mapComp s P) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso ((Φ.mapComp s s).symm ≪≫ Φ.map₂Iso ι ≪≫ Φ.mapId x) _ ≪≫ λ_ _ ≪≫
          (ρ_ _).symm := by
  ext
  simp only [BicatSquare.changeSides, BicatSquare.mapPseudofunctor, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_inv, PrelaxFunctor.map₂Iso_hom,
    id_whiskerRight, Category.id_comp, PrelaxFunctor.map₂_comp]
  simp [map₂_associator_inv, map₂_rightUnitor_inv]

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a Y : M}

/-- An action shifted past the slot, exchanged back. -/
abbrev unshiftSquare (t : tensorObj a Y ⟶ Y) :
    BicatSquare (tensorHom (𝟙 a) t) (Forest.shift t) (swapHead a a Y) (𝟙 (tensorObj a Y)) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (swapHeadInvolution a a Y) _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm

variable {q t t' : tensorObj a Y ⟶ Y}

/-- A flipped exchange read backwards is the exchange behind the exchange of the factors. -/
theorem flip_symm (e : Carries (Forest.shift t) t q) :
    (Iso.symm e.flip : BicatSquare (tensorHom (𝟙 a) t) t (Forest.shift q) q) =
      BicatSquare.changeSides (Iso.refl _) (λ_ q) (BicatSquare.comp (unshiftSquare t) e) := by
  ext
  simp only [Carries.flip, unshiftSquare, BicatSquare.changeSides, BicatSquare.comp, Iso.trans_hom,
    Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_inv]
  bicategory

/-- Two flipped exchanges cancel the exchanges past a pair. -/
theorem actsBehind_cancel (t t' : tensorObj a Y ⟶ Y) :
    BicatSquare.paste
        (BicatSquare.comp
          (Iso.symm (swapHeadNat (𝟙 a) (𝟙 a) t') :
            BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 a) t'))
              (tensorHom (𝟙 a) (tensorHom (𝟙 a) t'))
              (swapHead a a (tensorObj a Y)) (swapHead a a Y))
          (BicatSquare.changeSides (Iso.refl _) (tensorId a (tensorObj a Y))
            (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (unshiftSquare t'))))
        (BicatSquare.changeSides (whiskerLeftIso _ (Iso.refl _) ≪≫ ρ_ _).symm (Iso.refl _)
          (unshiftSquare t)) =
      BicatSquare.changeEnds (compTensorLeft a _ _).symm (Iso.refl _)
        (whiskerLeftIso (swapPair a a a Y) (actsBehind t t').symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso
            (SymmetricMonoidalBicategoryData.swapPairInverse a a a Y).unit.symm _ ≪≫
          λ_ _ ≪≫ (ρ_ _).symm :
            BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 a) t' ≫ t))
              (tensorHom (𝟙 a) (Forest.shift t') ≫ Forest.shift t) (swapPair a a a Y)
              (𝟙 (tensorObj a Y))) := by
  have hI := swapHeadInvolution_natural (𝟙 a) (𝟙 a) t'
  have hT : BicatSquare.changeSides (Iso.refl _) (tensorId a (tensorObj a Y))
      (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (unshiftSquare t')) =
      whiskerLeftIso _ (compTensorLeft a _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (cancelTensorLeft a (swapHeadInvolution a a Y)) _ ≪≫ λ_ _ ≪≫
          (ρ_ _).symm := by
    rw [tensor_id_eq_leftTensoring, cancelTensorLeft_eq,
      SymmetricMonoidalHomomorphism.compTensorLeft_eq, ← leftTensoring_mapId]
    exact mapPseudofunctor_unshift (SymmetricMonoidalHomomorphism.leftTensoring a)
      (swapHeadInvolution a a Y) (tensorHom (𝟙 a) t')
  rw [hT]
  simp only [actsBehind, unshiftSquare, BicatSquare.IsCompatible, cancelTensorLeft] at hI ⊢
  generalize swapHeadInvolution a a (tensorObj a Y) = I', swapHeadInvolution a a Y = I,
    swapHeadNat (𝟙 a) (𝟙 a) t' = S, compTensorLeft a (tensorHom (𝟙 a) t') t = C₂,
    compTensorLeft a (swapHead a a Y) (tensorHom (𝟙 a) t') = C₁,
    compTensorLeft a (swapHead a a Y) (swapHead a a Y) = Cs,
    tensorId a (tensorObj a (tensorObj a Y)) = τ at hI ⊢
  rw [show tensorIso (Iso.refl (𝟙 a)) I.symm = (tensorIso (Iso.refl (𝟙 a)) I).symm from
    Iso.ext rfl]
  generalize tensorIso (Iso.refl (𝟙 a)) I = J
  ext
  simp only [BicatSquare.changeSides, BicatSquare.changeEnds, BicatSquare.comp, BicatSquare.paste,
    BicatSquare.id, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv]
    at hI ⊢
  let σ' := swapHead a a (tensorObj a Y)
  let σ := swapHead a a Y
  let σ₁ := tensorHom (𝟙 a) σ
  let F := tensorHom (𝟙 a) (tensorHom (𝟙 a) t')
  let T := tensorHom (𝟙 a) t
  have hI' : 𝟙 (σ' ≫ F ≫ σ) ⊗≫ S.inv ▷ σ ⊗≫ F ◁ I.hom ⊗≫ 𝟙 F =
      𝟙 (σ' ≫ F ≫ σ) ⊗≫ σ' ◁ S.hom ⊗≫ I'.hom ▷ F ⊗≫ 𝟙 F := by
    calc
      _ = 𝟙 (σ' ≫ F ≫ σ) ⊗≫ S.inv ▷ σ ⊗≫
            (F ◁ I.hom ≫ (ρ_ F).hom ≫ (λ_ F).inv) ⊗≫ 𝟙 F := by
        dsimp [σ', σ, F]; bicategory
      _ = 𝟙 (σ' ≫ F ≫ σ) ⊗≫ (S.inv ≫ S.hom) ▷ σ ⊗≫ σ' ◁ S.hom ⊗≫ I'.hom ▷ F ⊗≫ 𝟙 F := by
        rw [hI]; dsimp [σ', σ, F]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; dsimp [σ', σ, F]; bicategory
  calc
    _ = 𝟙 _ ⊗≫ σ' ◁ σ₁ ◁ C₁.inv ▷ σ ▷ T ⊗≫
          σ' ◁ (Cs.hom ≫ J.hom ≫ τ.hom) ▷ (F ≫ σ ≫ T) ⊗≫
          (𝟙 (σ' ≫ F ≫ σ) ⊗≫ S.inv ▷ σ ⊗≫ F ◁ I.hom ⊗≫ 𝟙 F) ▷ T ⊗≫ 𝟙 _ := by
      dsimp [σ', σ, σ₁, F, T]; bicategory
    _ = 𝟙 _ ⊗≫ σ' ◁ σ₁ ◁ C₁.inv ▷ σ ▷ T ⊗≫
          σ' ◁ ((Cs.hom ≫ J.hom ≫ τ.hom) ▷ (F ≫ σ) ≫ 𝟙 _ ◁ S.hom) ▷ T ⊗≫
          I'.hom ▷ (F ≫ T) ⊗≫ 𝟙 _ := by
      rw [hI']; dsimp [σ', σ, σ₁, F, T]; bicategory
    _ = 𝟙 _ ⊗≫ σ' ◁ σ₁ ◁ C₁.inv ▷ σ ▷ T ⊗≫ σ' ◁ (σ₁ ≫ σ₁) ◁ S.hom ▷ T ⊗≫
          σ' ◁ (Cs.hom ≫ J.hom ≫ τ.hom) ▷ σ' ▷ (F ≫ T) ⊗≫
          I'.hom ▷ (F ≫ T) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; dsimp [σ', σ, σ₁, F, T]; bicategory
    _ = 𝟙 _ ⊗≫ σ' ◁ σ₁ ◁ C₁.inv ▷ σ ▷ T ⊗≫ σ' ◁ (σ₁ ≫ σ₁) ◁ S.hom ▷ T ⊗≫
          ((σ' ≫ σ₁ ≫ σ₁ ≫ σ') ◁ C₂.hom ≫
            ((σ' ◁ ((α_ σ₁ σ₁ σ').inv ≫ (Cs.hom ≫ J.hom ≫ τ.hom) ▷ σ' ≫ (λ_ σ').hom)) ≫
              I'.hom) ▷ tensorHom (𝟙 a) (tensorHom (𝟙 a) t' ≫ t)) ⊗≫
          C₂.inv ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      calc
        _ = 𝟙 _ ⊗≫ σ' ◁ σ₁ ◁ C₁.inv ▷ σ ▷ T ⊗≫ σ' ◁ (σ₁ ≫ σ₁) ◁ S.hom ▷ T ⊗≫
              σ' ◁ (Cs.hom ≫ J.hom ≫ τ.hom) ▷ σ' ▷ (F ≫ T) ⊗≫
              I'.hom ▷ (F ≫ T) ⊗≫ (C₂.hom ≫ C₂.inv) ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id]; dsimp [σ', σ, σ₁, F, T]; bicategory
        _ = _ := by dsimp [σ', σ, σ₁, F, T]; bicategory
    _ = _ := by dsimp [σ', σ, σ₁, F, T]; bicategory

/-- A flipped exchange behind the slot, read backwards, through the exchange. -/
theorem flip_shift_symm (e' : Carries (Forest.shift t') t' q) :
    (Iso.symm e'.flip.shift :
      BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 a) t')) (tensorHom (𝟙 a) t')
        (Forest.shift (Forest.shift q)) (Forest.shift q)) =
      BicatSquare.changeSides (shiftTwice q)
        (whiskerRightIso (whiskerLeftIso _ (Iso.refl _) ≪≫ ρ_ (swapHead a a Y)) _)
        (BicatSquare.comp
          (BicatSquare.comp
            (Iso.symm (swapHeadNat (𝟙 a) (𝟙 a) t') :
              BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 a) t'))
                (tensorHom (𝟙 a) (tensorHom (𝟙 a) t'))
                (swapHead a a (tensorObj a Y)) (swapHead a a Y))
            (BicatSquare.changeSides (Iso.refl _) (tensorId a (tensorObj a Y))
              (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (unshiftSquare t'))))
          (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e')) := by
  have hl : compTensorLeft a (𝟙 (tensorObj a Y)) q ≪≫ tensorIso (Iso.refl (𝟙 a)) (λ_ q) =
      whiskerRightIso (tensorId a (tensorObj a Y)) _ ≪≫ λ_ _ := by
    ext
    simp only [Iso.trans_hom, whiskerRightIso_hom]
    rw [← compTensorLeft_id_comp a q, hom_inv_whiskerRight_assoc]
    rfl
  have hi : Iso.symm (BicatSquare.id (𝟙 a)) = BicatSquare.id (𝟙 a) := by
    ext
    simp [unitors_equal]
  rw [Carries.shift, BicatSquare.paste_symm, BicatSquare.tensor_symm, hi, flip_symm]
  conv_lhs => rw [id_eq_changeSides a, BicatSquare.tensor_changeSides, BicatSquare.tensor_comp,
    BicatSquare.changeSides_changeSides]
  rw [BicatSquare.comp_changeSides_right, BicatSquare.comp_changeSides_right,
    BicatSquare.comp_changeSides_left, BicatSquare.changeSides_changeSides,
    ← (BicatSquare.isNatural_comp_assoc _ _ _).changeSides_eq,
    BicatSquare.changeSides_changeSides]
  have hl' : tensorComp (𝟙 a) (𝟙 (tensorObj a Y)) (𝟙 a) q ≪≫ tensorIso (λ_ (𝟙 a)) (λ_ q) =
      whiskerRightIso (tensorId a (tensorObj a Y)) _ ≪≫ λ_ _ := by
    rw [← hl, compTensorLeft, Iso.trans_assoc, tensorIso_trans_tensorIso, Iso.trans_refl,
      Iso.refl_trans]
  congr 1
  · simp only [shiftTwice, compTensorLeft]
    generalize tensorComp (𝟙 a) (swapHead a a Y) (𝟙 a) (tensorHom (𝟙 a) q) ≪≫
      tensorIso (λ_ (𝟙 a)) (Iso.refl _) = C
    ext
    dsimp [whiskerLeftIso, whiskerRightIso]
    bicategory
  · rw [hl']
    ext
    dsimp [whiskerLeftIso, whiskerRightIso]
    bicategory

/-- Two flipped exchanges read backwards undo the exchanges past a pair. -/
theorem flips_symm (e : Carries (Forest.shift t) t q) (e' : Carries (Forest.shift t') t' q) :
    (Iso.symm (e'.flip.shift.comp e.flip) :
      BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 a) t' ≫ t)) (tensorHom (𝟙 a) t' ≫ t)
        (Forest.shift (Forest.shift q)) q) =
      BicatSquare.changeSides (shiftTwice q) (λ_ q)
        (BicatSquare.comp
          (whiskerLeftIso (swapPair a a a Y) (actsBehind t t').symm ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso
              (SymmetricMonoidalBicategoryData.swapPairInverse a a a Y).unit.symm _ ≪≫
            λ_ _ ≪≫ (ρ_ _).symm :
              BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 a) t' ≫ t))
                (tensorHom (𝟙 a) (Forest.shift t') ≫ Forest.shift t) (swapPair a a a Y)
                (𝟙 (tensorObj a Y)))
          (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e') e)) := by
  have hc := actsBehind_cancel t t'
  have h1 : (Iso.symm e.flip : BicatSquare (tensorHom (𝟙 a) t) t (Forest.shift q) q) =
      BicatSquare.changeSides
        (whiskerRightIso (whiskerLeftIso _ (Iso.refl _) ≪≫ ρ_ (swapHead a a Y)) _) (λ_ q)
        (BicatSquare.comp
          (BicatSquare.changeSides (whiskerLeftIso _ (Iso.refl _) ≪≫ ρ_ _).symm (Iso.refl _)
            (unshiftSquare t)) e) := by
    rw [flip_symm, BicatSquare.comp_changeSides_left, BicatSquare.changeSides_changeSides]
    congr 1 <;> · ext; simp
  have hR : IsCompatible
      (Iso.symm (e'.flip.shift.comp e.flip) :
        BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 a) t' ≫ t)) (tensorHom (𝟙 a) t' ≫ t)
          (Forest.shift (Forest.shift q)) q)
      (BicatSquare.paste
        (Iso.symm e'.flip.shift :
          BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 a) t')) (tensorHom (𝟙 a) t')
            (Forest.shift (Forest.shift q)) (Forest.shift q))
        (Iso.symm e.flip : BicatSquare (tensorHom (𝟙 a) t) t (Forest.shift q) q))
      (compTensorLeft a _ _).symm (Iso.refl _).symm := by
    rw [← BicatSquare.comp_symm]
    exact BicatSquare.isCompatible_symm_changeSides _ _ _
  rw [flip_shift_symm, h1, BicatSquare.paste_changeSides, BicatSquare.comp_paste, hc] at hR
  have hA := (BicatSquare.isCompatible_changeEnds (compTensorLeft a _ _).symm
    (Iso.refl _) (whiskerLeftIso (swapPair a a a Y) (actsBehind t t').symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (SymmetricMonoidalBicategoryData.swapPairInverse a a a Y).unit.symm _ ≪≫
      λ_ _ ≪≫ (ρ_ _).symm :
        BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 a) t' ≫ t))
          (tensorHom (𝟙 a) (Forest.shift t') ≫ Forest.shift t) (swapPair a a a Y)
          (𝟙 (tensorObj a Y)))).comp
    (BicatSquare.isCompatible_refl
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e') e))
  have h := hR.trans (hA.changeSides (shiftTwice q) (λ_ q)).symm
  simp only [BicatSquare.IsCompatible] at h
  ext
  simpa using h.symm

/-- **An action past a pair of actions which carry each other**, read from the pair, is the square
of the pair along the action. -/
theorem isCompatible_pairRunSquare_flip (k : unit ⟶ tensorObj a a)
    (e : Carries (Forest.shift t) t q) (e' : Carries (Forest.shift t') t' q) :
    BicatSquare.IsCompatible
      (Iso.symm ((pairShiftCarries k q).comp (e'.flip.shift.comp e.flip)) :
        BicatSquare (tensorHom (𝟙 a) (pairRun k t t')) (pairRun k t t') q q)
      (pairRunSquare k e e')
      (pairBehindShift k t t') (Iso.refl _) := by
  have hG : IsCompatible
      (Iso.symm ((pairShiftCarries k q).comp (e'.flip.shift.comp e.flip)) :
        BicatSquare (tensorHom (𝟙 a) (pairRun k t t')) (pairRun k t t') q q)
      (BicatSquare.paste
        (Iso.symm (pairShiftCarries k q) :
          BicatSquare (tensorHom (𝟙 a) (coevHead k Y)) (coevHead k Y) q
            (Forest.shift (Forest.shift q)))
        (Iso.symm (e'.flip.shift.comp e.flip) :
          BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 a) t' ≫ t)) (tensorHom (𝟙 a) t' ≫ t)
            (Forest.shift (Forest.shift q)) q))
      (compTensorLeft a _ _).symm (Iso.refl _).symm := by
    rw [← BicatSquare.comp_symm]
    exact BicatSquare.isCompatible_symm_changeSides _ _ _
  have hP : (Iso.symm (pairShiftCarries k q) :
        BicatSquare (tensorHom (𝟙 a) (coevHead k Y)) (coevHead k Y) q
          (Forest.shift (Forest.shift q))) =
      BicatSquare.changeSides (Iso.refl _) (shiftTwice q)
        (coevHeadNat k q ≪≫ whiskerRightIso (coevHeadSlide k a Y).symm _ ≪≫ α_ _ _ _) := by
    ext
    simp [pairShiftCarries]
  rw [flips_symm, hP, BicatSquare.paste_changeSides,
    ← BicatSquare.paste_changeSides (Iso.refl _) (Iso.refl _), BicatSquare.changeSides_refl] at hG
  convert hG.trans (isCompatible_insert_cancel (coevHeadNat k q) (coevHeadSlide k a Y)
    (SymmetricMonoidalBicategoryData.swapPairInverse a a a Y).unit (actsBehind t t')
    (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e') e)) using 1
  · ext
    simp [pairBehindShift, coevBehind]
  · ext
    simp

end BordismPresentation.Push.Forest
