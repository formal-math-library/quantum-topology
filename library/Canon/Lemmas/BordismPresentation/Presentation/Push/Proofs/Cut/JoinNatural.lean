/-
Joins commute with the moves of the other colours.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Cut.Join
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.PairNaturality
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PassNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.SplitNatural

/-!
# Joins are natural

A join commutes with a map of the other colours by the square of the pants, and the splitting
which undoes it is natural in what follows.  So a splitting and then a move is the move behind and
then the splitting.

## Main results

* `Push.TailMove.join_inv`: the splitting as the cell of the head.
* `Push.hasJoinSquares`.
-/

universe w v u₁

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (tensorHom tensorHom₂ tensorIso tensorId)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Cells

variable {B : Type*} [Bicategory B] {A₀ Y₀ Y₁ Y₂ Z₀ Z₁ Z₂ I : B} {g₀ : Y₀ ⟶ Z₀} {g₁ : Y₁ ⟶ Z₁}
  {g₂ : Y₂ ⟶ Z₂}

/-- Cups carried past a join of two colours, given the cube of the left unit. -/
theorem join_cups_eq {U₁ : Y₀ ⟶ Y₁} {U₂ : Y₁ ⟶ Y₂} {P : Y₂ ⟶ Y₁} {U₁' : Z₀ ⟶ Z₁}
    {U₂' : Z₁ ⟶ Z₂} {P' : Z₂ ⟶ Z₁} {O : A₀ ⟶ Y₀} {O' : A₀ ⟶ Z₀} (h : O ≫ g₀ ≅ O')
    (s₁ : BicatSquare U₁ U₁' g₀ g₁) (s₂ : BicatSquare U₂ U₂' g₁ g₂) (p : BicatSquare P P' g₂ g₁)
    (l : U₂ ≫ P ≅ 𝟙 Y₁) (l' : U₂' ≫ P' ≅ 𝟙 Z₁)
    (hl : BicatSquare.IsCompatible (BicatSquare.paste s₂ p) (BicatSquare.id g₁) l l') :
    (α_ _ _ _).symm ≪≫ whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso (O ≫ U₁) l ≪≫ ρ_ _) g₁ ≪≫
        (α_ _ _ _ ≪≫ whiskerLeftIso O s₁.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso h U₁') =
      whiskerLeftIso ((O ≫ U₁) ≫ U₂) p.symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso (O ≫ U₁) s₂.symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso O s₁.symm ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso h U₁') U₂') P' ≪≫
          (α_ _ _ _ ≪≫ whiskerLeftIso (O' ≫ U₁') l' ≪≫ ρ_ _) := by
  simp only [BicatSquare.IsCompatible, BicatSquare.paste, BicatSquare.id, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at hl
  have hl' : U₂ ◁ p.inv ⊗≫ s₂.inv ▷ P' ⊗≫ g₁ ◁ l'.hom ≫ (ρ_ g₁).hom =
      𝟙 (U₂ ≫ P ≫ g₁) ⊗≫ l.hom ▷ g₁ ≫ (λ_ g₁).hom := by
    calc
      _ = 𝟙 _ ⊗≫ U₂ ◁ p.inv ⊗≫ s₂.inv ▷ P' ⊗≫
            (g₁ ◁ l'.hom ≫ (ρ_ g₁).hom ≫ (λ_ g₁).inv) ≫ (λ_ g₁).hom := by bicategory
      _ = 𝟙 _ ⊗≫ U₂ ◁ p.inv ⊗≫ (s₂.inv ≫ s₂.hom) ▷ P' ⊗≫ U₂ ◁ p.hom ⊗≫ l.hom ▷ g₁ ⊗≫
            𝟙 g₁ := by
        rw [hl]; bicategory
      _ = 𝟙 _ ⊗≫ U₂ ◁ (p.inv ≫ p.hom) ⊗≫ l.hom ▷ g₁ ⊗≫ 𝟙 g₁ := by
        rw [Iso.inv_hom_id]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (O ≫ U₁) ◁ U₂ ◁ p.inv ⊗≫ (O ≫ U₁) ◁ s₂.inv ▷ P' ⊗≫
          ((O ◁ s₁.inv ⊗≫ h.hom ▷ U₁') ▷ (U₂' ≫ P') ≫ (O' ≫ U₁') ◁ l'.hom) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (O ≫ U₁) ◁ (U₂ ◁ p.inv ⊗≫ s₂.inv ▷ P' ⊗≫ g₁ ◁ l'.hom ≫ (ρ_ g₁).hom) ⊗≫
          O ◁ s₁.inv ⊗≫ h.hom ▷ U₁' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [hl']; bicategory

/-- A natural split carries a cell forward to one behind the pants. -/
theorem split_mate_eq {C : Y₁ ⟶ Y₀} {C' : Z₁ ⟶ Z₀} {D : Y₂ ⟶ Y₁} {D' : Z₂ ⟶ Z₁} {P : Y₂ ⟶ Y₁}
    {P' : Z₂ ⟶ Z₁} {κ : P ≫ C ⟶ D ≫ C} {κ' : P' ≫ C' ⟶ D' ≫ C'} {t : Y₀ ⟶ I} {t' : Z₀ ⟶ I}
    {s₁ : Y₁ ⟶ I} {s₁' : Z₁ ⟶ I} {s₂ : Y₂ ⟶ I} {s₂' : Z₂ ⟶ I} (p : BicatSquare P P' g₂ g₁)
    (d : BicatSquare D D' g₂ g₁) (c : BicatSquare C C' g₁ g₀)
    (hκ : g₂ ◁ κ' ≫ (BicatSquare.paste d c).hom = (BicatSquare.paste p c).hom ≫ κ ▷ g₀)
    (j : s₁ ≅ C ≫ t) (j' : s₁' ≅ C' ≫ t') (k : s₂ ≅ D ≫ s₁) (k' : s₂' ≅ D' ≫ s₁')
    (f : t ⟶ g₀ ≫ t') :
    (P ◁ j.hom ≫ (α_ _ _ _).inv ≫ κ ▷ t ≫ (α_ _ _ _).hom ≫ D ◁ j.inv ≫ k.inv) ≫
        (k.hom ≫ passForward d (j.hom ≫ passForward c f ≫ g₁ ◁ j'.inv) ≫ g₂ ◁ k'.inv) =
      P ◁ (j.hom ≫ passForward c f ≫ g₁ ◁ j'.inv) ≫ (α_ _ _ _).inv ≫ p.inv ▷ s₁' ≫
        (α_ _ _ _).hom ≫
          g₂ ◁ (P' ◁ j'.hom ≫ (α_ _ _ _).inv ≫ κ' ▷ t' ≫ (α_ _ _ _).hom ≫ D' ◁ j'.inv ≫
            k'.inv) := by
  simp only [BicatSquare.paste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom] at hκ
  have hκ' : κ ▷ g₀ ⊗≫ D ◁ c.inv ⊗≫ d.inv ▷ C' ≫ (α_ _ _ _).hom =
      𝟙 ((P ≫ C) ≫ g₀) ⊗≫ P ◁ c.inv ⊗≫ p.inv ▷ C' ⊗≫ g₂ ◁ κ' := by
    symm
    calc
      _ = 𝟙 ((P ≫ C) ≫ g₀) ⊗≫ P ◁ c.inv ⊗≫ p.inv ▷ C' ⊗≫
            g₂ ◁ κ' ⊗≫ d.hom ▷ C' ⊗≫ D ◁ (c.hom ≫ c.inv) ⊗≫ d.inv ▷ C' ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]
        calc
          _ = 𝟙 ((P ≫ C) ≫ g₀) ⊗≫ P ◁ c.inv ⊗≫ p.inv ▷ C' ⊗≫
                g₂ ◁ κ' ⊗≫ (d.hom ≫ d.inv) ▷ C' ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
          _ = _ := by bicategory
      _ = 𝟙 ((P ≫ C) ≫ g₀) ⊗≫ P ◁ c.inv ⊗≫ p.inv ▷ C' ⊗≫
            (g₂ ◁ κ' ≫ (α_ _ _ _).inv ≫ d.hom ▷ C' ≫ (α_ _ _ _).hom ≫ D ◁ c.hom ≫
              (α_ _ _ _).inv) ⊗≫ D ◁ c.inv ⊗≫ d.inv ▷ C' ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 ((P ≫ C) ≫ g₀) ⊗≫ P ◁ c.inv ⊗≫ (p.inv ≫ p.hom) ▷ C' ⊗≫ P ◁ c.hom ⊗≫
            κ ▷ g₀ ⊗≫ D ◁ c.inv ⊗≫ d.inv ▷ C' ⊗≫ 𝟙 _ := by
        rw [hκ]; bicategory
      _ = 𝟙 ((P ≫ C) ≫ g₀) ⊗≫ P ◁ (c.inv ≫ c.hom) ⊗≫
            κ ▷ g₀ ⊗≫ D ◁ c.inv ⊗≫ d.inv ▷ C' ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  simp only [passForward]
  calc
    _ = 𝟙 _ ⊗≫ P ◁ j.hom ⊗≫ κ ▷ t ⊗≫ D ◁ j.inv ⊗≫ (k.inv ≫ k.hom) ⊗≫ D ◁ j.hom ⊗≫
          (D ≫ C) ◁ f ⊗≫ D ◁ c.inv ▷ t' ⊗≫ ((D ≫ g₁) ◁ j'.inv ≫ d.inv ▷ s₁') ⊗≫
            g₂ ◁ k'.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ P ◁ j.hom ⊗≫ κ ▷ t ⊗≫ D ◁ (j.inv ≫ j.hom) ⊗≫
          (D ≫ C) ◁ f ⊗≫ D ◁ c.inv ▷ t' ⊗≫ d.inv ▷ (C' ≫ t') ⊗≫ g₂ ◁ D' ◁ j'.inv ⊗≫
            g₂ ◁ k'.inv ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ P ◁ j.hom ⊗≫ (κ ▷ t ≫ (D ≫ C) ◁ f) ⊗≫ D ◁ c.inv ▷ t' ⊗≫
          d.inv ▷ (C' ≫ t') ⊗≫ g₂ ◁ D' ◁ j'.inv ⊗≫ g₂ ◁ k'.inv ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ P ◁ j.hom ⊗≫ (P ≫ C) ◁ f ⊗≫
          (κ ▷ g₀ ⊗≫ D ◁ c.inv ⊗≫ d.inv ▷ C' ≫ (α_ _ _ _).hom) ▷ t' ⊗≫
            g₂ ◁ D' ◁ j'.inv ⊗≫ g₂ ◁ k'.inv ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ P ◁ j.hom ⊗≫ (P ≫ C) ◁ f ⊗≫ P ◁ c.inv ▷ t' ⊗≫ p.inv ▷ (C' ≫ t') ⊗≫
          g₂ ◁ κ' ▷ t' ⊗≫ g₂ ◁ D' ◁ j'.inv ⊗≫ g₂ ◁ k'.inv ⊗≫ 𝟙 _ := by
      rw [hκ']; bicategory
    _ = 𝟙 _ ⊗≫ P ◁ j.hom ⊗≫ (P ≫ C) ◁ f ⊗≫ P ◁ c.inv ▷ t' ⊗≫
          ((P ≫ g₁) ◁ (j'.inv ≫ j'.hom) ≫ p.inv ▷ (C' ≫ t')) ⊗≫
            g₂ ◁ κ' ▷ t' ⊗≫ g₂ ◁ D' ◁ j'.inv ⊗≫ g₂ ◁ k'.inv ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ P ◁ j.hom ⊗≫ (P ≫ C) ◁ f ⊗≫ P ◁ c.inv ▷ t' ⊗≫
          ((P ≫ g₁) ◁ j'.inv ≫ p.inv ▷ s₁') ⊗≫ g₂ ◁ P' ◁ j'.hom ⊗≫
            g₂ ◁ κ' ▷ t' ⊗≫ g₂ ◁ D' ◁ j'.inv ⊗≫ g₂ ◁ k'.inv ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, whisker_exchange]; bicategory
    _ = _ := by bicategory

/-- A cell of a split read before and after the identities of the pairs. -/
theorem split_inv_eq {C : Y₁ ⟶ Y₀} {D : Y₂ ⟶ Y₁} {P : Y₂ ⟶ Y₁} {t : Y₀ ⟶ I}
    {κ : P ≫ C ⟶ D ≫ C} {d : P ≫ C ≫ t ⟶ D ≫ C ≫ t}
    (hd : d = (α_ _ _ _).inv ≫ κ ▷ t ≫ (α_ _ _ _).hom) :
    (α_ P (𝟙 Y₁) (C ≫ t)).inv ≫ (ρ_ P ≪≫ (λ_ P).symm).hom ▷ (C ≫ t) ≫
        (α_ (𝟙 Y₂) P _).hom ≫ 𝟙 Y₂ ◁ d =
      P ◁ ((α_ (𝟙 Y₁) C t).symm ≪≫ whiskerRightIso (ρ_ C ≪≫ (λ_ C).symm).symm t ≪≫
          α_ C (𝟙 Y₀) t).hom ≫ (α_ _ _ _).inv ≫ κ ▷ (𝟙 Y₀ ≫ t) ≫ (α_ _ _ _).hom ≫
        D ◁ ((α_ (𝟙 Y₁) C t).symm ≪≫ whiskerRightIso (ρ_ C ≪≫ (λ_ C).symm).symm t ≪≫
          α_ C (𝟙 Y₀) t).inv ≫
        ((α_ (𝟙 Y₂) D (C ≫ t)).symm ≪≫ whiskerRightIso (ρ_ D ≪≫ (λ_ D).symm).symm _ ≪≫
          α_ D (𝟙 Y₁) (C ≫ t)).inv := by
  subst hd
  dsimp [whiskerRightIso]
  bicategory

end Cells

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) {q : ℕ}

/-- The splitting is the cell `μ†` of the older slot behind the tail. -/
theorem TailMove.join_inv :
    (TailMove.join D q []).inv =
      Forest.pantsHead D.mul (Forest.slots D.obj q) ◁ (tailBehind D []).hom ≫ (α_ _ _ _).inv ≫
        Forest.joinSplit D.rightUnit D.muDagger (Forest.slots D.obj q) ▷ tail D [] ≫
          (α_ _ _ _).hom ≫
            Forest.capHead D.counit (Forest.slots D.obj (q + 1)) ◁ (tailBehind D []).inv ≫
              (tailBehind D (q := q + 1) []).inv := by
  have ht : tensorHom₂ (𝟙 (𝟙 D.obj))
        (Forest.capSplit (i := D.unit) (e := D.counit) D.muDagger (Forest.slots D.obj q)) =
      tensorHom₂ (𝟙 (𝟙 D.obj)) (tensorId D.obj (Forest.slots D.obj q)).inv ≫
        tensorHom₂ (𝟙 (𝟙 D.obj)) (tensorHom₂ D.muDagger (𝟙 _)) ≫
          tensorHom₂ (𝟙 (𝟙 D.obj))
            (Forest.capCup D.unit D.counit (Forest.slots D.obj q)).inv := by
    simp only [Forest.capSplit, ← Canon.HomFunctor.tensorHom₂_comp, Category.comp_id]
  refine Eq.trans ?_ (split_inv_eq (Y₀ := Forest.slots D.obj q) rfl)
  refine congrArg (fun x => (α_ _ _ _).inv ≫ _ ≫ (α_ _ _ _).hom ≫ pairsRun D _ ◁ x) ?_
  simp only [joinUnit, Forest.joinPadded, Forest.joinSplit, Forest.splitCell, Forest.splitBehind,
    ht, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv]
  bicategory

/-- **Joins are natural.** -/
theorem hasJoinSquares : HasJoinSquares D := by
  intro q r U hU
  obtain ⟨F, cups, src, tgt, f, g⟩ := U
  obtain rfl : src = [] := hU.source_eq
  obtain rfl : tgt = [] := hU.target_eq
  refine ⟨{
    source := rfl
    right := rfl
    down := rfl
    target := rfl
    iso := (Forest.pantsHeadNat D.mul F.hom).symm
    colours := fun c => by cases c using Fin.cases <;> rfl
    respects := fun c => ?_
    cups := ?_ }, ?_⟩
  · induction c using Fin.cases with
    | zero =>
      exact (Forest.respects_of_isCompatible
        (Forest.pantsAssoc_natural D.mul D.assoc F.hom)).symm
    | succ c =>
      induction c using Fin.cases with
      | zero =>
        exact (Forest.respects_of_isCompatible (Forest.isCompatible_passSelf D.braid D.assoc
            (q := q + 1) (q' := r + 1) (c := 0) (c' := 0) (Forest.pantsHeadNat D.mul F.hom)
            (Forest.pantsAssoc_natural D.mul D.assoc F.hom))).symm
      | succ c => exact (Forest.respects_pantsHeadNat D.mul F.hom (F.carries c)).symm
  · exact join_cups_eq cups (Forest.cupHeadNat D.unit F.hom)
      (Forest.cupHeadNat D.unit (tensorHom (𝟙 D.obj) F.hom)) (Forest.pantsHeadNat D.mul F.hom)
      (Forest.pantsLeftUnit D.leftUnit _) (Forest.pantsLeftUnit D.leftUnit _)
      (Forest.pantsLeftUnit_natural F.hom D.leftUnit)
  · let U₀ : TailMove D q r := ⟨F, cups, [], [], f, g⟩
    have eU : U₀.homAt rfl rfl = f := TailMove.homAt_rfl U₀
    have eV := TailMove.homAt_behind U₀ rfl rfl
    have eVV := TailMove.homAt_behind U₀.behind rfl rfl
    have eW : (TailMove.join D r []).invAt rfl rfl = (TailMove.join D r []).inv :=
      TailMove.invAt_rfl _
    have k := split_mate_eq (Forest.pantsHeadNat D.mul F.hom)
      (Forest.capHeadNat D.counit (tensorHom (𝟙 D.obj) F.hom))
      (Forest.capHeadNat D.counit F.hom)
      (Forest.joinSplit_natural D.rightUnit D.muDagger F.hom)
      (tailBehind D (q := q) []) (tailBehind D (q := r) [])
      (tailBehind D (q := q + 1) []) (tailBehind D (q := r + 1) []) f
    have eV' := eV.trans (congrArg (fun x => (tailBehind D (q := q) []).hom ≫
      passForward (Forest.capHeadNat D.counit F.hom) x ≫
        tensorHom (𝟙 D.obj) F.hom ◁ (tailBehind D (q := r) []).inv) eU)
    simp only [MoveSquare.IsMate]
    refine (congrArg₂ (· ≫ ·) (TailMove.join_inv D)
      (eVV.trans (congrArg (fun x => (tailBehind D (q := q + 1) []).hom ≫
        passForward (Forest.capHeadNat D.counit (tensorHom (𝟙 D.obj) F.hom)) x ≫
          tensorHom (𝟙 D.obj) (tensorHom (𝟙 D.obj) F.hom) ◁
            (tailBehind D (q := r + 1) []).inv) eV'))).trans (k.trans ?_)
    exact (congrArg₂
      (fun x y => Forest.pantsHead D.mul (Forest.slots D.obj q) ◁ x ≫ (α_ _ _ _).inv ≫
        (Forest.pantsHeadNat D.mul F.hom).inv ▷ _ ≫ (α_ _ _ _).hom ≫
          tensorHom (𝟙 D.obj) (tensorHom (𝟙 D.obj) F.hom) ◁ y)
      eV' (eW.trans (TailMove.join_inv D))).symm

end BordismPresentation.Push
