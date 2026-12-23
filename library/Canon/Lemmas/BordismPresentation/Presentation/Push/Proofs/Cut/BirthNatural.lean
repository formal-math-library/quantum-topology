/-
Births commute with the moves of colours.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Cut.Birth
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.ClosedNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CupNatural

/-!
# Births are natural

A cup followed by a cap dies by `ν†` naturally in what follows, so a death and then a move is the
move behind the dying colour and then the death.

## Main results

* `Push.TailMove.birth_inv`: the death as the cell of the head.
* `Push.hasBirthSquares`.
-/

universe w v u₁

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (tensorHom)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Cells

variable {B : Type*} [Bicategory B] {Q R Q₁ R₁ Z : B} {x : Q ⟶ Q₁} {y : Q₁ ⟶ Q} {d : Q ⟶ Z}

/-- A cell of a 1-cell followed by another, read before and after the identities of the pairs. -/
theorem dying_inv_eq (e : x ≫ y ⟶ 𝟙 Q) :
    (α_ x (𝟙 Q₁) (y ≫ d)).inv ≫ (ρ_ x ≪≫ (λ_ x).symm).hom ▷ (y ≫ d) ≫ (α_ (𝟙 Q) x _).hom ≫
        𝟙 Q ◁ ((α_ x y d).inv ≫ e ▷ d ≫ (λ_ d).hom) =
      x ◁ ((α_ (𝟙 Q₁) y d).symm ≪≫ whiskerRightIso (ρ_ y ≪≫ (λ_ y).symm).symm d ≪≫
          α_ y (𝟙 Q) d).hom ≫ (α_ _ _ _).inv ≫ e ▷ (𝟙 Q ≫ d) ≫ (λ_ _).hom := by
  dsimp [whiskerRightIso]
  bicategory

variable {F : Q ⟶ R} {F₁ : Q₁ ⟶ R₁} {x' : R ⟶ R₁} {y' : R₁ ⟶ R} {a : BicatSquare x x' F F₁}
  {c : BicatSquare y y' F₁ F} {tq : Q ⟶ Z} {tr : R ⟶ Z} {sq : Q₁ ⟶ Z} {sr : R₁ ⟶ Z}

/-- Cells natural past two squares carry a cell forward to one behind the two. -/
theorem dying_mate_eq {e : x ≫ y ⟶ 𝟙 Q} {e' : x' ≫ y' ⟶ 𝟙 R}
    (he : F ◁ e' ≫ (BicatSquare.id F).hom = (BicatSquare.paste a c).hom ≫ e ▷ F)
    (i : sq ≅ y ≫ tq) (i' : sr ≅ y' ≫ tr) (f : tq ⟶ F ≫ tr) :
    (x ◁ i.hom ≫ (α_ _ _ _).inv ≫ e ▷ tq ≫ (λ_ _).hom) ≫ f =
      x ◁ (i.hom ≫ passForward c f ≫ F₁ ◁ i'.inv) ≫ (α_ _ _ _).inv ≫ a.inv ▷ sr ≫
        (α_ _ _ _).hom ≫ F ◁ (x' ◁ i'.hom ≫ (α_ _ _ _).inv ≫ e' ▷ tr ≫ (λ_ _).hom) := by
  have h : (BicatSquare.paste a c).inv ≫ F ◁ e' = e ▷ F ≫ (BicatSquare.id F).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← he]
    simp
  have h' : x ◁ c.inv ⊗≫ a.inv ▷ y' ⊗≫ F ◁ e' = 𝟙 _ ⊗≫ e ▷ F ⊗≫ 𝟙 _ := by
    calc
      _ = 𝟙 _ ⊗≫ (BicatSquare.paste a c).inv ≫ F ◁ e' := by
        simp only [BicatSquare.paste, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
          whiskerRightIso_inv]
        bicategory
      _ = _ := by
        rw [h]
        simp only [BicatSquare.id, Iso.trans_inv, Iso.symm_inv]
        bicategory
  simp only [passForward]
  calc
    _ = 𝟙 _ ⊗≫ x ◁ i.hom ⊗≫ (e ▷ tq ≫ 𝟙 Q ◁ f) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ x ◁ i.hom ⊗≫ (x ≫ y) ◁ f ⊗≫ e ▷ F ▷ tr ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ x ◁ i.hom ⊗≫ (x ≫ y) ◁ f ⊗≫
          (x ◁ c.inv ⊗≫ a.inv ▷ y' ⊗≫ F ◁ e') ▷ tr ⊗≫ 𝟙 _ := by
      rw [h']; bicategory
    _ = 𝟙 _ ⊗≫ x ◁ i.hom ⊗≫ (x ≫ y) ◁ f ⊗≫ x ◁ c.inv ▷ tr ⊗≫
          (a.inv ▷ (y' ≫ tr) ≫ (F ≫ x') ◁ (i'.inv ≫ i'.hom)) ⊗≫ F ◁ e' ▷ tr ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by
      rw [whiskerLeft_comp, ← whisker_exchange_assoc]
      bicategory

end Cells

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) {q : ℕ}

/-- The death is the cell `ν†` at the head behind the tail. -/
theorem TailMove.birth_inv :
    (TailMove.birth D q []).inv =
      Forest.cupHead D.unit (Forest.slots D.obj q) ◁ (tailBehind D []).hom ≫ (α_ _ _ _).inv ≫
        Forest.dyingCell D.nuDagger (Forest.slots D.obj q) ▷ tail D [] ≫ (λ_ _).hom := by
  refine Eq.trans ?_ (dying_inv_eq (Forest.dyingCell D.nuDagger (Forest.slots D.obj q)))
  simp only [Forest.dyingCell, comp_whiskerRight, Category.assoc]
  rfl

/-- **Births are natural.** -/
theorem hasBirthSquares : HasBirthSquares D := by
  intro q r U hU
  obtain ⟨F, cups, src, tgt, f, g⟩ := U
  obtain rfl : src = [] := hU.source_eq
  obtain rfl : tgt = [] := hU.target_eq
  refine ⟨{
    source := rfl
    right := rfl
    down := rfl
    target := rfl
    iso := (Forest.cupHeadNat D.unit F.hom).symm
    colours := fun _ => rfl
    respects := fun c => (Forest.respects_cupHeadNat D.unit (F.carries c)).symm
    cups := ?_ }, ?_⟩
  · ext
    dsimp [TailMove.birth, TailMove.ofDrop, TailMove.behind, Forest.addBehind,
      Forest.ColourMap.add, Forest.ColourMap.behind, whiskerLeftIso, whiskerRightIso]
    bicategory
  · have k := dying_mate_eq (Forest.dyingCell_natural D.nuDagger F.hom)
      (tailBehind D (q := q) []) (tailBehind D (q := r) []) f
    have e₁ := TailMove.birth_inv D (q := q)
    have e₂ := TailMove.birth_inv D (q := r)
    let U₀ : TailMove D q r := ⟨F, cups, [], [], f, g⟩
    have eU : U₀.homAt rfl rfl = f := TailMove.homAt_rfl U₀
    have eV := TailMove.homAt_behind U₀ rfl rfl
    have eW : (TailMove.birth D r []).invAt rfl rfl = (TailMove.birth D r []).inv :=
      TailMove.invAt_rfl _
    simp only [MoveSquare.IsMate]
    refine (congrArg₂ (· ≫ ·) e₁ eU).trans (k.trans ?_)
    exact (congrArg₂
      (fun a b => Forest.cupHead D.unit (Forest.slots D.obj q) ◁ a ≫ (α_ _ _ _).inv ≫
        (Forest.cupHeadNat D.unit F.hom).inv ▷ _ ≫ (α_ _ _ _).hom ≫ F.hom ◁ b)
      (eV.trans (by rw [eU])) (eW.trans e₂)).symm

end BordismPresentation.Push
