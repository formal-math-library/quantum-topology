/-
A birth slides past a transposition.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Cut.Depth
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Cut.BirthNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CupPantsPass
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CupPass

/-!
# Births slide past transpositions

The cap of the older of two colours and the cup of the newer pass each other as their squares
say, so a transposition and then the death of the newest colour are the death of the older.

## Main results

* `Push.dying_transpose`, `Push.hasBirthSlideSquares`.
-/

universe w v u₁

open CategoryTheory Bicategory
open Canon (BicatSquare)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Cells

variable {B : Type*} [Bicategory B]

/-- A dying cell after a transposition is the cell dying behind, given the cube of their
squares. -/
theorem dying_transpose {X Y Y₂ : B} {U : X ⟶ Y} {C : Y ⟶ X} {U' : Y ⟶ Y₂} {C' : Y₂ ⟶ Y}
    {TU : Y ⟶ Y₂} {TC : Y₂ ⟶ Y} {S : Y₂ ⟶ Y₂} (mC : BicatSquare U' U C TC)
    (nC : BicatSquare C' C TC C) (nU : BicatSquare C C' TU U) (σc : S ≫ C' ≅ TC ≫ 𝟙 Y)
    (σu : U' ≫ S ≅ TU) (δ : U ≫ C ⟶ 𝟙 X) (δ' : U' ≫ C' ⟶ 𝟙 Y)
    (hδ : C ◁ δ ≫ (BicatSquare.id C).hom = (BicatSquare.paste mC nC).hom ≫ δ' ▷ C)
    (hΦ : mC ≪≫ whiskerLeftIso U' ((ρ_ TC).symm ≪≫ σc.symm) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso σu C' = nU.symm) :
    U' ◁ σc.hom ▷ C ⊗≫ U' ◁ nC.hom ⊗≫ δ' ▷ C ⊗≫ 𝟙 C =
      𝟙 (U' ≫ (S ≫ C') ≫ C) ⊗≫ σu.hom ▷ (C' ≫ C) ⊗≫ nU.hom ▷ C ⊗≫ C ◁ δ ⊗≫ 𝟙 C := by
  have hn : nU.hom = σu.inv ▷ C' ≫ (α_ _ _ _).hom ≫
      U' ◁ (σc.hom ≫ (ρ_ TC).hom) ≫ mC.inv := by
    have h := congrArg Iso.inv hΦ
    simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
      Category.assoc] at h
    exact h.symm
  simp only [BicatSquare.paste, BicatSquare.id, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom] at hδ
  have hδ' : U' ◁ nC.hom ⊗≫ δ' ▷ C ⊗≫ 𝟙 C =
      𝟙 (U' ≫ TC ≫ C) ⊗≫ mC.inv ▷ C ⊗≫ C ◁ δ ⊗≫ 𝟙 C := by
    calc
      _ = 𝟙 _ ⊗≫ (mC.inv ≫ mC.hom) ▷ C ⊗≫ U' ◁ nC.hom ⊗≫ δ' ▷ C ⊗≫ 𝟙 C := by
        rw [Iso.inv_hom_id]; bicategory
      _ = 𝟙 _ ⊗≫ mC.inv ▷ C ⊗≫ (C ◁ δ ≫ (ρ_ C).hom ≫ (λ_ C).inv) ⊗≫ 𝟙 C := by
        rw [hδ]; bicategory
      _ = _ := by bicategory
  calc
    _ = 𝟙 _ ⊗≫ U' ◁ σc.hom ▷ C ⊗≫ (U' ◁ nC.hom ⊗≫ δ' ▷ C ⊗≫ 𝟙 C) := by bicategory
    _ = 𝟙 _ ⊗≫ U' ◁ σc.hom ▷ C ⊗≫ mC.inv ▷ C ⊗≫ C ◁ δ ⊗≫ 𝟙 C := by rw [hδ']; bicategory
    _ = 𝟙 _ ⊗≫ (σu.hom ≫ σu.inv) ▷ (C' ≫ C) ⊗≫ U' ◁ σc.hom ▷ C ⊗≫ mC.inv ▷ C ⊗≫
          C ◁ δ ⊗≫ 𝟙 C := by rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [hn]; bicategory

/-- The same, read on tails without pairs. -/
theorem pull_transpose {X Y Y₂ Z : B} {U : X ⟶ Y} {C : Y ⟶ X} {U' : Y ⟶ Y₂} {C' : Y₂ ⟶ Y}
    {TU : Y ⟶ Y₂} {TC : Y₂ ⟶ Y} {S : Y₂ ⟶ Y₂} {Dr : X ⟶ Z} (mC : BicatSquare U' U C TC)
    (nC : BicatSquare C' C TC C) (nU : BicatSquare C C' TU U) (σc : S ≫ C' ≅ TC ≫ 𝟙 Y)
    (σu : U' ≫ S ≅ TU) (δ : U ≫ C ⟶ 𝟙 X) (δ' : U' ≫ C' ⟶ 𝟙 Y)
    (hδ : C ◁ δ ≫ (BicatSquare.id C).hom = (BicatSquare.paste mC nC).hom ≫ δ' ▷ C)
    (hΦ : mC ≪≫ whiskerLeftIso U' ((ρ_ TC).symm ≪≫ σc.symm) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso σu C' = nU.symm)
    (d : C' ≫ C ≫ Dr ≅ S ≫ C' ≫ C ≫ Dr)
    (hd : d = (α_ _ _ _).symm ≪≫ whiskerRightIso (nC.symm ≪≫
      whiskerRightIso ((ρ_ TC).symm ≪≫ σc.symm) C ≪≫ α_ _ _ _) Dr ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso S (α_ _ _ _))
    (t : 𝟙 Y ≫ C ≫ Dr ≅ C ≫ 𝟙 X ≫ Dr)
    (ht : t = (α_ _ _ _).symm ≪≫ whiskerRightIso (ρ_ C ≪≫ (λ_ C).symm).symm Dr ≪≫ α_ _ _ _)
    (t' : 𝟙 Y₂ ≫ C' ≫ C ≫ Dr ≅ C' ≫ 𝟙 Y ≫ C ≫ Dr)
    (ht' : t' = (α_ _ _ _).symm ≪≫ whiskerRightIso (ρ_ C' ≪≫ (λ_ C').symm).symm (C ≫ Dr) ≪≫
      α_ _ _ _) :
    U' ◁ ((α_ S (𝟙 Y₂) _).inv ≫ (ρ_ S ≪≫ (λ_ S).symm).hom ▷ (C' ≫ C ≫ Dr) ≫
        (α_ _ _ _).hom ≫ 𝟙 Y₂ ◁ d.inv) ≫
      U' ◁ t'.hom ≫ (α_ _ _ _).inv ≫ δ' ▷ (𝟙 Y ≫ C ≫ Dr) ≫ (λ_ _).hom =
    (α_ U' S _).inv ≫ (σu ≪≫ (ρ_ TU).symm).hom ▷ (𝟙 Y₂ ≫ C' ≫ C ≫ Dr) ≫ (α_ _ _ _).hom ≫
      TU ◁ (λ_ (𝟙 Y₂ ≫ C' ≫ C ≫ Dr)).hom ≫
        TU ◁ t'.hom ≫ (α_ _ _ _).inv ≫ nU.hom ▷ (𝟙 Y ≫ C ≫ Dr) ≫ (α_ _ _ _).hom ≫
          C ◁ (U ◁ t.hom ≫ (α_ _ _ _).inv ≫ δ ▷ (𝟙 X ≫ Dr) ≫ (λ_ _).hom) ≫ t.inv := by
  subst hd ht ht'
  have h := dying_transpose mC nC nU σc σu δ δ' hδ hΦ
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv]
  calc
    _ = 𝟙 _ ⊗≫ (U' ◁ σc.hom ▷ C ⊗≫ U' ◁ nC.hom ⊗≫ δ' ▷ C ⊗≫ 𝟙 C) ▷ Dr ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [h]; bicategory

end Cells

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- **Births slide past transpositions.** -/
theorem hasBirthSlideSquares : HasBirthSlideSquares D := by
  intro q
  refine ⟨{
    source := rfl
    right := rfl
    down := rfl
    target := rfl
    iso := Forest.cupSwap D.unit (Forest.slots D.obj q) ≪≫ (ρ_ _).symm
    colours := fun c => by cases c using Fin.cases <;> rfl
    respects := ?_
    cups := ?_ }, ?_⟩
  · intro c
    induction c using Fin.cases with
    | zero =>
      exact (Forest.respects_cupSwap_newest D.unit D.mul).trans
        (Forest.respects_rightUnitor _).symm
    | succ c =>
      exact (Forest.respects_cupSwap_older D.unit _).trans
        (Forest.respects_rightUnitor _).symm
  · ext
    dsimp [TailMove.birth, TailMove.transpose, TailMove.idle, TailMove.ofDrop, TailMove.behind,
      Forest.addBehind, Forest.addTranspose, Forest.ColourMap.add, Forest.ColourMap.behind,
      Forest.ColourMap.transpose, Forest.ColourMap.id, whiskerLeftIso, whiskerRightIso]
    bicategory
  · simp only [MoveSquare.IsPull]
    refine Eq.trans ?_ ((pull_transpose
      (Forest.cupHeadNat D.unit (Forest.capHead D.counit (Forest.slots D.obj q)))
      (Forest.capHeadNat D.counit (Forest.capHead D.counit (Forest.slots D.obj q)))
      (Forest.capHeadNat D.counit (Forest.cupHead D.unit (Forest.slots D.obj q)))
      (Forest.capSlide D.counit (Forest.slots D.obj q))
      (Forest.cupSwap D.unit (Forest.slots D.obj q))
      (Forest.dyingCell D.nuDagger _) (Forest.dyingCell D.nuDagger _)
      (Forest.dyingCell_natural D.nuDagger _)
      (Forest.exchangeCupCap_eq D.unit D.counit _)
      (Forest.transposeDrop D.counit q) rfl
      (tailBehind D (q := q) []) rfl (tailBehind D (q := q + 1) []) rfl).trans ?_)
    · have eV : (TailMove.transpose D q []).invAt rfl rfl = (TailMove.transpose D q []).inv :=
        TailMove.invAt_rfl _
      exact congrArg₂ (· ≫ ·)
        (congrArg (fun x => Forest.cupHead D.unit (Forest.slots D.obj (q + 1)) ◁ x) eV)
        (TailMove.birth_inv D)
    · have eW : (TailMove.idle D (q + 2) []).invAt rfl rfl = (TailMove.idle D (q + 2) []).inv :=
        TailMove.invAt_rfl _
      have eU : (TailMove.birth D q []).behind.invAt rfl rfl =
          (TailMove.birth D q []).behind.inv := TailMove.invAt_rfl _
      have e := TailMove.birth_inv D (q := q)
      symm
      refine (congrArg₂ (fun a b =>
        (α_ (TailMove.birth D (q + 1) []).map.hom (TailMove.transpose D q []).map.hom
            (tail D (q := q + 2) [])).inv ≫
          (Forest.cupSwap D.unit (Forest.slots D.obj q) ≪≫ (ρ_ _).symm).hom ▷
              tail D (q := q + 2) [] ≫
            (α_ (TailMove.birth D q []).behind.map.hom (TailMove.idle D (q + 2) []).map.hom
              (tail D (q := q + 2) [])).hom ≫
                (TailMove.birth D q []).behind.map.hom ◁ a ≫ b) eW eU).trans ?_
      dsimp only [TailMove.behind]
      rw [e]
      rfl

end BordismPresentation.Push
