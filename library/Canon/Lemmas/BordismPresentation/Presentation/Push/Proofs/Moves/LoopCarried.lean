/-
A pair of one colour inserted or deleted passes the push of a map of colours.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.DropMoves
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PairInsert

/-!
# Loops of pairs carried by maps of colours

A map of colours which commutes with merges and absorptions carries the cup of a colour, so it
carries the cell which inserts or deletes a pair of that colour to the cell of the image colour.
Thus a loop passes the push of such a map exactly, without planar corrections, whether or not the
map identifies colours.

## Main results

* `Push.loop_hom_carried`, `Push.loop_inv_carried`: loops on tails.
* `Push.DropMove.loopInsert_push`, `Push.DropMove.loopDelete_push`: loops behind any letters.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Cells

variable {B : Type*} [Bicategory B] {x y I : B} {H : x ⟶ y} {P R : x ⟶ x} {P' R' : y ⟶ y}
  {e : x ⟶ I} {e' : y ⟶ I} (N : H ≫ P' ≅ P ≫ H) (n : H ≫ R' ≅ R ≫ H) (d : e ⟶ H ≫ e')

/-- A natural cell in front of a carried tail. -/
theorem insert_passes (b : 𝟙 x ⟶ P) (b' : 𝟙 y ⟶ P')
    (h : H ◁ b' ≫ N.hom = (ρ_ H).hom ≫ (λ_ H).inv ≫ b ▷ H) :
    (((λ_ (R ≫ e)).inv ≫ b ▷ (R ≫ e) ≫ (α_ _ _ _).inv ≫ (λ_ _).inv) ≫ (λ_ _).hom) ≫
        (P ≫ R) ◁ d ≫ (α_ _ _ _).inv ≫
          ((α_ _ _ _).symm ≪≫ whiskerRightIso N R' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ n ≪≫
            (α_ _ _ _).symm).inv ▷ e' ≫ (α_ _ _ _).hom =
      (R ◁ d ≫ (α_ _ _ _).inv ≫ n.inv ▷ e' ≫ (α_ _ _ _).hom) ≫
        H ◁ (((λ_ (R' ≫ e')).inv ≫ b' ▷ (R' ≫ e') ≫ (α_ _ _ _).inv ≫ (λ_ _).inv) ≫
          (λ_ _).hom) := by
  have h' : b ▷ H ≫ N.inv = (λ_ H).hom ≫ (ρ_ H).inv ≫ H ◁ b' := by
    rw [Iso.comp_inv_eq]
    simp [h]
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ (b ▷ (R ≫ e) ≫ P ◁ (R ◁ d ⊗≫ n.inv ▷ e')) ⊗≫ N.inv ▷ (R' ≫ e') ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ R ◁ d ⊗≫ n.inv ▷ e' ⊗≫ (b ▷ H ≫ N.inv) ▷ (R' ≫ e') ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [h']; bicategory

/-- A natural cell to the identity in front of a carried tail. -/
theorem delete_passes (b : P ⟶ 𝟙 x) (b' : P' ⟶ 𝟙 y)
    (h : H ◁ b' ≫ (ρ_ H).hom ≫ (λ_ H).inv = N.hom ≫ b ▷ H) :
    ((λ_ _).inv ≫ (λ_ _).hom ≫ (α_ _ _ _).hom ≫ b ▷ (R ≫ e) ≫ (λ_ _).hom) ≫
        R ◁ d ≫ (α_ _ _ _).inv ≫ n.inv ▷ e' ≫ (α_ _ _ _).hom =
      ((P ≫ R) ◁ d ≫ (α_ _ _ _).inv ≫
          ((α_ _ _ _).symm ≪≫ whiskerRightIso N R' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ n ≪≫
            (α_ _ _ _).symm).inv ▷ e' ≫ (α_ _ _ _).hom) ≫
        H ◁ ((λ_ _).inv ≫ (λ_ _).hom ≫ (α_ _ _ _).hom ≫ b' ▷ (R' ≫ e') ≫ (λ_ _).hom) := by
  have h' : N.inv ≫ H ◁ b' = b ▷ H ≫ (λ_ H).hom ≫ (ρ_ H).inv := by
    rw [Iso.inv_comp_eq, ← reassoc_of% h]
    simp
  dsimp [whiskerLeftIso, whiskerRightIso]
  symm
  calc
    _ = 𝟙 _ ⊗≫ P ◁ (R ◁ d ⊗≫ n.inv ▷ e') ⊗≫ (N.inv ≫ H ◁ b') ▷ (R' ≫ e') ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (P ◁ (R ◁ d ⊗≫ n.inv ▷ e' ⊗≫ 𝟙 (H ≫ R' ≫ e')) ≫ b ▷ (H ≫ R' ≫ e')) ⊗≫ 𝟙 _ := by
      rw [h']; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- Cells on tails past a push. -/
theorem openPush_natural {A : B} {O : A ⟶ x} {O' : A ⟶ y} (μ : O ≫ H ≅ O') {R₁ R₂ : x ⟶ x}
    {R₁' R₂' : y ⟶ y} (n₁ : H ≫ R₁' ≅ R₁ ≫ H) (n₂ : H ≫ R₂' ≅ R₂ ≫ H)
    {ξ : R₁ ≫ e ⟶ R₂ ≫ e} {ξ' : R₁' ≫ e' ⟶ R₂' ≫ e'}
    (h : ξ ≫ R₂ ◁ d ≫ (α_ _ _ _).inv ≫ n₂.inv ▷ e' ≫ (α_ _ _ _).hom =
      (R₁ ◁ d ≫ (α_ _ _ _).inv ≫ n₁.inv ▷ e' ≫ (α_ _ _ _).hom) ≫ H ◁ ξ') :
    O ◁ ξ ≫ O ◁ (R₂ ◁ d) ≫ (whiskerLeftIso O ((α_ _ _ _).symm ≪≫
        whiskerRightIso n₂.symm e' ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso μ (R₂' ≫ e')).hom =
      (O ◁ (R₁ ◁ d) ≫ (whiskerLeftIso O ((α_ _ _ _).symm ≪≫
        whiskerRightIso n₁.symm e' ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso μ (R₁' ≫ e')).hom) ≫ O' ◁ ξ' := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [← Bicategory.whiskerLeft_comp_assoc O (R₂ ◁ d), ← Bicategory.whiskerLeft_comp_assoc O ξ, h]
  simp only [Bicategory.whiskerLeft_comp, Category.assoc]
  rw [← whisker_exchange]
  simp

end Cells

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q r : ℕ}
  {F : ColourMap D q r}

/-- The loop inserted at the head of the tail is carried by a map of colours. -/
theorem loop_hom_carried (hF : F.IsNatural D.assoc D.leftUnit)
    (d : Forest.dropAll D.counit q ⟶ F.hom ≫ Forest.dropAll D.counit r) (c : Fin q)
    (ps : List (Fin q × Fin q)) :
    ((TailMove.loop D c ps).hom ≫ (λ_ _).hom) ≫
        pairsRun D ((c, c) :: ps) ◁ d ≫ (α_ _ _ _).inv ≫
          (F.pairsNat ((c, c) :: ps)).inv ▷ _ ≫ (α_ _ _ _).hom =
      (pairsRun D ps ◁ d ≫ (α_ _ _ _).inv ≫ (F.pairsNat ps).inv ▷ _ ≫ (α_ _ _ _).hom) ≫
        F.hom ◁ ((TailMove.loop D (F.toFun c) (F.mapPairs ps)).hom ≫ (λ_ _).hom) := by
  refine insert_passes (F.pairNat c c) (F.pairsNat ps) d _ _ ?_
  rw [ColourMap.pairNat, pairPass_eq]
  exact (Forest.pairInsert_natural (F.carries c) (hF.merge c) (hF.absorb c) _).trans
    (Category.assoc _ _ _)

/-- The loop deleted at the head of the tail is carried by a map of colours. -/
theorem loop_inv_carried (hF : F.IsNatural D.assoc D.leftUnit)
    (d : Forest.dropAll D.counit q ⟶ F.hom ≫ Forest.dropAll D.counit r) (c : Fin q)
    (ps : List (Fin q × Fin q)) :
    ((λ_ _).inv ≫ (TailMove.loop D c ps).inv) ≫
        pairsRun D ps ◁ d ≫ (α_ _ _ _).inv ≫ (F.pairsNat ps).inv ▷ _ ≫ (α_ _ _ _).hom =
      (pairsRun D ((c, c) :: ps) ◁ d ≫ (α_ _ _ _).inv ≫
          (F.pairsNat ((c, c) :: ps)).inv ▷ _ ≫ (α_ _ _ _).hom) ≫
        F.hom ◁ ((λ_ _).inv ≫ (TailMove.loop D (F.toFun c) (F.mapPairs ps)).inv) := by
  refine delete_passes (F.pairNat c c) (F.pairsNat ps) d _ _ ?_
  rw [ColourMap.pairNat, pairPass_eq]
  exact Forest.pairRemove_natural (F.carries c) (hF.merge c) (hF.absorb c) _

variable {M : DropMove D q r} {L : List PUnit.{u + 1}}

/-- **An inserted loop passes the push of a natural map of colours**, exactly. -/
theorem DropMove.loopInsert_push (hF : M.map.IsNatural D.assoc D.leftUnit) (cs : NestColouring q L)
    (c : Fin q) (ps : List (Fin q × Fin q)) :
    Forest.openForest D.mul D.unit q cs ◁ ((TailMove.loop D c ps).hom ≫ (λ_ _).hom) ≫
        M.push cs ((c, c) :: ps) =
      M.push cs ps ≫ Forest.openForest D.mul D.unit r (cs.map M.map.toFun) ◁
        ((TailMove.loop D (M.map.toFun c) (M.map.mapPairs ps)).hom ≫ (λ_ _).hom) := by
  exact openPush_natural M.drop (Forest.mapCell M.map M.cups cs) (M.map.pairsNat ps)
    (M.map.pairsNat ((c, c) :: ps)) (loop_hom_carried hF M.drop c ps)

/-- **A deleted loop passes the push of a natural map of colours**, exactly. -/
theorem DropMove.loopDelete_push (hF : M.map.IsNatural D.assoc D.leftUnit) (cs : NestColouring q L)
    (c : Fin q) (ps : List (Fin q × Fin q)) :
    Forest.openForest D.mul D.unit q cs ◁ ((λ_ _).inv ≫ (TailMove.loop D c ps).inv) ≫
        M.push cs ps =
      M.push cs ((c, c) :: ps) ≫ Forest.openForest D.mul D.unit r (cs.map M.map.toFun) ◁
        ((λ_ _).inv ≫ (TailMove.loop D (M.map.toFun c) (M.map.mapPairs ps)).inv) := by
  exact openPush_natural M.drop (Forest.mapCell M.map M.cups cs)
    (M.map.pairsNat ((c, c) :: ps)) (M.map.pairsNat ps) (loop_inv_carried hF M.drop c ps)

end BordismPresentation.Push
