/-
The cells of the multiplication at the head scan to trivial steps.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.ActNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Triangles
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.AssocCell
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.BraidCell
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.LeftUnitCell
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.Pairless
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.RightUnitCell
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.OpenPlanar
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.PairExchange
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Steps

/-!
# The multiplication at the head is tracked

At every state the two sides of the braiding, of the associator and of the units at the
head scan to one state, and the cells between them to its identity, by the laws of the pants in
front of a forest.  So these cells are tracked with the structural moves.

## Main results

* `Push.conjugateCell_braidHead` and its analogues.
* `Push.tracked_braidHead`, `Push.tracked_assocHead`, `Push.tracked_leftUnitHead`,
  `Push.tracked_rightUnitHead`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (nest Layers tensorHom)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section
variable {B : Type*} [Bicategory B] {X₂ X₁ Z I : B} {f P : X₂ ⟶ X₁} {s : X₂ ⟶ X₂}
  {O₁ : X₁ ⟶ Z} {O₂ : X₂ ⟶ Z} (T : Z ⟶ I) (K : f ≅ P) (b : P ≅ s ≫ P) (μ : P ≫ O₁ ≅ O₂)
  (x : s ≫ O₂ ≅ O₂)

/-- The scan of one layer keeping the colours. -/
abbrev keepScan : (f ≫ 𝟙 X₁) ≫ O₁ ≫ T ≅ O₂ ≫ T :=
  α_ _ _ _ ≪≫ whiskerLeftIso f (λ_ _) ≪≫ ((α_ _ _ _).symm ≪≫
    whiskerRightIso (whiskerRightIso K O₁ ≪≫ μ ≪≫ (ρ_ O₂).symm) T ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso O₂ (λ_ _))

/-- A cell between one layer and two which scans to a trivial cell. -/
theorem conjugate_one_two (e : b.hom ▷ O₁ ≫ (α_ _ _ _).hom ≫ s ◁ μ.hom ≫ x.hom = μ.hom) :
    (keepScan T K μ).inv ≫
      ((whiskerRightIso (K ≪≫ b) (𝟙 X₁) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso s (whiskerRightIso K.symm (𝟙 X₁))).hom) ▷ (O₁ ≫ T) ≫
      (α_ _ _ _ ≪≫ whiskerLeftIso s (keepScan T K μ) ≪≫ ((α_ _ _ _).symm ≪≫
        whiskerRightIso (x ≪≫ (ρ_ O₂).symm) T ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso O₂ (λ_ _))).hom = 𝟙 _ := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc _ = 𝟙 _ ⊗≫ μ.inv ▷ T ⊗≫ (K.inv ≫ K.hom) ▷ (O₁ ≫ T) ⊗≫ b.hom ▷ (O₁ ≫ T) ⊗≫
        s ◁ (K.inv ≫ K.hom) ▷ (O₁ ≫ T) ⊗≫ s ◁ μ.hom ▷ T ⊗≫ x.hom ▷ T ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (μ.inv ≫ b.hom ▷ O₁ ≫ (α_ _ _ _).hom ≫ s ◁ μ.hom ≫ x.hom) ▷ T ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [e, Iso.inv_hom_id]; bicategory

end

section
variable {B : Type*} [Bicategory B] {X₃ X₂ X₁ Z I : B} {f₁ f₃ P' E : X₃ ⟶ X₂} {f₂ P : X₂ ⟶ X₁}
  {O₁ : X₁ ⟶ Z} {O₂ : X₂ ⟶ Z} {O₃ : X₃ ⟶ Z} (T : Z ⟶ I) (K₁ : f₁ ≅ P') (K₃ : f₃ ≅ E)
  (K₂ : f₂ ≅ P) (μ : P ≫ O₁ ≅ O₂) (μ₁ : P' ≫ O₂ ≅ O₃) (μ₃ : E ≫ O₂ ≅ O₃)

/-- The scan of two layers keeping the colours. -/
abbrev twoScan : (f₁ ≫ f₂ ≫ 𝟙 X₁) ≫ O₁ ≫ T ≅ O₃ ≫ T :=
  α_ _ _ _ ≪≫ whiskerLeftIso f₁ (keepScan T K₂ μ) ≪≫ ((α_ _ _ _).symm ≪≫
    whiskerRightIso (whiskerRightIso K₁ O₂ ≪≫ μ₁ ≪≫ (ρ_ O₃).symm) T ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso O₃ (λ_ _))

/-- A cell between paths of two layers which scans to a trivial cell. -/
theorem conjugate_two_two (A : E ≫ P ≅ P' ≫ P)
    (e : A.inv ▷ O₁ ≫ (α_ _ _ _).hom ≫ E ◁ μ.hom ≫ μ₃.hom =
      (α_ _ _ _).hom ≫ P' ◁ μ.hom ≫ μ₁.hom) :
    (twoScan T K₁ K₂ μ μ₁).inv ≫
      ((whiskerLeftIso f₁ (ρ_ f₂) ≪≫ whiskerRightIso K₁ f₂ ≪≫ whiskerLeftIso P' K₂) ≪≫ A.symm ≪≫
        whiskerRightIso K₃.symm P ≪≫ whiskerLeftIso f₃ (K₂.symm ≪≫ (ρ_ f₂).symm)).hom ▷
          (O₁ ≫ T) ≫
      (twoScan T K₃ K₂ μ μ₃).hom = 𝟙 _ := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc _ = 𝟙 _ ⊗≫ μ₁.inv ▷ T ⊗≫
        (K₁.inv ▷ (O₂ ≫ T) ≫ f₁ ◁ μ.inv ▷ T) ⊗≫ (f₁ ◁ K₂.inv ≫ K₁.hom ▷ f₂) ▷ (O₁ ≫ T) ⊗≫
        P' ◁ K₂.hom ▷ (O₁ ≫ T) ⊗≫ A.inv ▷ (O₁ ≫ T) ⊗≫
        (K₃.inv ▷ P ≫ f₃ ◁ K₂.inv) ▷ (O₁ ≫ T) ⊗≫ f₃ ◁ K₂.hom ▷ (O₁ ≫ T) ⊗≫
        (f₃ ◁ μ.hom ▷ T ≫ K₃.hom ▷ (O₂ ≫ T)) ⊗≫ μ₃.hom ▷ T ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ μ₁.inv ▷ T ⊗≫ P' ◁ μ.inv ▷ T ⊗≫
        (K₁.inv ≫ K₁.hom) ▷ (P ≫ O₁ ≫ T) ⊗≫
        P' ◁ (K₂.inv ≫ K₂.hom) ▷ (O₁ ≫ T) ⊗≫ A.inv ▷ (O₁ ≫ T) ⊗≫
        K₃.inv ▷ (P ≫ O₁ ≫ T) ⊗≫ f₃ ◁ (K₂.inv ≫ K₂.hom) ▷ (O₁ ≫ T) ⊗≫
        (K₃.hom ▷ (P ≫ O₁) ≫ E ◁ μ.hom) ▷ T ⊗≫ μ₃.hom ▷ T ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange K₁.inv, whisker_exchange K₁.hom, whisker_exchange K₃.hom]; bicategory
    _ = 𝟙 _ ⊗≫ μ₁.inv ▷ T ⊗≫ P' ◁ μ.inv ▷ T ⊗≫ A.inv ▷ (O₁ ≫ T) ⊗≫
        (K₃.inv ≫ K₃.hom) ▷ (P ≫ O₁ ≫ T) ⊗≫ E ◁ μ.hom ▷ T ⊗≫ μ₃.hom ▷ T ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ μ₁.inv ▷ T ⊗≫ P' ◁ μ.inv ▷ T ⊗≫
        ((α_ _ _ _).inv ≫ A.inv ▷ O₁ ≫ (α_ _ _ _).hom ≫ E ◁ μ.hom ≫ μ₃.hom) ▷ T ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ μ₁.inv ▷ T ⊗≫ P' ◁ (μ.inv ≫ μ.hom) ▷ T ⊗≫ μ₁.hom ▷ T ⊗≫ 𝟙 _ := by
      rw [e]; bicategory
    _ = 𝟙 _ ⊗≫ (μ₁.inv ≫ μ₁.hom) ▷ T ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

variable {g₁ U : X₁ ⟶ X₂} (K : g₁ ≅ U) (ν : U ≫ O₂ ≅ O₁)

/-- A cell from two layers to none which scans to a trivial cell. -/
theorem conjugate_two_nil (R : U ≫ P ≅ 𝟙 X₁)
    (e : U ◁ μ.hom ≫ ν.hom = (α_ _ _ _).inv ≫ R.hom ▷ O₁ ≫ (λ_ _).hom) :
    (twoScan T K K₂ μ ν).inv ≫
      ((whiskerLeftIso g₁ (ρ_ f₂) ≪≫ whiskerRightIso K f₂ ≪≫ whiskerLeftIso U K₂) ≪≫ R).hom ▷
          (O₁ ≫ T) ≫
      (λ_ _).hom = 𝟙 _ := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc _ = 𝟙 _ ⊗≫ ν.inv ▷ T ⊗≫
        (K.inv ▷ (O₂ ≫ T) ≫ g₁ ◁ μ.inv ▷ T) ⊗≫ (g₁ ◁ K₂.inv ≫ K.hom ▷ f₂) ▷ (O₁ ≫ T) ⊗≫
        U ◁ K₂.hom ▷ (O₁ ≫ T) ⊗≫ R.hom ▷ (O₁ ≫ T) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ν.inv ▷ T ⊗≫ U ◁ μ.inv ▷ T ⊗≫
        (K.inv ≫ K.hom) ▷ (P ≫ O₁ ≫ T) ⊗≫
        U ◁ (K₂.inv ≫ K₂.hom) ▷ (O₁ ≫ T) ⊗≫ R.hom ▷ (O₁ ≫ T) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange K.inv, whisker_exchange K.hom]; bicategory
    _ = 𝟙 _ ⊗≫ ν.inv ▷ T ⊗≫ U ◁ μ.inv ▷ T ⊗≫
        ((α_ _ _ _).inv ≫ R.hom ▷ O₁ ≫ (λ_ _).hom) ▷ T ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ ν.inv ▷ T ⊗≫ U ◁ (μ.inv ≫ μ.hom) ▷ T ⊗≫ ν.hom ▷ T ⊗≫ 𝟙 _ := by
      rw [← e]; bicategory
    _ = 𝟙 _ ⊗≫ (ν.inv ≫ ν.hom) ▷ T ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

end

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

/-- The braiding at the head scans to a trivial cell, whatever the pairs. -/
theorem conjugateCell_braidHead {q : ℕ} {L : List PUnit.{u + 1}} (c : Fin q)
    (cs : NestColouring q L) (ps : List (Fin q × Fin q)) :
    conjugateCell (braidHead D L).hom (⟨q, (c, cs), ps⟩ : State (letter :: L)) = 𝟙 _ := by
  exact conjugate_one_two (pairsRun D ps ≫ Forest.dropAll D.counit q) (pantsLayerIso D L) _
    (Forest.mergeCell D.assoc c cs)
    (Forest.exchangeCell (Forest.pass D.mul D.assoc D.braid q c c) cs)
    (Forest.mergeCell_braid D.assoc D.braid cs)

/-- The scan of pants behind a letter of their colour. -/
theorem scanActCell_cons_pants {q : ℕ} {L : List PUnit.{u + 1}} (c : Fin q)
    (cs : NestColouring q L) :
    scanActCell D (Canon.SymmetricMonoidalBicategoryData.Layer.cons letter (.of (.pants L)))
        ((c, c, cs) : NestColouring q (letter :: letter :: L)) =
      whiskerRightIso (Canon.SymmetricMonoidalBicategoryData.tensorIso
          (Iso.refl (𝟙 D.obj)) (pantsLayerIso D L))
          (Forest.openForest D.mul D.unit q (L := letter :: letter :: L) (c, c, cs)) ≪≫
        (Forest.liftCell (L := letter :: letter :: L) (L' := letter :: L) c
            (cs := ((c, cs) : NestColouring q (letter :: L)))
            (cs' := ((c, c, cs) : NestColouring q (letter :: letter :: L)))
            (f := Forest.pantsHead D.mul (nest (letterValue D) L))
            (Forest.mergeCell (i := D.unit) D.assoc c cs) ≪≫
          (ρ_ (Forest.openForest D.mul D.unit q (L := letter :: letter :: letter :: L)
            (c, c, c, cs))).symm) := by
  exact (liftCellMap_whiskerRight D (x := c) (x' := c) (pantsLayerIso D L)
      (Forest.Carries.id (Forest.act D.mul q c))
      (Forest.mergeCell (i := D.unit) D.assoc c cs ≪≫ (ρ_ _).symm :
        Forest.pantsHead D.mul (nest (letterValue D) L) ≫
          Forest.openForest D.mul D.unit q (L := letter :: L) (c, cs) ≅
        Forest.openForest D.mul D.unit q (L := letter :: letter :: L) (c, c, cs) ≫ 𝟙 _)).trans
    (congrArg (fun z => whiskerRightIso (Canon.SymmetricMonoidalBicategoryData.tensorIso
        (Iso.refl (𝟙 D.obj)) (pantsLayerIso D L))
      (Forest.openForest D.mul D.unit q (L := letter :: letter :: L) (c, c, cs)) ≪≫ z)
      (liftCellMap_keep (L := letter :: letter :: L) (L' := letter :: L) c
        (c := ((c, cs) : NestColouring q (letter :: L)))
        (col := ((c, c, cs) : NestColouring q (letter :: letter :: L)))
        (f := Forest.pantsHead D.mul (nest (letterValue D) L))
        (Forest.mergeCell (i := D.unit) D.assoc c cs)))

/-- The associator at the head scans to a trivial cell. -/
theorem conjugateCell_assocHead {q : ℕ} {L : List PUnit.{u + 1}} (c : Fin q)
    (cs : NestColouring q L)
    (ps : List (Fin q × Fin q))
    (hA : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 D.obj))
        (Forest.merge D.mul D.assoc q c)) (Forest.merge D.mul D.assoc q c))
      (BicatSquare.paste (Forest.pantsHeadNat D.mul (Forest.act D.mul q c))
        (Forest.merge D.mul D.assoc q c))
      (Forest.pantsAssoc D.assoc (Forest.slots D.obj q)) (Forest.merge D.mul D.assoc q c)) :
    conjugateCell (assocHead D L).hom (⟨q, (c, cs), ps⟩ : State (letter :: L)) = 𝟙 _ := by
  simp only [conjugateCell, pathCell, stateCell]
  erw [scanActCell_cons_pants c cs]
  exact conjugate_two_two (pairsRun D ps ≫ Forest.dropAll D.counit q)
    (pantsLayerIso D (letter :: L))
    (Canon.SymmetricMonoidalBicategoryData.tensorIso (Iso.refl (𝟙 D.obj)) (pantsLayerIso D L))
    (pantsLayerIso D L) (Forest.mergeCell D.assoc c cs) _ _
    (Forest.pantsAssoc D.assoc (nest (letterValue D) L))
    (Forest.mergeCell_assoc D.assoc hA cs)

/-- The left unit at the head scans to a trivial cell. -/
theorem conjugateCell_leftUnitHead {q : ℕ} {L : List PUnit.{u + 1}} (c : Fin q)
    (cs : NestColouring q L)
    (ps : List (Fin q × Fin q))
    (hB : BicatSquare.IsCompatible
      (BicatSquare.paste (Forest.cupHeadNat D.unit (Forest.act D.mul q c))
        (Forest.merge D.mul D.assoc q c))
      (BicatSquare.id (Forest.act D.mul q c))
      (Forest.pantsLeftUnit D.leftUnit (Forest.slots D.obj q))
      (Forest.absorb D.mul D.leftUnit q c)) :
    conjugateCell (leftUnitHead D L).hom (⟨q, (c, cs), ps⟩ : State (letter :: L)) = 𝟙 _ :=
  conjugate_two_nil (pairsRun D ps ≫ Forest.dropAll D.counit q) (pantsLayerIso D L)
    (Forest.mergeCell D.assoc c cs) (cupLayerIso D (letter :: L))
    (Forest.unitCell (L := letter :: L) D.leftUnit c (c, cs))
    (Forest.pantsLeftUnit D.leftUnit (nest (letterValue D) L))
    (Forest.mergeCell_leftUnit D.assoc D.leftUnit hB cs)

/-- The right unit at the head scans to a trivial cell. -/
theorem conjugateCell_rightUnitHead {q : ℕ} {L : List PUnit.{u + 1}} (c : Fin q)
    (cs : NestColouring q L)
    (ps : List (Fin q × Fin q))
    (hR : tensorHom (𝟙 D.obj) (Forest.cupHead D.unit (Forest.slots D.obj q)) ◁
          (Forest.merge D.mul D.assoc q c).hom ≫ (α_ _ _ _).inv ≫
        (Forest.pantsRightUnit D.rightUnit (Forest.slots D.obj q)).hom ▷ Forest.act D.mul q c =
      (α_ _ _ _).inv ≫
        (Forest.absorbBehind D.leftUnit q c).hom ▷ Forest.act D.mul q c) :
    conjugateCell (rightUnitHead D L).hom (⟨q, (c, cs), ps⟩ : State (letter :: L)) = 𝟙 _ := by
  have e := (liftCellMap_whiskerRight D (x := c) (x' := c) (cupLayerIso D L)
      (Forest.Carries.id (Forest.act D.mul q c))
      (Forest.unitCell (i := D.unit) D.leftUnit c cs ≪≫ (ρ_ _).symm :
        Forest.cupHead D.unit (nest (letterValue D) L) ≫
          Forest.openForest D.mul D.unit q (L := letter :: L) (c, cs) ≅
        Forest.openForest D.mul D.unit q cs ≫ 𝟙 _)).trans
    (congrArg (fun z => whiskerRightIso (Canon.SymmetricMonoidalBicategoryData.tensorIso
        (Iso.refl (𝟙 D.obj)) (cupLayerIso D L))
      (Forest.openForest D.mul D.unit q (L := letter :: letter :: L) (c, c, cs)) ≪≫ z)
      (liftCellMap_keep (L := L) (L' := letter :: L) c
        (c := ((c, cs) : NestColouring q (letter :: L))) (col := cs)
        (f := Forest.cupHead D.unit (nest (letterValue D) L))
        (Forest.unitCell (i := D.unit) D.leftUnit c cs)))
  have hs : scanActCell D
      (Canon.SymmetricMonoidalBicategoryData.Layer.cons letter (.of (.cup L)))
      ((c, c, cs) : NestColouring q (letter :: letter :: L)) = _ := e
  have hm : rightUnitHead D L =
      (whiskerLeftIso _ (ρ_ _) ≪≫ whiskerRightIso (Canon.SymmetricMonoidalBicategoryData.tensorIso
          (Iso.refl (𝟙 D.obj)) (cupLayerIso D L)) _ ≪≫ whiskerLeftIso _ (pantsLayerIso D L)) ≪≫
        Forest.pantsRightUnit D.rightUnit (nest (letterValue D) L) := by
    simp only [rightUnitHead, Iso.trans_assoc]
  rw [hm]
  simp only [conjugateCell, pathCell, stateCell]
  erw [hs]
  exact conjugate_two_nil (pairsRun D ps ≫ Forest.dropAll D.counit q) (pantsLayerIso D L)
    (Forest.mergeCell D.assoc c cs)
    (Canon.SymmetricMonoidalBicategoryData.tensorIso (Iso.refl (𝟙 D.obj)) (cupLayerIso D L)) _
    (Forest.pantsRightUnit D.rightUnit (nest (letterValue D) L))
    (Forest.mergeCell_rightUnit D.assoc D.leftUnit D.rightUnit hR cs)

/-- A cell between paths scanning to one state and to its identity gives, with its inverse,
steps. -/
theorem step_of_eq_id {L L' : List PUnit.{u + 1}} {p q : Layers RibbonLayer L L'}
    (m : pathValue D p ≅ pathValue D q) (t : State L') (hq : scanPath q t = scanPath p t)
    (e : conjugateCell m.hom t = eqToHom (congrArg (fun s => State.value D s) hq.symm)) :
    Step D _ _ (conjugateCell m.hom t) ∧ Step D _ _ (conjugateCell m.inv t) := by
  have e' : conjugateCell m.inv t = eqToHom (congrArg (fun s => State.value D s) hq) := by
    have k : conjugateCell m.hom t ≫ conjugateCell m.inv t = 𝟙 _ := by
      rw [← conjugateCell_comp, Iso.hom_inv_id, conjugateCell_id]
    rw [e] at k
    rw [← cancel_epi (eqToHom (congrArg (fun s => State.value D s) hq.symm)), k]
    simp
  have aux : ∀ {x y : State L} (h : x = y),
      Step D x y (eqToHom (congrArg (fun s => State.value D s) h)) := by
    rintro x _ rfl
    exact .id x
  rw [e, e']
  exact ⟨aux hq.symm, aux hq⟩

section Tracked

variable (hS : IsScanStable (Step.{w, v, u₁, u} D)) {h : D.RigidityLaw}
  (hQ : HasStructuralMoves (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) h)
include hS hQ

/-- The braiding at the head is tracked. -/
theorem tracked_braidHead (L : List PUnit.{u + 1}) :
    IsInvertible (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) (braidHead D L) :=
  ⟨tracked_of_pairless hS hQ (matches_braidHead h)
      (fun l _ c => (step_of_eq_id (braidHead D l) _ rfl (conjugateCell_braidHead c.1 c.2 [])).1) L,
    tracked_of_pairless hS hQ (fun l => (matches_braidHead h l).inv)
      (fun l _ c => (step_of_eq_id (braidHead D l) _ rfl (conjugateCell_braidHead c.1 c.2 [])).2) L⟩

variable (hP : ∀ q, Forest.HeadPentagon D.assoc (Forest.slots D.obj q))
  (ht : ∀ q, (Forest.ColourMap.transpose (m := D.mul) q).IsNatural D.assoc D.leftUnit)
include hP ht

/-- The associator at the head is tracked, given the pentagon at the head and natural
transpositions. -/
theorem tracked_assocHead (L : List PUnit.{u + 1}) :
    IsInvertible (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) (assocHead D L) :=
  ⟨tracked_of_pairless hS hQ (matches_assocHead D h)
      (fun l _ c => (step_of_eq_id (assocHead D l) _ rfl (conjugateCell_assocHead c.1 c.2 []
        (Forest.isCompatible_merge_act hP ht _ c.1))).1) L,
    tracked_of_pairless hS hQ (fun l => (matches_assocHead D h l).inv)
      (fun l _ c => (step_of_eq_id (assocHead D l) _ rfl (conjugateCell_assocHead c.1 c.2 []
        (Forest.isCompatible_merge_act hP ht _ c.1))).2) L⟩

variable (hT : ∀ q, Forest.HeadTriangle D.assoc D.leftUnit D.rightUnit (Forest.slots D.obj q))
include hT

/-- The left unit at the head is tracked, given the laws at the head. -/
theorem tracked_leftUnitHead (L : List PUnit.{u + 1}) :
    IsInvertible (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) (leftUnitHead D L) :=
  ⟨tracked_of_pairless hS hQ (matches_leftUnitHead D h)
      (fun l _ c => (step_of_eq_id (leftUnitHead D l) _ rfl (conjugateCell_leftUnitHead c.1 c.2 []
        (Forest.isCompatible_absorb_act hP hT ht _ c.1))).1) L,
    tracked_of_pairless hS hQ (fun l => (matches_leftUnitHead D h l).inv)
      (fun l _ c => (step_of_eq_id (leftUnitHead D l) _ rfl (conjugateCell_leftUnitHead c.1 c.2 []
        (Forest.isCompatible_absorb_act hP hT ht _ c.1))).2) L⟩

/-- The right unit at the head is tracked, given the laws at the head. -/
theorem tracked_rightUnitHead (L : List PUnit.{u + 1}) :
    IsInvertible (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) (rightUnitHead D L) :=
  have hR := fun q c => Forest.rightTriangle_act D.assoc D.leftUnit (c := c) D.rightUnit (hT q)
    (Forest.isCompatible_merge_act hP ht q c) (Forest.isCompatible_absorb_act hP hT ht q c)
  ⟨tracked_of_pairless hS hQ (matches_rightUnitHead D h)
      (fun l _ c => (step_of_eq_id (rightUnitHead D l) _ rfl
        (conjugateCell_rightUnitHead c.1 c.2 [] (hR _ c.1))).1) L,
    tracked_of_pairless hS hQ (fun l => (matches_rightUnitHead D h l).inv)
      (fun l _ c => (step_of_eq_id (rightUnitHead D l) _ rfl
        (conjugateCell_rightUnitHead c.1 c.2 [] (hR _ c.1))).2) L⟩

end Tracked

end BordismPresentation.Push
