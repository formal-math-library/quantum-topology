/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.CutPageRules
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookExcursionFactors
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookWindowSim

/-!
# A window of a page absorbs cuts

In the window of two neighbouring slots of a page, the excursion that undoes a crossing and makes
it again absorbs seven of the cuts, and the one that makes a crossing and undoes it four more.

## Main results

* `DefectTQFT.BookPage.inverseWindow_absorbs`: the crossing undone and made again.
* `DefectTQFT.BookPage.directWindow_absorbs`: the crossing made and undone.
-/

open CategoryTheory MonoidalCategory TensorCat
open DefectTQFT.BookCells DefectTQFT.NeutralBraiding
open DefectTQFT.BookCells.Run (Absorbs)

noncomputable section

universe w w' v u

namespace DefectTQFT.BookPage

variable {k : Type w} [Field k] {G : Type w'} [Group G] {ι : Type} {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)
  (κ : ∀ g, EdgeCut S (col S c g)) {d : ι → G} (obj : ι → C)
  (hobj : ∀ a, S.grading.component 1 (obj a)) (hnd : IsNonDegenerate C)
  (hdim : ∀ g, ∃ a : k, η_ (col S c g) ((col S c g)ᘁ : C) ≫ leftEv (col S c g) = a • 𝟙 (𝟙_ C))
  {u ut : G} {a b : Block G ι} {g q qt : G}

include hnd hdim in
/-- **A crossing undone and made again, at a window.** -/
theorem inverseWindow_absorbs (h : IsWindow d u ut a b g q qt) (bg bt : Bool) (A B : SlotCuts)
    (R : C) :
    Absorbs R
      (h.cross.labels.toWindowEdges.run S (fun x => (c x).property)
        (windowCells S c κ obj hobj bg bt A B h.cross) (hobj b.lab) (hobj a.lab))
      (h.cross.labels.toWindowEdges.run S (fun x => (c x).property)
        (windowCells S c κ obj hobj false bt ⟨A.behindTop, false, false, false, false⟩
          ⟨false, B.low, B.high, false, B.top⟩ h.cross) (hobj b.lab) (hobj a.lab))
      (windowProgramme S c d obj hobj h R ≫ windowProgrammeBack S c d obj hobj h R) := by
  let x := col S c
  let hc : ∀ g, S.grading.component g (x g) := fun g => (c g).property
  let L := h.labels
  let hi := hobj a.lab
  let hj := hobj b.lab
  let κ' : InverseCuts S x L := ⟨cutAt S c κ bg L.cp, cutAt S c κ A.low L.Bn,
    cutAt S c κ A.high L.En, cutAt S c κ A.gap L.ae, cutAt S c κ A.top L.aN,
    cutAt S c κ B.behindTop L.bN, cutAt S c κ B.gap L.qb⟩
  let T : Step S 1 [x L.cT] (faceObj x L.cT L.ce L.eT) [x L.ce, x L.eT] :=
    (fallStep S x L.cT L.ce L.eT).fallHigh (hc L.ce) (cutAt S c κ A.behindTop L.eT)
  let P₆ : Step S 1 [x L.Ba, x L.ab'] ((faceObj x L.Bb L.Ba L.ab')ᘁ : C) [x L.Bb] :=
    ((riseStep S x L.Bb L.Ba L.ab').riseHigh (cutAt S c κ B.high L.Bb)).riseLow
      (cutAt S c κ B.low L.Ba)
  let κT := cutAt S c κ bt L.cT
  let κ₉ := cutAt S c κ B.top L.qT
  let K := windowCells S c κ obj hobj bg bt A B h.cross
  let K' := windowCells S c κ obj hobj false bt ⟨A.behindTop, false, false, false, false⟩
    ⟨false, B.low, B.high, false, B.top⟩ h.cross
  let N : WindowCells S x L.next (obj b.lab) (obj a.lab) :=
    { WindowCells.plain S L.next (slotStep S c obj hobj b.lab) (slotStep S c obj hobj a.lab) with
      t₃ := T.fallLong κT, t₆ := P₆, t₉ := (riseStep S x L.qT L.qb L.bN).riseHigh κ₉ }
  have simFall : ∀ e a b : G, Step.Sim
      ((fallStep S x e a b).fallHigh (hc a) (cutAt S c κ false b)) (fallStep S x e a b) :=
    fun _ _ _ => Step.sim_fallHigh_trivial _ _ _ rfl
  have hT : Absorbs R (L.next.run S hc K hj hi)
      (L.next.run S hc
        { K with t₁ := riseStep S x L.cT L.cp L.pT, t₃ := T.fallLong κT } hj hi) (𝟙 _) :=
    (WindowEdges.moveTop_absorbs S hc L.next hj hi
      { K with t₁ := riseStep S x L.cT L.cp L.pT } κT R).1
  have hG : Absorbs R (L.next.run S hc
      { K with t₁ := riseStep S x L.cT L.cp L.pT, t₃ := T.fallLong κT } hj hi)
      (L.next.run S hc (L.inverseCutCells S hc κ' N) hj hi) (𝟙 _) :=
    (WindowEdges.moveGap_absorbs S hc L.next hj hi
      { K with
        t₀ := fallStep S x L.Bp L.Bn L.cp
        t₁ := riseStep S x L.cT L.cp L.pT
        t₃ := T.fallLong κT } κ'.cp R).1
  have hX : Absorbs R (L.next.run S hc (L.inverseCutCells S hc κ' N) hj hi)
      (L.next.run S hc N hj hi) _ :=
    (L.inverseExcursion_factors S hc hnd hdim hi hj (slotStep S c obj hobj a.lab)
      (slotStep S c obj hobj b.lab) R κ' κ₉ (T.fallLong κT) P₆).absorbs
  have hT' : Absorbs R (L.next.run S hc N hj hi)
      (L.next.run S hc { N with t₁ := N.t₁.riseHigh κT, t₃ := T } hj hi) (𝟙 _) :=
    (WindowEdges.moveTop_absorbs S hc L.next hj hi { N with t₃ := T } κT R).2
  have hS : Absorbs R (L.next.run S hc { N with t₁ := N.t₁.riseHigh κT, t₃ := T } hj hi)
      (L.next.run S hc K' hj hi) (𝟙 _) :=
    WindowEdges.similar_absorbs S hc L.next hj hi { N with t₁ := N.t₁.riseHigh κT, t₃ := T } K'
      (simFall _ _ _).symm (.refl _)
      ((Step.sim_riseLow_trivial _ _ rfl).trans (Step.sim_riseHigh_trivial _ _ rfl)).symm
      (.refl _) (simFall _ _ _).symm
      (Step.sim_riseHigh_trivial _ _ rfl).symm (.refl _)
      (simFall _ _ _).symm (simFall _ _ _).symm
      (.refl _) (.refl _) (.refl _) R
  exact hT.id_trans (hG.id_trans ((hX.trans_id hT').trans_id hS))

include hnd hdim in
/-- **A crossing made and undone, at a window.** -/
theorem directWindow_absorbs (h : IsWindow d u ut a b g q qt) (bt bt' : Bool) (low high top : Bool)
    (R : C) :
    Absorbs R
      (h.labels.toWindowEdges.run S (fun x => (c x).property)
        (windowCells S c κ obj hobj false bt ⟨bt', false, false, false, false⟩
          ⟨false, low, high, false, top⟩ h) (hobj a.lab) (hobj b.lab))
      (h.labels.toWindowEdges.run S (fun x => (c x).property)
        (windowCells S c κ obj hobj false false noSlotCuts ⟨false, false, false, false, top⟩ h)
        (hobj a.lab) (hobj b.lab))
      (windowProgrammeBack S c d obj hobj h R ≫ windowProgramme S c d obj hobj h R) := by
  let x := col S c
  let hc : ∀ g, S.grading.component g (x g) := fun g => (c g).property
  let L := h.labels
  let hi := hobj a.lab
  let hj := hobj b.lab
  let κ' : DirectCuts S x L := ⟨cutAt S c κ bt L.aT, cutAt S c κ bt' L.bT,
    cutAt S c κ low L.Bc, cutAt S c κ high L.Be⟩
  let κ₉ := cutAt S c κ top L.qT
  let N : WindowCells S x L.toWindowEdges (obj a.lab) (obj b.lab) :=
    { WindowCells.plain S L.toWindowEdges (slotStep S c obj hobj a.lab)
        (slotStep S c obj hobj b.lab) with
      t₉ := (riseStep S x L.qT L.qe L.eT).riseHigh κ₉ }
  let K := windowCells S c κ obj hobj false bt ⟨bt', false, false, false, false⟩
    ⟨false, low, high, false, top⟩ h
  let K' := windowCells S c κ obj hobj false false noSlotCuts ⟨false, false, false, false, top⟩ h
  have simFall : ∀ e a b : G, Step.Sim
      ((fallStep S x e a b).fallHigh (hc a) (cutAt S c κ false b)) (fallStep S x e a b) :=
    fun _ _ _ => Step.sim_fallHigh_trivial _ _ _ rfl
  have hS : Absorbs R (L.toWindowEdges.run S hc K hi hj)
      (L.toWindowEdges.run S hc (L.directCutCells S hc κ' N) hi hj) (𝟙 _) :=
    WindowEdges.similar_absorbs S hc L.toWindowEdges hi hj K (L.directCutCells S hc κ' N)
      (simFall _ _ _) (.refl _)
      ((Step.sim_riseLow_trivial _ _ rfl).trans (Step.sim_riseHigh_trivial _ _ rfl))
      (.refl _) (simFall _ _ _) (Step.sim_riseHigh_trivial _ _ rfl)
      (.refl _) (simFall _ _ _) (simFall _ _ _)
      (.refl _) (.refl _) (.refl _) R
  have hX : Absorbs R (L.toWindowEdges.run S hc (L.directCutCells S hc κ' N) hi hj)
      (L.toWindowEdges.run S hc N hi hj) _ :=
    (L.directExcursion_factors S hc hnd hdim hi hj (slotStep S c obj hobj a.lab)
      (slotStep S c obj hobj b.lab) R κ' κ₉).absorbs
  have hS' : Absorbs R (L.toWindowEdges.run S hc N hi hj)
      (L.toWindowEdges.run S hc K' hi hj) (𝟙 _) :=
    WindowEdges.similar_absorbs S hc L.toWindowEdges hi hj N K'
      (simFall _ _ _).symm (Step.sim_riseHigh_trivial _ _ rfl).symm
      ((Step.sim_riseLow_trivial _ _ rfl).trans (Step.sim_riseHigh_trivial _ _ rfl)).symm
      (simFall _ _ _).symm (simFall _ _ _).symm
      (Step.sim_riseHigh_trivial _ _ rfl).symm
      ((Step.sim_riseLow_trivial _ _ rfl).trans (Step.sim_riseHigh_trivial _ _ rfl)).symm
      (simFall _ _ _).symm (simFall _ _ _).symm
      (.refl _) (.refl _) (.refl _) R
  exact hS.id_trans (hX.trans_id hS')

end DefectTQFT.BookPage

end
