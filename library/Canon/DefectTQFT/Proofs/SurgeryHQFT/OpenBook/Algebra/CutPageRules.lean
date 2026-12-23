/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.CutPage
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.StaticMaps
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookStepSim

/-!
# The sweep of a page with trivial cuts

Cuts do not change the objects that the sweep of a page takes.  With every cut trivial the sweep
is, up to what it leaves behind, the sweep of the page.

## Main results

* `DefectTQFT.BookPage.obj_cutPage`: the objects.
* `DefectTQFT.BookPage.cutPage_absorbs_pageRun`: all cuts trivial.
-/

open CategoryTheory MonoidalCategory TensorCat
open DefectTQFT.BookCells DefectTQFT.NeutralBraiding
open DefectTQFT.BookCells.Run (Absorbs)

noncomputable section

universe w w' v u

namespace DefectTQFT.BookPage

variable {k : Type w} [Field k] {G : Type w'} [Group G] {ι : Type} {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)
  (κ : ∀ g, EdgeCut S (col S c g)) (d : ι → G) (r : Rim G) {last : G}
  (obj : ι → C) (hobj : ∀ a, S.grading.component 1 (obj a))

/-- The objects of the sweep of the remaining slots. -/
theorem obj_cutTail : ∀ (F : ℕ → SlotCuts) (u ut : G) (l : List (Block G ι))
    (h : IsRowFrom d r last u ut l) (X : C),
    (cutTail S c κ d r obj hobj F u ut l h).obj X = (tailRun d r S c obj hobj u ut l h).obj X
  | _, _, _, [], _, _ => rfl
  | F, _, _, s :: l, h, X =>
    congrArg (fun Y : C =>
        triangle ((col S c s.top)ᘁ : C) (col S c (d s.lab)) (col S c s.behindTop) ⊗
          (obj s.lab ⊗ (((triangle ((col S c s.leg)ᘁ : C) (col S c s.leg) (col S c 1))ᘁ : C) ⊗
            (triangle ((col S c s.leg)ᘁ : C) (col S c (nextLeg r l)) (col S c (nextGap last l)) ⊗
              (((triangle ((col S c (nextTop r l))ᘁ : C) (col S c (nextGap last l))
                (col S c s.behindTop))ᘁ : C) ⊗ Y)))))
      (obj_cutTail (fun j => F (j + 1)) s.leg s.behindTop l h.2.2.2 X)

/-- The objects of the sweep of the remaining row. -/
theorem obj_cutRest (bg bt : Bool) (F : ℕ → SlotCuts) (u ut : G) (l : List (Block G ι))
    (h : IsRowFrom d r last u ut l) (X : C) :
    (cutRest S c κ d r obj hobj bg bt F u ut l h).obj X =
      (restRun S c d obj hobj r u ut l h).obj X :=
  congrArg (fun Y : C =>
      triangle ((col S c u)ᘁ : C) (col S c (nextLeg r l)) (col S c (nextGap last l)) ⊗
        (((triangle ((col S c (nextTop r l))ᘁ : C) (col S c (nextGap last l)) (col S c ut))ᘁ : C) ⊗
          Y))
    (obj_cutTail S c κ d r obj hobj F u ut l h X)

/-- **Cuts do not change the objects of a page.** -/
theorem obj_cutPage (F : Cuts) (R : Row G ι) (h : IsRow d r R) (X : C) :
    (cutPage S c κ d r obj hobj F R h).obj X = (pageRun d r S c obj hobj R h).obj X :=
  congrArg (fun Y : C =>
      ((triangle ((col S c r.bw)ᘁ : C) (col S c r.bv) (col S c r.vw))ᘁ : C) ⊗ Y)
    (obj_cutRest S c κ d r obj hobj F.gap F.top F.blocks r.bw r.wt R.blocks h.2 X)

/-- No edge at a slot is cut. -/
def noSlotCuts : SlotCuts :=
  ⟨false, false, false, false, false⟩

/-- No edge is cut. -/
def noCuts : Cuts :=
  ⟨false, false, false, fun _ => noSlotCuts⟩

/-- The two triangles of a gap cut trivially. -/
theorem cutGap_absorbs (u g m ut mt : G) (h : u = m * g) {W : List C}
    {rest rest' : Run [col S c m, col S c mt] W} {R X Y : C} {f : Y ⟶ X}
    (hrest : Absorbs R rest rest' f) :
    Absorbs R (cutGap S c κ false false u g m ut mt h rest) (gapRun S c u g m ut mt h rest')
      (triangle ((col S c u)ᘁ : C) (col S c m) (col S c g) ◁
        ((triangle ((col S c mt)ᘁ : C) (col S c g) (col S c ut))ᘁ : C) ◁ f) :=
  (hrest.similar ((Step.sim_riseHigh_trivial (S := S) _ _ rfl).carry S (path_mem S c m))).similar
    ((Step.sim_fallHigh_trivial (S := S) _ _ _ rfl).before (.ofCrossed S) _ [col S c ut])

/-- The triangles and the object of a slot cut trivially. -/
theorem cutSlot_absorbs (i : C) (hi : S.grading.component 1 i) (m dd mt bt : G) {W : List C}
    {rest rest' : Run [col S c m, col S c bt] W} {R X Y : C} {f : Y ⟶ X}
    (hrest : Absorbs R rest rest' f) :
    Absorbs R (cutSlot S c κ noSlotCuts i hi m dd mt bt rest)
      (slotRun S c i hi m dd mt bt rest')
      (triangle ((col S c mt)ᘁ : C) (col S c dd) (col S c bt) ◁ i ◁
        ((triangle ((col S c m)ᘁ : C) (col S c m) (col S c 1))ᘁ : C) ◁ f) :=
  ((hrest.similar (((Step.sim_riseLow_trivial (S := S) _ _ rfl).trans
      (Step.sim_riseHigh_trivial (S := S) _ _ rfl)).before (.ofCrossed S) _ [col S c bt])).similar
    (.refl _)).similar
    ((Step.sim_fallHigh_trivial (S := S) _ _ _ rfl).carry S (path_mem S c m))

/-- The remaining slots cut trivially. -/
theorem cutTail_absorbs : ∀ (u ut : G) (l : List (Block G ι)) (h : IsRowFrom d r last u ut l)
    (X : C),
    Absorbs X (cutTail S c κ d r obj hobj (fun _ => noSlotCuts) u ut l h)
      (tailRun d r S c obj hobj u ut l h) (𝟙 ((tailRun d r S c obj hobj u ut l h).obj X))
  | _, _, [], _, _ => (Run.Factors.refl _).absorbs
  | _, _, s :: l, h, X =>
    (cutSlot_absorbs S c κ (obj s.lab) (hobj s.lab) s.leg (d s.lab) s.top s.behindTop
      (cutGap_absorbs S c κ s.leg (nextGap last l) (nextLeg r l) s.behindTop (nextTop r l)
        h.2.2.2.gap_eq (cutTail_absorbs s.leg s.behindTop l h.2.2.2 X))).congr rfl rfl
      (by simp; rfl)

/-- **A page with every cut trivial is the page.** -/
theorem cutPage_absorbs_pageRun (R : Row G ι) (h : IsRow d r R) :
    Absorbs (𝟙_ C) (cutPage S c κ d r obj hobj noCuts R h) (pageRun d r S c obj hobj R h)
      (𝟙 (pageObj d r S c obj hobj R h)) :=
  ((cutGap_absorbs S c κ r.bw (nextGap R.last R.blocks) (nextLeg r R.blocks) r.wt
      (nextTop r R.blocks) h.2.gap_eq
      (cutTail_absorbs S c κ d r obj hobj r.bw r.wt R.blocks h.2 (𝟙_ C))).similar
    ((Step.sim_riseHigh_trivial (S := S) _ _ rfl).before (.ofCrossed S) _
      [col S c r.wt])).congr rfl rfl (by simp; rfl)

end DefectTQFT.BookPage

end
