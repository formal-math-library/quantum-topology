/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LetterBook
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LetterGaps
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LetterWords

/-!
# The stages of a letter on the screen of a book

The labels of the branches of the screen at a stage of a letter are the factors of the entries of
its window.  A branch along a triangle that a flip leaves alone, or along a slot, has the label of
the stages on both sides of the flip.

## Main results

* `Cell.BookScene.bystander_label`: the labels beside a flip.
* `Cell.BookScene.letter_flip_words`: the words beside the germ of a flip of a letter.
* `Presentation.stageLabel_windowFactors`: the labels.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT.BookPicture (Strand)
open scoped Manifold ContDiff

universe w'' w' v' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

section Bystander

open Stages (Ordered Flip Schedule after rowTable bookFlips bookWord bookSchedule)
open Model (Vertex centres)
open Coordinates (screenTime)
open Function

/-- A face along a triangle is along it also after a flip that leaves it alone. -/
theorem Cell.IsFaceOf.succ {n N : ℕ} {l : List (Flip (Vertex n) N)} {k : ℕ} {i : Fin N}
    {a : Fin l.length × Fin 4} (hk : k < l.length) (hne : ∀ b, l[k].pair b ≠ i)
    (h : Cell.IsFaceOf l k i a) : Cell.IsFaceOf l (k + 1) i a := by
  obtain ⟨b, hb, ⟨e, hkm, hkeep⟩ | ⟨e, hmk, hkeep⟩⟩ := h
  · have hne' : k ≠ a.1.1 := fun h => by
      subst h
      exact hne b hb
    exact ⟨b, hb, Or.inl ⟨e, by omega, fun p hp b' h₁ => hkeep p hp b' (by omega)⟩⟩
  · refine ⟨b, hb, Or.inr ⟨e, by omega, fun p hp b' h₁ h₂ => ?_⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 h₂ with h | rfl
    exacts [hkeep p hp b' h₁ h, hne b']

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {n : ℕ}
  {w : List (Fin (n - 1) × Bool)} {s : Cell.BookShears w} {slack : ℝ}
  {M : Cell.BookChoices s slack}

/-- **The label of a branch beside a flip**: that of the stage before it and, as the triangle is
left alone, of the stage after it. -/
theorem Cell.BookScene.bystander_label (E : Cell.BookScene M) {A B : Boundary C} {D : Diagram A B}
    (Q : D.ShowsPieces E.curve) (col : ℕ → Fin (4 * (n + 1)) → C)
    (obj : Fin (bookFlips w).length → Fin 4 → C)
    (hloCol : ∀ (k : ℕ) (m : Fin (bookFlips w).length) b, k ≤ m.1 →
      (∀ p (hp : p < (bookFlips w).length) b', k ≤ p → p < m.1 →
        (bookFlips w)[p].pair b' ≠ (bookFlips w)[m.1].pair b) →
      obj m (lowerFace (bookFlips w)[m.1].order b) = col k ((bookFlips w)[m.1].pair b))
    (hhiCol : ∀ (k : ℕ) (m : Fin (bookFlips w).length) b, m.1 < k → k ≤ (bookFlips w).length →
      (∀ p (hp : p < (bookFlips w).length) b', m.1 < p → p < k →
        (bookFlips w)[p].pair b' ≠ (bookFlips w)[m.1].pair b) →
      obj m (upperFace (bookFlips w)[m.1].order b) = col k ((bookFlips w)[m.1].pair b))
    (slotCol : Fin n → C) (up : Fin n → Bool)
    (hlabel : ∀ p, D.graph.dir (Q.ribbon p) =
        (Sum.elim (fun a => Cell.leaves (bookFlips w)[a.1.1] a.2) up p == Q.forward p) ∧
      D.colouring.ribbon (Q.ribbon p) = Sum.elim (fun a => obj a.1 a.2) slotCol p)
    (k : Fin (bookFlips w).length) {x : Fin (4 * (n + 1)) ⊕ Fin n}
    (hx : ∀ b, x ≠ .inl ((bookFlips w)[k.1].pair b)) {β : D.Branch} {a b z : ℝ}
    (hβ : β.Follows (Cell.stagePath (bookSchedule w) E.margin
      (M.correct E.margin E.seamTime E.seamRoom E.saturation) k.1 x) a b)
    (hz : z ∈ Icc a b) (h01 : z ∈ Icc (0 : ℝ) 1)
    (hwin : |((bookFlips w).length : ℝ) * screenTime E.margin (axisPoint z) - (k.1 + 1 / 2)| ≤
      1 / 10) (side : Bool) :
    (D.colouring.ribbon β.ribbon, β.sign) =
      Cell.stageLabel w col slotCol up (bif side then k.1 + 1 else k.1) x := by
  have h := E.isShownBook
  set hr := bookSchedule w
  rw [h.label_of_follows Q k.isLt.le col obj hloCol hhiCol slotCol up hlabel hβ hz h01
    fun i hi => h.isClear_of_window k (fun b' e => hx b' (by rw [hi, ← e])) hwin]
  cases side with
  | false => rfl
  | true =>
    rcases x with i | y
    · have hne : ∀ b', (bookFlips w)[k.1].pair b' ≠ i := fun b' e => hx b' (congrArg Sum.inl e.symm)
      obtain ⟨⟨a, ha, -⟩, -⟩ := h.isClear_of_window k hne hwin
      have ha' := ha.succ k.isLt hne
      refine Prod.ext ((ha.obj_eq k.isLt.le col obj hloCol hhiCol).symm.trans
        (ha'.obj_eq k.isLt col obj hloCol hhiCol)) ?_
      exact (ha.after_eq hr k.isLt.le).2.symm.trans (ha'.after_eq hr k.isLt).2
    · rfl

/-- **The words beside the germ of a flip of a letter on the screen** from the branches of the band
after it: they are the factors of the entries of the window beside the pair of the flip. -/
theorem Cell.BookScene.letter_flip_words (E : Cell.BookScene M) {A B : Boundary C}
    {D : Diagram A B} (Q : D.ShowsPieces E.curve) (col : ℕ → Fin (4 * (n + 1)) → C)
    (obj : Fin (bookFlips w).length → Fin 4 → C)
    (hloCol : ∀ (k : ℕ) (m : Fin (bookFlips w).length) b, k ≤ m.1 →
      (∀ p (hp : p < (bookFlips w).length) b', k ≤ p → p < m.1 →
        (bookFlips w)[p].pair b' ≠ (bookFlips w)[m.1].pair b) →
      obj m (lowerFace (bookFlips w)[m.1].order b) = col k ((bookFlips w)[m.1].pair b))
    (hhiCol : ∀ (k : ℕ) (m : Fin (bookFlips w).length) b, m.1 < k → k ≤ (bookFlips w).length →
      (∀ p (hp : p < (bookFlips w).length) b', m.1 < p → p < k →
        (bookFlips w)[p].pair b' ≠ (bookFlips w)[m.1].pair b) →
      obj m (upperFace (bookFlips w)[m.1].order b) = col k ((bookFlips w)[m.1].pair b))
    (slotCol : Fin n → C) (up : Fin n → Bool)
    (hlabel : ∀ p, D.graph.dir (Q.ribbon p) =
        (Sum.elim (fun a => Cell.leaves (bookFlips w)[a.1.1] a.2) up p == Q.forward p) ∧
      D.colouring.ribbon (Q.ribbon p) = Sum.elim (fun a => obj a.1 a.2) slotCol p)
    {u v : List (Fin (n - 1) × Bool)} {a : Fin (n - 1) × Bool} (hW : bookWord w = u ++ a :: v)
    {Ew : BookPicture.Strand → List (C × Bool)}
    (hE : ∀ (m : Fin 10), ∀ y ∈ Stages.pictureRow (Stages.windowStep a.2 m),
      (Stages.expandStrand a m y).map (fun x => Cell.stageLabel w col slotCol up
        ((Stages.staticFlips n).length + (9 * u.length + m.1))
        ((Stages.letterStrand u).symm x)) = Ew y)
    {j : Fin 9} {k : Fin (bookFlips w).length}
    (hk : k.1 = (Stages.staticFlips n).length + (9 * u.length + j.1)) {G : StagedGerm D}
    (hG : Cell.IsPlanned G (Cell.windowPlan (Cell.letterPlace a.2 j) a.2))
    (hrib : ∀ m, (G.leg m).ribbon = Q.ribbon (.inl (k, m)))
    (htime : ∀ m t, t ∈ Icc (G.core m).start (G.core m).stop ∨
      t ∈ (G.leg m).time '' Icc G.start (G.stop m) →
        ∃ r ∈ Icc (0 : ℝ) 1, Q.time (.inl (k, m)) r = t)
    {β : Bool ⊕ {x : Stages.PageStrand n // x ∉ range (Stages.legStrand a j)} → D.Branch}
    (hleg : ∀ c, let p := Sum.inl (k, Cell.flipFace (bookFlips w)[k.1].order (true, c))
      (β (.inl c)).ribbon = Q.ribbon p ∧
        ∀ r ∈ Icc (0 : ℝ) 1, (E.curve p r).2.2 = G.rowHeight false 0 →
          Q.time p r ∈ Icc (β (.inl c)).start (β (.inl c)).stop)
    (hside : ∀ x, ∃ lo hi, (β (.inr x)).Follows (Cell.stagePath (bookSchedule w) E.margin
      (M.correct E.margin E.seamTime E.seamRoom E.saturation) k.1
        ((Stages.letterStrand u).symm x.1)) lo hi)
    (hspan : ∀ x, (β x).bottom < G.rowHeight false 0 ∧ G.rowHeight false 0 < (β x).top)
    (h01 : G.rowHeight false 0 ∈ Icc (0 : ℝ) 1)
    (hwin : |((bookFlips w).length : ℝ) * screenTime E.margin (axisPoint (G.rowHeight false 0)) -
      (k.1 + 1 / 2)| ≤ 1 / 10)
    (hQ : D.IsRowOf (G.rowHeight false 0) (β ∘ (Autonomous.flatMap' (Stages.pageExpansion a j true)
      (Stages.bandTop a.2 j true)).get)) :
    G.toGerm.leftWord =
        Autonomous.flatMap' Ew ((BookPicture.letterRow (Cell.letterPlace a.2 j)).take
        (BookPage.flipPlace (Cell.letterPlace a.2 j))) ∧
      G.toGerm.rightWord = Autonomous.flatMap' Ew
        ((BookPicture.letterRow (Cell.letterPlace a.2 j)).drop
          (BookPage.flipPlace (Cell.letterPlace a.2 j) + 2)) := by
  obtain ⟨hf, -⟩ := Cell.letterWindow_eq hW hk
  have hord : (bookFlips w)[k.1].order = (Stages.windowFlip a.2 j).order := by
    rw [hf]
    simp [Stages.Flip.map, Stages.letterFlips, Stages.windowFlip]
  -- the legs are the flipped triangles
  have hpair : ∀ c, Stages.letterStrand u (.inl ((bookFlips w)[k.1].pair c)) =
      Stages.legStrand a j c := fun c => by
    rw [hf]
    simp [Stages.Flip.map, Stages.letterFlips, Stages.windowFlip, Stages.legStrand]
  refine Cell.letter_germ_words a.2 j hG (fun c => ?_) hQ Q (fun m => .inl (k, m)) hrib htime
    (fun c => hord ▸ hleg c) fun y hy hne => ?_
  · exact (Stages.isLaneExpansion_page (k := j) (s := true) (Stages.centres_letter a.1 a.2
      (Stages.turnTime a.2 (j.1 + 1)))).leg c
  have hy' : y ∈ Stages.pictureRow (Stages.windowStep a.2 (Stages.flipStage j true)) :=
    (Stages.perm_outerRow a.2 j true).mem_iff.1 ((Stages.perm_innerRow a.2 j true).mem_iff.1 hy)
  rw [← hE _ y hy', branchFactors, Stages.pageExpansion, List.map_map]
  refine List.map_congr_left fun z hz => ?_
  obtain ⟨r, rfl⟩ := (Stages.legSplit a j).surjective z
  rcases r with c | x
  · exact absurd ((Stages.strandEntry_of_mem a _ hz).symm.trans
      (Stages.strandEntry_legStrand a j true c)) (hne c)
  obtain ⟨lo, hi, hβ⟩ := hside x
  have hs := hspan (.inr x)
  rw [hβ.bottom_eq, hβ.top_eq] at hs
  simp only [comp_apply]
  rw [Equiv.symm_apply_apply, Stages.legSplit_inr]
  rw [E.bystander_label Q col obj hloCol hhiCol slotCol up hlabel k (fun b e => x.2 ⟨b, ?_⟩) hβ
    ⟨hs.1.le, hs.2.le⟩ h01 hwin true]
  · congr 1
    simp [hk, Stages.flipStage]
    omega
  · rw [← hpair, ← e, Equiv.apply_symm_apply]

end Bystander

namespace Presentation

open BookPage TetraSystem Stages
open ReshetikhinTuraev (Component)

attribute [local instance] GModular.neutralBraided TensorCat.Grading.componentRigid

variable {n : ℕ} {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M] [T2Space M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : Component w → G}
  {o : Manifold.Orientation J M} {g : C(M, X)} (P : Presentation φ w t d o g)
  {Cs : Fin (bookLayering w).flips → Set (page n)} {h : ℕ → page n → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) Cs h) {ρ : PathDegree M G}
  {B B' : Set M} (hB : B = ∅) {e : M ≃ₜ M} (he : e '' B = B')
variable {k : Type w''} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)

local instance : PivotalCategoryB (S.grading.component 1).FullSubcategory :=
  (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h

/-- **The labels of a stage of a letter on the screen** are the factors of the entries. -/
theorem stageLabel_windowFactors {j : ℕ} (hj : j < (bookWord w).length)
    (Y : Component w → (S.grading.component 1).FullSubcategory)
    (hfix : ∀ l y, (∃ i, (y : stdSimplex ℝ (Fin 4)) i = 0) →
      e (((bookLayering w).withHeights hh).cellMap P.isBookMap_bookMap l y) =
        ((bookLayering w).withHeights hh).cellMap P.isBookMap_bookMap l y)
    (hρ : P.IsRowLabelled ρ t d) (m : Fin 10) {y : Strand}
    (hy : y ∈ pictureRow (windowStep (bookWord w)[j].2 m)) :
    (expandStrand (bookWord w)[j] m y).map (fun z => Cell.stageLabel w
        (fun q i => ((bookLayering w).withHeights hh).colour
          ((ρ.labelling ((P.system hh hB).map e he)).data c (NeutralBraiding.ofCrossed S)
            fun h => h).obj q i)
        (fun i => Y (Component.mk w i)) (fun _ => false)
        ((staticFlips n).length + (9 * ((bookWord w).take j).length + m.1))
        ((letterStrand ((bookWord w).take j)).symm z)) =
      P.windowFactors hh ρ hB he S c hj (slotFactor S Y j) y := by
  have hK : (staticFlips n).length + (9 * ((bookWord w).take j).length + m.1) =
      letterStart n j + m := by
    rw [List.length_take, min_eq_left hj.le, letterStart]
    omega
  rw [hK]
  exact P.map_stageFactor hh hB he S c hj Y hfix hρ m hy

end Presentation

end DefectTQFT.SurgeryHQFT.OpenBook

end
