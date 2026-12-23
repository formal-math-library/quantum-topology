/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.BookSetting
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LetterBook

/-!
# The value of a diagram of a book from the values of its slabs

With rows at the cuts between the letters, the values of the slabs of the letters and of the part
at rest above them give the diagrams on the screens of a book the value of the picture of the book.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.HasLetterSlabs`: each letter has the value of its picture.
* `FieldTheoryResults.SurgeryHQFT.HasRestSlab`: the part at rest has the value of the static picture.

## Main results

* `FieldTheoryResults.SurgeryHQFT.hasBookValues_of_slabs`: the values of the diagrams.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB RibbonGraphB.Diagram DGGPR
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open DefectTQFT DefectTQFT.GModular DefectTQFT.SurgeryHQFT
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.BookPage
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookLayering bookFlips bookWord excursion allLetters)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears WindowPlan)
open ReshetikhinTuraev (Component)
open scoped Manifold ContDiff

universe w' v' v

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {k : Type v} [Field k] {G : Type w'} [Group G] {C : Type (v + 1)}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  {X : Type v'} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* G}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {g : C(V.carrier, X)}
  {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : Component w → G}

/-- **The letters of a book have their values**: for a small slack, the slab of each letter
between the cuts above and below it has the value of the picture of the letter. -/
def HasLetterSlabs (S : BraidedGCrossed k G C) (hS : S.IsGModular)
    (c : ∀ g, (S.grading.component g).FullSubcategory)
    (P : OpenBook.Presentation φ w t d V.orientation g)
    (hB : (𝓡∂ (2 + 1)).boundary V.carrier = ∅) {ρ : PathDegree V.carrier G}
    (hρ : P.IsRowLabelled ρ t d) (s : BookShears w)
    (plan : Fin (bookFlips w).length → WindowPlan) : Prop :=
  letI := neutralBraided S
  letI := S.grading.componentRigid
  letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  ∃ δ > 0, ∀ K : BookSetting S c P hB ρ s plan, K.slack ≤ δ →
    ∀ j (hj : j < (bookWord w).length) (R R' : K.drawing.diagram.Row),
      R.height = cutHeight K.drawing.levels (j + 1) → R'.height = cutHeight K.drawing.levels j →
      ∀ hc : IsCrossing d (rimOf (P.rowEdge K.isHeights ρ)) (letterCode (bookWord w)[j])
        (P.stageRow K.isHeights ρ j) (P.stageRow K.isHeights ρ (j + 1)),
        HasSignedValue (isModular_neutral hS).1.2 K.drawing.diagram K.windows
          K.drawing.levels.levels (BookPage.labelObj S) R R'
          (letterPictureMap S c d K.obj K.obj_mem (rimOf (P.rowEdge K.isHeights ρ))
            (letterCode (bookWord w)[j]) (P.stageRow K.isHeights ρ j)
            (P.stageRow K.isHeights ρ (j + 1)) (P.isRow_stageRow K.isHeights hρ j)
            (P.isRow_stageRow K.isHeights hρ (j + 1)) hc)

/-- **The part at rest has its value**: for a small slack, the slab above the letters has the
value of the static picture. -/
def HasRestSlab (S : BraidedGCrossed k G C) (hS : S.IsGModular)
    (c : ∀ g, (S.grading.component g).FullSubcategory)
    (P : OpenBook.Presentation φ w t d V.orientation g)
    (hB : (𝓡∂ (2 + 1)).boundary V.carrier = ∅) {ρ : PathDegree V.carrier G}
    (hρ : P.IsRowLabelled ρ t d) (s : BookShears w)
    (plan : Fin (bookFlips w).length → WindowPlan) : Prop :=
  letI := neutralBraided S
  letI := S.grading.componentRigid
  letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  ∃ δ > 0, ∀ K : BookSetting S c P hB ρ s plan, K.slack ≤ δ →
    ∀ R T : K.drawing.diagram.Row, R.height = cutHeight K.drawing.levels 0 → T.height = 1 →
      HasSignedValue (isModular_neutral hS).1.2 K.drawing.diagram K.windows
        K.drawing.levels.levels (BookPage.labelObj S) R T
        (staticPicture S c d K.obj K.obj_mem (rimOf (P.rowEdge K.isHeights ρ))
          (P.stageRow K.isHeights ρ 0) (P.isRow_stageRow K.isHeights hρ 0))

-- The value of the drawing is large: unfolding the setting takes more than the default.
set_option maxHeartbeats 400000 in
/-- **The diagrams of a book have the values of its picture when their slabs do.** -/
theorem hasBookValues_of_slabs (S : BraidedGCrossed k G C) (hS : S.IsGModular)
    (c : ∀ g, (S.grading.component g).FullSubcategory)
    (P : OpenBook.Presentation φ w t d V.orientation g)
    (hB : (𝓡∂ (2 + 1)).boundary V.carrier = ∅) {ρ : PathDegree V.carrier G}
    (hρ : P.IsRowLabelled ρ t d) (s : BookShears w)
    (plan : Fin (bookFlips w).length → WindowPlan)
    (hletters : HasLetterSlabs S hS c P hB hρ s plan)
    (hrest : HasRestSlab S hS c P hB hρ s plan) : HasBookValues S hS c P hB hρ s plan := by
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  obtain ⟨δ, hδ, hletters⟩ := hletters
  obtain ⟨δ₁, hδ₁, hrest⟩ := hrest
  obtain ⟨δ₂, hδ₂, hcut⟩ := exists_pos_drawingWindows w
    (S.grading.component 1).FullSubcategory (isModular_neutral hS).1.2
  refine ⟨min δ (min δ₁ δ₂), lt_min hδ (lt_min hδ₁ hδ₂),
    fun slack Ch hslack E Cs h hh e he hfix col B hplan => ?_⟩
  obtain ⟨hrows, W, -, hwin, hdouble, hLW, hreg, hplaque⟩ :=
    hcut (hslack.trans ((min_le_right _ _).trans (min_le_right _ _))) B
  let K : BookSetting S c P hB ρ s plan :=
    ⟨slack, Ch, E, Cs, h, hh, e, he, hfix, col, B, hplan, _, hwin, hrows⟩
  choose R hR using K.exists_cutRow
  obtain ⟨T, hT⟩ := K.exists_topRow
  obtain ⟨hbot, hmid, hlt⟩ := K.cutRow_spec R hR
  have hlen : ((excursion (allLetters n)).map letterCode ++ w.map letterCode).length =
      (bookWord w).length := by
    simp [bookWord]
  exact BookPage.exists_presentedVal_bookPicture (hobj := K.obj_mem) c K.obj B.front B.centred
    B.passage hdouble B.levels.levels_finite B.levels.levels_subset hLW hreg hplaque _
    (P.stageRow hh ρ) (P.isRow_stageRow hh hρ) (P.isCrossing_excursion_append hh hρ)
    (P.stageRow_returns hh hρ).2 R T hT (hlen ▸ hbot) (fun j hj => hmid j (hlen ▸ hj))
    (fun j hj => hlt j (hlen ▸ hj))
    (P.hasSignedValue_letters hh S c hρ R (fun j hj => hletters K (hslack.trans (min_le_left _ _))
      j hj (R (j + 1)) (R j) (hR _) (hR j)) (P.isCrossing_excursion_append hh hρ))
    (hrest K (hslack.trans ((min_le_right _ _).trans (min_le_left _ _))) (R 0) T (hR 0) hT)

end FieldTheoryResults.SurgeryHQFT

end
