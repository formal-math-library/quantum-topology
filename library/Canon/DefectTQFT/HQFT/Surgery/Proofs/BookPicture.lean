/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.BookDrawing
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookBeside
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookClosure
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookFraming
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookPlans
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookShown
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.SeamColours

/-!
# The values of the diagrams of an open book

For shears, plans and a small slack the screen of an open book shows its labelled dual graph and
the closed braid in diagrams with germs in all windows.  These diagrams should have the value of
the picture of the book.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.HasBookValues`: the values of the diagrams on the screens of a book.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB DGGPR
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open DefectTQFT DefectTQFT.GModular DefectTQFT.SurgeryHQFT
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.BookPage
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookLayering bookFlips bookWord bookSchedule rowTable
  excursion allLetters)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene IsBookPlan
  HasPlannedLines WindowPlan IsStraightening slope)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (centres)
open ReshetikhinTuraev (Component)
open scoped Manifold ContDiff Real

universe w' v' v

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {k : Type v} [Field k] {G : Type w'} [Group G] {C : Type (v + 1)}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  {X : Type v'} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* G}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {g : C(V.carrier, X)}
  {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : Component w → G}

/-- **The diagrams on the screens of a book have the value of its picture**: for shears and plans
of the windows and all small slacks, the diagram of every colouring of the components by simple
objects of the neutral component has, between the objects of its first row, the value of the
picture of the book with the duals of these objects at the slots. -/
def HasBookValues (S : BraidedGCrossed k G C) (hS : S.IsGModular)
    (c : ∀ g, (S.grading.component g).FullSubcategory)
    (P : OpenBook.Presentation φ w t d V.orientation g)
    (hB : (𝓡∂ (2 + 1)).boundary V.carrier = ∅) {ρ : PathDegree V.carrier G}
    (hρ : P.IsRowLabelled ρ t d) (s : BookShears w)
    (plan : Fin (bookFlips w).length → WindowPlan) : Prop :=
  letI := neutralBraided S
  letI := S.grading.componentRigid
  letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  ∃ δ > 0, ∀ (slack : ℝ) (Ch : BookChoices s slack), slack ≤ δ → ∀ (E : BookScene Ch)
    (Cs : Fin (bookLayering w).flips → Set (page n)) (h : ℕ → page n → ℝ)
    (hh : IsHeights (fun j => (bookLayering w).quad j '' innerSquare) Cs h)
    (e : V.carrier ≃ₜ V.carrier)
    (he : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier),
    (∀ l y, (∃ i, (y : stdSimplex ℝ (Fin 4)) i = 0) →
      e (((bookLayering w).withHeights hh).cellMap P.isBookMap_bookMap l y) =
        ((bookLayering w).withHeights hh).cellMap P.isBookMap_bookMap l y) →
    ∀ (col : Component w → TensorCat.SimpleClass (S.grading.component 1).FullSubcategory)
      (B : BookDrawing E
        (fun m j => ((ρ.labelling ((P.system hh hB).map e he)).data c
          (NeutralBraiding.ofCrossed S) fun h => h).obj (m, j))
        (fun m => Arrow.mk (((ρ.labelling ((P.system hh hB).map e he)).data c
          (NeutralBraiding.ofCrossed S) fun h => h).coupon m))
        (fun i => (col (Component.mk w i)).out)
        (Coordinates.seamBoundary (P.seamColour hh hB he
          ((ρ.labelling ((P.system hh hB).map e he)).data c (NeutralBraiding.ofCrossed S)
            fun h => h) fun a => (col a).out))),
      B.plan = plan →
      let obj : Component w → C := fun a => ((col a).out.objᘁ : C)
      let hobj : ∀ a, S.grading.component 1 (obj a) := fun a =>
        S.grading.rightDual_mem (col a).out.property
      ∃ eA : (Coordinates.seamBoundary (P.seamColour hh hB he
          ((ρ.labelling ((P.system hh hB).map e he)).data c (NeutralBraiding.ofCrossed S)
            fun h => h) fun a => (col a).out)).evalObj ≅
          pictureObj S c d obj hobj (rimOf (P.rowEdge hh ρ)) (P.stageRow hh ρ 0)
            (P.isRow_stageRow hh hρ 0),
        B.diagram.presentedVal (isModular_neutral hS).1.2 B.centred B.centred =
          eA.hom ≫ (eqToHom (pictureObj_congr S c d obj hobj _
              (P.stageRow_returns hh hρ).2.symm (P.isRow_stageRow hh hρ 0)
              (P.isRow_stageRow hh hρ _)) ≫
            bookPicture S c d obj hobj _
              ((excursion (allLetters n)).map letterCode ++ w.map letterCode) (P.stageRow hh ρ)
              (P.isRow_stageRow hh hρ) (P.isCrossing_excursion_append hh hρ)) ≫ eA.inv

end FieldTheoryResults.SurgeryHQFT

end
