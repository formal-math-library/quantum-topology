/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BookTrace
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.PageExcursions
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.RestPicture
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.NeutralTrace
import Canon.Lemmas.TensorCat.GFusion.NonDegenerate

/-!
# The value of the picture of an open book

The picture of a closed open book is the morphism of the book conjugated by the layered braid.
So its ribbon trace in the neutral component is the factor of the flips and the rim times the coloured trace.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.endScalar_bookPicture`: the value.
-/

open Set CategoryTheory MonoidalCategory TensorCat
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open scoped Manifold ContDiff

universe w'' w' v' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Presentation

open BookPage Stages GModular
open PivotalCategoryB (scalarTrace)
open ReshetikhinTuraev (Component)

variable {n : ℕ} {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M] [T2Space M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : Component w → G}
  {o : Manifold.Orientation J M} {g : C(M, X)} (P : Presentation φ w t d o g)
  {C : Fin (bookLayering w).flips → Set (page n)} {h : ℕ → page n → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) C h)
  {k : Type w''} [Field k] {C' : Type u} [Category.{v} C'] [Preadditive C'] [Linear k C']
  [MonoidalCategory C'] [MonoidalPreadditive C'] [MonoidalLinear k C'] [RightRigidCategory C']
  [PivotalCategoryB C']
  (S : BraidedGCrossed k G C') (c : ∀ g, (S.grading.component g).FullSubcategory)
  {ρ : PathDegree M G} (hρ : P.IsRowLabelled ρ t d)

include hρ

/-- **The value of the picture of an open book.** -/
theorem endScalar_bookPicture (hS : S.IsGModular) (hdim : ∀ g, colourDim (k := k) c g ≠ 0)
    (obj : Component w → C') (hobj : ∀ a, S.grading.component 1 (obj a))
    (ht : wordRow d w (slotRow w t) = slotRow w t)
    {A : (S.grading.component 1).FullSubcategory}
    (e : A ≅ pictureObj S c d obj hobj _ (P.stageRow hh ρ 0) (P.isRow_stageRow hh hρ 0)) :
    letI := neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    endScalar k (ribbonTrace (pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso
      pivotalIso_naturality)
      (e.hom ≫ (eqToHom (pictureObj_congr S c d obj hobj _ (P.stageRow_returns hh hρ).2.symm
            (P.isRow_stageRow hh hρ 0) (P.isRow_stageRow hh hρ _)) ≫
          bookPicture S c d obj hobj _
              ((excursion (allLetters n)).map letterCode ++ w.map letterCode) (P.stageRow hh ρ)
              (P.isRow_stageRow hh hρ) (P.isCrossing_excursion_append hh hρ)) ≫ e.inv)) =
      P.bookFactor hh ρ (colourDim (k := k) c) *
        colouredBraidTrace S w t d (leftObj S c d obj) (leftObj_mem S c d obj hobj) ht := by
  have hsph : IsSpherical C' := hS.2.1
  have hlen : (P.stageRow hh ρ 0).blocks.length = n := by
    rw [(P.stageRow_ends hh).1]
    simp [rowOf]
  obtain ⟨E', hX⟩ := exists_excursions_eq_pageBend_comp S c d _ obj hobj hS.1.unit_end
    hS.1.isNonDegenerate hdim (P.stageRow hh ρ) (P.isRow_stageRow hh hρ) hlen
    (P.isCrossing_excursion hh hρ)
  rw [endScalar_ribbonTrace_neutral hS,
    ← P.scalarTrace_book hh S c hρ hS.1.unit_end hS.1.isNonDegenerate hdim obj hobj ht hX]
  have key := closedBookPicture_bookMap S c d obj hobj _
    ((excursion (allLetters n)).map letterCode ++ w.map letterCode) (P.stageRow hh ρ)
    (P.isRow_stageRow hh hρ) (P.isCrossing_excursion_append hh hρ) (P.stageRow_returns hh hρ).2
  rw [← IsIso.eq_comp_inv] at key
  simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc] at key ⊢
  rw [PivotalCategoryB.scalarTrace_comp_comm k]
  have hinv : e.inv.hom ≫ e.hom.hom = 𝟙 _ :=
    congrArg (fun f => f.hom) e.inv_hom_id
  simp only [Category.assoc, hinv, Category.comp_id]
  rw [key, PivotalCategoryB.scalarTrace_comp_comm k]
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end DefectTQFT.SurgeryHQFT.OpenBook.Presentation

end
