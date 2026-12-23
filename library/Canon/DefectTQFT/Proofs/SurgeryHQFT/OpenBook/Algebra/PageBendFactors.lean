/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.CutPageMono
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookRunAbsorbs

/-!
# What absorbs all cuts factors through the bent contraction

If a morphism of the objects of a page turns the page with all cuts into the page, then after the
near side is bent round it is the bent contraction followed by some morphism, since the bent page
with all cuts is a split monomorphism.

## Main results

* `DefectTQFT.BookPage.exists_eq_pageBend_comp`: a morphism that absorbs all cuts.
-/

open CategoryTheory MonoidalCategory TensorCat Autonomous
open Functor.OplaxMonoidal
open DefectTQFT.BookCells DefectTQFT.NeutralBraiding
open DefectTQFT.BookCells.Run (Absorbs)
open CategoryTheory.PivotalCategoryB (scalarDim)

noncomputable section

universe w w' v u

namespace DefectTQFT.BookCells

/-- A morphism of the objects after which a bent cell that splits is a bent second cell. -/
theorem exists_eq_bend_comp {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {U U' A B X Y Z W R : C} (η' : 𝟙_ C ⟶ U' ⊗ U) {φ : U ⊗ A ⟶ (X ⊗ W) ⊗ R}
    {ψ : U ⊗ B ⟶ (Y ⊗ W) ⊗ R} {g : A ⟶ B} {τ : X ⟶ Y} (e : U ◁ g ≫ ψ = φ ≫ τ ▷ W ▷ R)
    [IsSplitMono (bend η' ψ)] {f : X ⟶ Z} (hf : IsIso f) :
    ∃ E, g = bend η' (φ ≫ f ▷ W ▷ R) ≫ E := by
  have e' := congrArg (bend η') e
  rw [bend_whiskerLeft, bend_comp] at e'
  refine ⟨U' ◁ inv f ▷ W ▷ R ≫ U' ◁ τ ▷ W ▷ R ≫ retraction (bend η' ψ), ?_⟩
  rw [bend_comp, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight,
    ← comp_whiskerRight, IsIso.hom_inv_id]
  simp only [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [← reassoc_of% e', IsSplitMono.id, Category.comp_id]

end DefectTQFT.BookCells

namespace DefectTQFT.BookPage

variable {k : Type w} [Field k] {G : Type w'} [Group G] {ι : Type} {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)
  (d : ι → G) (r : Rim G) {last : G} (obj : ι → C)
  (hobj : ∀ a, S.grading.component 1 (obj a))

/-- What a sweep of the slots leaves is what the moved objects are, up to units. -/
theorem isIso_tailFront : ∀ (u ut : G) (l : List (Block G ι)) (h : IsRowFrom d r last u ut l),
    IsIso (tailFront S c d r obj hobj u ut l h)
  | _, _, [], _ =>
    IsIso.comp_isIso' (whiskerRight_isIso (η (S.action.F r.bg)) _) (Iso.isIso_hom _)
  | _, _, s :: l, h =>
    have := isIso_tailFront s.leg s.behindTop l h.2.2.2
    IsIso.comp_isIso' (whiskerRight_isIso (η (S.action.F s.leg)) _) (IsIso.comp_isIso' (Iso.isIso_hom _)
      (@whiskerLeft_isIso _ _ _ _ _ _ _ (IsIso.comp_isIso' (Iso.isIso_hom _)
        (IsIso.comp_isIso' (Iso.isIso_hom _) (IsIso.comp_isIso'
          (whiskerRight_isIso (η (S.action.F (nextLeg r l))) _)
          (IsIso.comp_isIso' (Iso.isIso_hom _) this))))))

variable (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
  (hdim : ∀ g, scalarDim k (col S c g) ≠ 0)

include hunit hdim

/-- **A morphism that absorbs all cuts factors through the bent contraction.** -/
theorem exists_eq_pageBend_comp (R : Row G ι) (h : IsRow d r R)
    {g : pageObj d r S c obj hobj R h ⟶ pageObj d r S c obj hobj R h}
    (A : Absorbs (𝟙_ C) (cutPage S c (coevCut S c) d r obj hobj allCuts R h)
      (pageRun d r S c obj hobj R h) g) :
    ∃ E, g = pageBend S c d r obj hobj R h ≫ E := by
  obtain ⟨e, e', τ, hτ⟩ := A
  have := isSplitMono_bend_cutPage S c hunit hdim d r obj hobj R h
  obtain ⟨E, hE⟩ := exists_eq_bend_comp (nearCoev S c r) hτ
    (IsIso.comp_isIso' (Iso.isIso_hom (λ_ _)) (IsIso.comp_isIso' (Iso.isIso_hom (λ_ _))
      (IsIso.comp_isIso' (whiskerRight_isIso (η (S.action.F (nextLeg r R.blocks))) _)
        (IsIso.comp_isIso' (Iso.isIso_hom (λ_ _))
          (isIso_tailFront S c d r obj hobj r.bw r.wt R.blocks h.2)))))
  refine ⟨E ≫ eqToHom e'.symm, ?_⟩
  have hg : g = (eqToHom e ≫ g ≫ eqToHom e') ≫ eqToHom e'.symm := by simp
  rw [hg, hE, Category.assoc]
  rfl

end DefectTQFT.BookPage

end
