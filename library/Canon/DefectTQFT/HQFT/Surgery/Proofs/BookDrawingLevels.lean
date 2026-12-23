/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.BookDrawing
import Canon.DefectTQFT.HQFT.Surgery.Proofs.BookLevelWindows

/-!
# The levels and windows of a labelled diagram on the screen of a book

For moves within a small slack a diagram on the screen of a book has rows at all its levels and
windows inside its slabs that hold all double points and meet no level, so that its value can be
cut at the levels.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_pos_drawingWindows`: the rows and windows.
-/

open Set CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookFlips)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene IsWindowCut)

universe v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))
  (Cat : Type u) [Category.{v} Cat] [MonoidalCategory Cat] [RightRigidCategory Cat]

/-- **Rows and windows for cutting a diagram on the screen of a book at its levels**: for one
bound on the slack every level has its row, and windows inside the slabs hold all double points,
cut each germ at the levels and meet none; no level has a horizontal point or a coupon. -/
theorem exists_pos_drawingWindows [Preadditive Cat] [MonoidalPreadditive Cat]
    [BraidedCategory Cat] {θ : 𝟭 Cat ≅ 𝟭 Cat} (hθ : TensorCat.IsRibbon θ) :
    ∃ δ > 0, ∀ {s : BookShears w} {slack : ℝ} {C : BookChoices s slack}, slack ≤ δ →
      ∀ {E : BookScene C} {obj : Fin (bookFlips w).length → Fin 4 → Cat}
        {coupon : Fin (bookFlips w).length → Arrow Cat} {slotCol : Fin n → Cat}
        {A : Boundary Cat} (B : BookDrawing E obj coupon slotCol A),
      (∀ k i, ∃ R : B.diagram.Row, R.height = B.levels.level k i) ∧
      ∃ W : BookLevels.Slab (bookFlips w).length → Finset (ℝ × ℝ),
        (∀ t, ∀ x ∈ W t, Icc x.1 x.2 ⊆ Ioo (B.levels.slabLo t) (B.levels.slabHi t)) ∧
        (∀ k, IsWindowCut (B.germ k) (B.plan k) (Finset.univ.biUnion W) B.levels.levels) ∧
        (∀ r r', ∀ a ∈ Icc (0 : ℝ) 1, ∀ a' ∈ Icc (0 : ℝ) 1,
          (B.diagram.strand r a).2 = (B.diagram.strand r' a').2 → (r, a) ≠ (r', a') →
            ∃ x ∈ Finset.univ.biUnion W, (B.diagram.strand r a).2.2 ∈ Ioo x.1 x.2) ∧
        (∀ z ∈ B.levels.levels, ∀ x ∈ Finset.univ.biUnion W, z ∉ Icc x.1 x.2) ∧
        (∀ r, ∀ a ∈ Icc (0 : ℝ) 1, (B.diagram.strand r a).2.2 ∈ B.levels.levels →
          (deriv (B.diagram.strand r) a).2.2 ≠ 0) ∧
        ∀ c, ∀ q ∈ unitSquare, (B.diagram.plaque c q).2.2 ∉ B.levels.levels := by
  obtain ⟨δ, hδ, hrows⟩ := exists_pos_outerRows (C' := Cat) hθ w
  refine ⟨δ, hδ, fun {s slack C} hslack {E obj coupon slotCol A} B => ?_⟩
  have houter : ∀ k i, i = 0 ∨ i = 11 →
      ∃ R : B.diagram.Row, R.height = (BookScene.germLevels B.isGerm).level k i := by
    intro k i hi
    have hR := hrows hslack B.shows B.front.annular (fun k => ⟨_, B.plannedLines k⟩)
      B.couponEquiv.surjective B.plaque k
    rcases hi with rfl | rfl
    · obtain ⟨R, hR⟩ := hR true
      refine ⟨R, hR.trans (congrArg (timeHeight E.margin) ?_)⟩
      rw [outward, if_pos rfl, one_mul]
    · obtain ⟨R, hR⟩ := hR false
      refine ⟨R, hR.trans (congrArg (timeHeight E.margin) ?_)⟩
      rw [outward, if_neg Bool.false_ne_true, neg_one_mul]
  obtain ⟨W, hin, hd, hcut, hc⟩ := BookScene.exists_bookWindows B.isGerm houter B.forward_leg
    B.plaque B.legs B.front B.centred B.centred
  refine ⟨BookScene.exists_rowAtLevel B.isGerm houter, W, hin, hcut, B.levels.exists_window hd,
    fun z hz x hx => B.levels.windows_notMem hin hz hx, fun r a ha hm => ?_,
    fun c q hq => B.levels.plaque_notMem hc c q hq⟩
  obtain ⟨⟨k, i⟩, e⟩ := hm
  exact BookLevels.ofGerms_deriv_ne_zero E.margin_le B.germ (fun k => (B.isGerm k).centre_snd)
    (fun k => (B.isGerm k).scale_snd) (fun k => (B.isGerm k).edge_lt)
    (fun k d hd' r s hs hm' =>
      E.isShownBook.deriv_height_ne_zero_outer B.shows B.front.annular k d hd' r s hs hm')
    k i r a ha e.symm

end FieldTheoryResults.SurgeryHQFT

end
