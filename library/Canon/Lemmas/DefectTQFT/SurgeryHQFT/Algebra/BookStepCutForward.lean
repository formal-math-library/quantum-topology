/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookCutSaddles
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookCutSaddlesTurned
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookCutTurns
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookStepSaddles

/-!
# The forward flips of a window with cut edges

Each of the first four flips of a crossing, with cuts on edges of its window, as a factorisation
of two steps.  A cut on the edge that the flip creates becomes a loop and joins the morphism of
what is left behind; a cut on an edge of both pairs is on the same edge afterwards.

## Main results

* `DefectTQFT.BookCells.WindowLabels.cutFactors_m₁`, `cutFactors_m₀`: the two saddles.
* `DefectTQFT.BookCells.WindowLabels.cutFactors_m₂`, `cutFactors_m₃`: the two turned flips after
  them.
-/

open CategoryTheory MonoidalCategory TensorCat Autonomous DefectTQFT.NeutralBraiding
open Functor.LaxMonoidal

noncomputable section

universe w w' v u

namespace DefectTQFT.BookCells.WindowLabels

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RightRigidCategory C] [PivotalCategoryB C] (S : BraidedGCrossed k G C) {c : G → C}
  (hc : ∀ g, S.grading.component g (c g))
  [IsSpherical C] (hnd : IsNonDegenerate C)
  (L : WindowLabels G)

omit [IsSpherical C] in
/-- The saddle of the second flip makes a loop of the cut edge `bT`. -/
theorem cutFactors_m₁ (κbT : EdgeCut S (c L.bT)) :
    TwoFactors (L.m₁ S hc)
      ((fallStep S c L.aT L.ab L.bT).fallHigh (hc L.ab) κbT).map
      (carry S (P := [c L.ab]) (L.bendStep S).map (component_path_singleton S (hc L.ab)))
      (fallStep S c L.aT L.ac L.cT).map
      (before (.ofCrossed S) (L.openStep S hc).map (component_triangle hc L.tri_ac').2
        [c L.cT]) := by
  have h02 : S.grading.component (L.ac * L.cb) (c L.ab) := L.tri_ac' ▸ hc L.ab
  have h : TwoFactors _ _ _ _ _ := cut_twoSteps (V' := [c L.ab, c L.bT])
    (W := [c L.ab, ((c L.cb)ᘁ : C), c L.cT])
    (carry_behind_cut S (component_path_singleton S (hc L.ab))
      (cut_saddle (.ofCrossed S) (c L.ac) (c L.ab) (c L.aT) (c L.cb) (c L.cT) (c L.bT)
        (component_triangle hc L.tri_ac').1 (component_triangle hc L.tri_ac').2
        S.grading.unit_mem (S.grading.reversedColour_mem (hc L.ac) (hc L.cb) h02) κbT.map))
  have e := h.left (𝟙 _) (ε (S.action.F L.ab))
  simp only [id_whiskerRight, Category.comp_id] at e
  exact e.congr rfl (carry_plain S _ _) rfl (before_plain _ _ _ _)

include hnd in
/-- The saddle of the first flip, turned half round, makes a loop of the cut edge `Bc`; a cut of
`Be` stays. -/
theorem cutFactors_m₀ (κBc : EdgeCut S (c L.Bc)) (κBe : EdgeCut S (c L.Be)) :
    TwoFactors (L.m₀ S hc)
      (before (.ofCrossed S) (L.shutStep S hc).map (component_triangle hc L.tri₄).1 [c L.ce'])
      (((riseStep S c L.Be L.Bc L.ce').riseHigh κBe).riseLow κBc).map
      (carry S (P := [c L.Bb]) (L.closeStep S).map (component_path_singleton S (hc L.Bb)))
      ((riseStep S c L.Be L.Bb L.be).riseHigh κBe).map := by
  have h02 : S.grading.component (L.Bc * L.cb) (c L.Bb) := L.tri₄ ▸ hc L.Bb
  have t := S.grading.turn_mem (hc L.Bc) (hc L.cb) h02
  have h : TwoFactors _ _ _ _ _ := cut_twoSteps
    (cut_saddleTurned (.ofCrossed S) (c L.Bc) (c L.Bb) (c L.Be) (c L.cb) (c L.ce') (c L.be)
      (component_triangle hc L.tri₄).1 (component_triangle hc L.tri₄).2
      S.grading.unit_mem (S.grading.reversedColour_mem (hc L.Bc) (hc L.cb) h02)
      hnd t.1 t.2.1 t.2.2 κBc.map)
  have e := (h.right (Functor.Monoidal.ε_η (S.action.F L.Bb)) (Category.comp_id (𝟙 _))).postCut
    (cutEdge κBe.map [])
  simp only [id_whiskerRight, Category.comp_id] at e
  exact e.moveBack.congr (before_plain _ _ _ _) rfl (carry_plain S _ _) rfl

omit [IsSpherical C] in
/-- The fourth flip makes a loop of the cut edge `Be`. -/
theorem cutFactors_m₃ (κBe : EdgeCut S (c L.Be)) :
    TwoFactors (L.m₃ S hc) ((riseStep S c L.Be L.Bb L.be).riseHigh κBe).map
      (fallStep S c L.Be L.Bq L.qe).map
      (before (.ofCrossed S) (fallStep S c L.Bb L.Bq L.qb).map (component_triangle hc L.tri_qb).1
        [c L.be])
      (carry S (P := [c L.Bq]) (riseStep S c L.qe L.qb L.be).map
        (component_path_singleton S (hc L.Bq))) := by
  have h : TwoFactors _ _ _ _ _ := cut_twoSteps
    (cut_turnLeftNeg (.ofCrossed S) (c L.Bq) (c L.Bb) (c L.Be) (c L.qb) (c L.qe) (c L.be)
      (component_triangle hc L.tri_qb).1 κBe.map)
  have e := h.right (Category.comp_id (𝟙 _)) (Functor.Monoidal.ε_η (S.action.F L.Bq))
  simp only [id_whiskerRight, Category.comp_id] at e
  exact e.congr rfl rfl (before_plain _ _ _ _) (carry_plain S _ _)

omit [IsSpherical C] in
/-- The third flip makes a loop of the cut edge `aT`. -/
theorem cutFactors_m₂ (κaT : EdgeCut S (c L.aT)) :
    TwoFactors (L.m₂ S hc) ((riseStep S c L.aT L.ap L.pT).riseHigh κaT).map
      (fallStep S c L.aT L.ac L.cT).map
      (before (.ofCrossed S) (fallStep S c L.ap L.ac L.cp).map (component_triangle hc L.tri_cp).1
        [c L.pT])
      (carry S (P := [c L.ac]) (riseStep S c L.cT L.cp L.pT).map
        (component_path_singleton S (hc L.ac))) := by
  have h : TwoFactors _ _ _ _ _ := cut_twoSteps
    (cut_turnLeftNeg (.ofCrossed S) (c L.ac) (c L.ap) (c L.aT) (c L.cp) (c L.cT) (c L.pT)
      (component_triangle hc L.tri_cp).1 κaT.map)
  have e := h.right (Category.comp_id (𝟙 _)) (Functor.Monoidal.ε_η (S.action.F L.ac))
  simp only [id_whiskerRight, Category.comp_id] at e
  exact e.congr rfl rfl (before_plain _ _ _ _) (carry_plain S _ _)

end DefectTQFT.BookCells.WindowLabels

end
