/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookStepSaddles

/-!
# The other seven flips of a window as factorisations of two steps

Away from the two saddles each flip of a crossing meets two triangles that follow each other in
the sweep.  Its coupon takes the steps of these triangles to those of the other two triangles on
the same four corners up to a loop, and so does the coupon of the flip undone in the opposite
direction.

## Main results

* `DefectTQFT.BookCells.WindowLabels.factors_m₂` to `factors_m₈`: the seven flips.
* `DefectTQFT.BookCells.WindowLabels.factors_n₂` to `factors_n₈`: the seven flips undone.
-/

open CategoryTheory MonoidalCategory TensorCat Autonomous DefectTQFT.NeutralBraiding
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

universe w w' v u

namespace DefectTQFT.BookCells.WindowLabels

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] (S : BraidedGCrossed k G C) {c : G → C}
  (hc : ∀ g, S.grading.component g (c g))
  (hdim : ∀ g, ∃ a : k, η_ (c g) ((c g)ᘁ : C) ≫ leftEv (c g) = a • 𝟙 (𝟙_ C))
  (L : WindowLabels G)

include hdim in
/-- The third flip, a coupon turned to the left. -/
theorem factors_m₂ :
    TwoFactors (L.m₂ S hc)
      (riseStep S c L.aT L.ap L.pT).map
      (fallStep S c L.aT L.ac L.cT).map
      (before (.ofCrossed S) (fallStep S c L.ap L.ac L.cp).map
        (component_triangle hc L.tri_cp).1 [c L.pT])
      (carry S (P := [c L.ac]) (riseStep S c L.cT L.cp L.pT).map
        (component_path_singleton S (hc L.ac))) := by
  obtain ⟨a, ha⟩ := hdim L.aT
  have h : TwoFactors _ _ _ _ _ := ⟨_, plain_twoSteps
    (colour_turnLeftNeg (.ofCrossed S) (c L.ac) (c L.ap) (c L.aT) (c L.cp)
    (c L.cT) (c L.pT) (component_triangle hc L.tri_cp).1 ha)⟩
  have e := h.right (Category.comp_id (𝟙 _)) (Functor.Monoidal.ε_η (S.action.F L.ac))
  simp only [id_whiskerRight, Category.comp_id] at e
  exact e.congr rfl rfl (before_plain _ _ _ _) (carry_plain S _ _)

include hdim in
/-- The fourth flip, a coupon turned to the left. -/
theorem factors_m₃ :
    TwoFactors (L.m₃ S hc)
      (riseStep S c L.Be L.Bb L.be).map
      (fallStep S c L.Be L.Bq L.qe).map
      (before (.ofCrossed S) (fallStep S c L.Bb L.Bq L.qb).map
        (component_triangle hc L.tri_qb).1 [c L.be])
      (carry S (P := [c L.Bq]) (riseStep S c L.qe L.qb L.be).map
        (component_path_singleton S (hc L.Bq))) := by
  obtain ⟨a, ha⟩ := hdim L.Be
  have h : TwoFactors _ _ _ _ _ := ⟨_, plain_twoSteps
    (colour_turnLeftNeg (.ofCrossed S) (c L.Bq) (c L.Bb) (c L.Be) (c L.qb)
    (c L.qe) (c L.be) (component_triangle hc L.tri_qb).1 ha)⟩
  have e := h.right (Category.comp_id (𝟙 _)) (Functor.Monoidal.ε_η (S.action.F L.Bq))
  simp only [id_whiskerRight, Category.comp_id] at e
  exact e.congr rfl rfl (before_plain _ _ _ _) (carry_plain S _ _)

include hdim in
/-- The fifth flip, a coupon turned to the right. -/
theorem factors_m₄ :
    TwoFactors (L.m₄ S hc)
      (carry S (P := [c L.ac]) (fallStep S c L.ce' L.cb L.be).map
        (component_path_singleton S (hc L.ac)))
      (before (.ofCrossed S) (riseStep S c L.ab L.ac L.cb).map
        (component_triangle hc L.tri_ac').2 [c L.be])
      (riseStep S c L.ae L.ac L.ce').map
      (fallStep S c L.ae L.ab L.be).map := by
  have h02 : S.grading.component (L.ac * L.cb) (c L.ab) := L.tri_ac' ▸ hc L.ab
  obtain ⟨a, ha⟩ := hdim L.cb
  have h : TwoFactors _ _ _ _ _ := ⟨_, plain_twoSteps
    (colour_turnRightNeg (.ofCrossed S) (c L.ac) (c L.ab) (c L.ae) (c L.cb)
    (c L.ce') (c L.be) (component_triangle hc L.tri_ac').1 (component_triangle hc L.tri_ac').2
    S.grading.unit_mem (S.grading.reversedColour_mem (hc L.ac) (hc L.cb) h02) ha)⟩
  have e := h.left (ε (S.action.F L.ac)) (𝟙 _)
  simp only [id_whiskerRight, Category.comp_id] at e
  exact e.congr (carry_plain S _ _) (before_plain _ _ _ _) rfl rfl

include hdim in
/-- The sixth flip, a coupon turned half round. -/
theorem factors_m₅ :
    TwoFactors (L.m₅ S hc)
      (before (.ofCrossed S) (riseStep S c L.qe L.qb L.be).map
        (component_triangle hc L.tri_qb').2 [c L.eT])
      (riseStep S c L.qT L.qe L.eT).map
      (carry S (P := [c L.qb]) (riseStep S c L.bN L.be L.eT).map
        (component_path_singleton S (hc L.qb)))
      (riseStep S c L.qT L.qb L.bN).map := by
  have h02 : S.grading.component (L.qb * L.be) (c L.qe) := L.tri_qb' ▸ hc L.qe
  obtain ⟨a, ha⟩ := hdim L.qe
  have h : TwoFactors _ _ _ _ _ := ⟨_, plain_twoSteps
    (colour_halfTurnedNeg (.ofCrossed S) (c L.qb) (c L.qe) (c L.qT) (c L.be)
    (c L.bN) (c L.eT) (component_triangle hc L.tri_qb').1 (component_triangle hc L.tri_qb').2
    S.grading.unit_mem (S.grading.reversedColour_mem (hc L.qb) (hc L.be) h02) ha)⟩
  have e := h.right (Functor.Monoidal.ε_η (S.action.F L.qb)) (Category.comp_id (𝟙 _))
  simp only [id_whiskerRight, Category.comp_id] at e
  exact e.congr (before_plain _ _ _ _) rfl (carry_plain S _ _) rfl

include hdim in
/-- The seventh flip, a coupon turned to the right. -/
theorem factors_m₆ :
    TwoFactors (L.m₆ S hc)
      (before (.ofCrossed S) (fallStep S c L.ae L.ab L.be).map
        (component_triangle hc L.tri_ae).1 [c L.eT])
      (carry S (P := [c L.ab]) (riseStep S c L.bN L.be L.eT).map
        (component_path_singleton S (hc L.ab)))
      (riseStep S c L.aN L.ae L.eT).map
      (fallStep S c L.aN L.ab L.bN).map := by
  obtain ⟨a, ha⟩ := hdim L.be
  have h : TwoFactors _ _ _ _ _ := ⟨_, plain_twoSteps
    (colour_turnRight (.ofCrossed S) (c L.ab) (c L.ae) (c L.aN) (c L.be)
    (c L.bN) (c L.eT) (component_triangle hc L.tri_ae).1 ha)⟩
  have e := h.left (𝟙 _) (ε (S.action.F L.ab))
  simp only [id_whiskerRight, Category.comp_id] at e
  exact e.congr (before_plain _ _ _ _) (carry_plain S _ _) rfl rfl

include hdim in
/-- The eighth flip, an upright coupon. -/
theorem factors_m₇ :
    TwoFactors (L.m₇ S hc)
      (fallStep S c L.Bp L.Ba L.ap).map
      (carry S (P := [c L.Ba]) (fallStep S c L.ap L.ac L.cp).map
        (component_path_singleton S (hc L.Ba)))
      (fallStep S c L.Bp L.Bn L.cp).map
      (before (.ofCrossed S) (fallStep S c L.Bn L.Ba L.ac).map
        (component_triangle hc L.tri_Bn).1 [c L.cp]) := by
  obtain ⟨a, ha⟩ := hdim L.ap
  have h : TwoFactors _ _ _ _ _ := ⟨_, plain_twoSteps
    (colour_uprightNeg (.ofCrossed S) (c L.Ba) (c L.Bn) (c L.Bp) (c L.ac)
    (c L.ap) (c L.cp) (component_triangle hc L.tri_Bn).1 ha)⟩
  have e := h.left (𝟙 _) (ε (S.action.F L.Ba))
  simp only [id_whiskerRight, Category.comp_id] at e
  exact e.congr rfl (carry_plain S _ _) rfl (before_plain _ _ _ _)

include hdim in
/-- The ninth flip, a coupon turned to the right. -/
theorem factors_m₈ :
    TwoFactors (L.m₈ S hc)
      (before (.ofCrossed S) (fallStep S c L.Bn L.Ba L.ac).map
        (component_triangle hc L.tri_Bn).1 [c L.ce'])
      (carry S (P := [c L.Ba]) (riseStep S c L.ae L.ac L.ce').map
        (component_path_singleton S (hc L.Ba)))
      (riseStep S c L.En L.Bn L.ce').map
      (fallStep S c L.En L.Ba L.ae).map := by
  obtain ⟨a, ha⟩ := hdim L.ac
  have h : TwoFactors _ _ _ _ _ := ⟨_, plain_twoSteps
    (colour_turnRight (.ofCrossed S) (c L.Ba) (c L.Bn) (c L.En) (c L.ac)
    (c L.ae) (c L.ce') (component_triangle hc L.tri_Bn).1 ha)⟩
  have e := h.left (𝟙 _) (ε (S.action.F L.Ba))
  simp only [id_whiskerRight, Category.comp_id] at e
  exact e.congr (before_plain _ _ _ _) (carry_plain S _ _) rfl rfl

/-! ### The flips undone -/

include hdim in
/-- The third flip undone, a coupon turned to the right. -/
theorem factors_n₂ :
    TwoFactors (L.n₂ S hc)
      (before (.ofCrossed S) (fallStep S c L.ap L.ac L.cp).map
        (component_triangle hc L.tri_cp).1 [c L.pT])
      (carry S (P := [c L.ac]) (riseStep S c L.cT L.cp L.pT).map
        (component_path_singleton S (hc L.ac)))
      (riseStep S c L.aT L.ap L.pT).map
      (fallStep S c L.aT L.ac L.cT).map := by
  obtain ⟨a, ha⟩ := hdim L.cp
  have h : TwoFactors _ _ _ _ _ := ⟨_, plain_twoSteps
    (colour_turnRight (.ofCrossed S) (c L.ac) (c L.ap) (c L.aT) (c L.cp)
    (c L.cT) (c L.pT) (component_triangle hc L.tri_cp).1 ha)⟩
  have e := h.left (𝟙 _) (ε (S.action.F L.ac))
  simp only [id_whiskerRight, Category.comp_id] at e
  exact e.congr (before_plain _ _ _ _) (carry_plain S _ _) rfl rfl

include hdim in
/-- The fourth flip undone, a coupon turned to the right. -/
theorem factors_n₃ :
    TwoFactors (L.n₃ S hc)
      (before (.ofCrossed S) (fallStep S c L.Bb L.Bq L.qb).map
        (component_triangle hc L.tri_qb).1 [c L.be])
      (carry S (P := [c L.Bq]) (riseStep S c L.qe L.qb L.be).map
        (component_path_singleton S (hc L.Bq)))
      (riseStep S c L.Be L.Bb L.be).map
      (fallStep S c L.Be L.Bq L.qe).map := by
  obtain ⟨a, ha⟩ := hdim L.qb
  have h : TwoFactors _ _ _ _ _ := ⟨_, plain_twoSteps
    (colour_turnRight (.ofCrossed S) (c L.Bq) (c L.Bb) (c L.Be) (c L.qb)
    (c L.qe) (c L.be) (component_triangle hc L.tri_qb).1 ha)⟩
  have e := h.left (𝟙 _) (ε (S.action.F L.Bq))
  simp only [id_whiskerRight, Category.comp_id] at e
  exact e.congr (before_plain _ _ _ _) (carry_plain S _ _) rfl rfl

include hdim in
/-- The fifth flip undone, a coupon turned to the left. -/
theorem factors_n₄ :
    TwoFactors (L.n₄ S hc)
      (riseStep S c L.ae L.ac L.ce').map
      (fallStep S c L.ae L.ab L.be).map
      (carry S (P := [c L.ac]) (fallStep S c L.ce' L.cb L.be).map
        (component_path_singleton S (hc L.ac)))
      (before (.ofCrossed S) (riseStep S c L.ab L.ac L.cb).map
        (component_triangle hc L.tri_ac').2 [c L.be]) := by
  have h02 : S.grading.component (L.ac * L.cb) (c L.ab) := L.tri_ac' ▸ hc L.ab
  obtain ⟨a, ha⟩ := hdim L.ae
  have h : TwoFactors _ _ _ _ _ := ⟨_, plain_twoSteps
    (colour_turnLeft (.ofCrossed S) (c L.ac) (c L.ab) (c L.ae) (c L.cb)
    (c L.ce') (c L.be) (component_triangle hc L.tri_ac').1 (component_triangle hc L.tri_ac').2
    S.grading.unit_mem (S.grading.reversedColour_mem (hc L.ac) (hc L.cb) h02) ha)⟩
  have e := h.right (Functor.Monoidal.ε_η (S.action.F L.ac)) (Category.comp_id (𝟙 _))
  simp only [id_whiskerRight, Category.comp_id] at e
  exact e.congr rfl rfl (carry_plain S _ _) (before_plain _ _ _ _)

include hdim in
/-- The sixth flip undone, a coupon turned half round. -/
theorem factors_n₅ :
    TwoFactors (L.n₅ S hc)
      (carry S (P := [c L.qb]) (riseStep S c L.bN L.be L.eT).map
        (component_path_singleton S (hc L.qb)))
      (riseStep S c L.qT L.qb L.bN).map
      (before (.ofCrossed S) (riseStep S c L.qe L.qb L.be).map
        (component_triangle hc L.tri_qb').2 [c L.eT])
      (riseStep S c L.qT L.qe L.eT).map := by
  have h02 : S.grading.component (L.qb * L.be) (c L.qe) := L.tri_qb' ▸ hc L.qe
  obtain ⟨a, ha⟩ := hdim L.bN
  have h : TwoFactors _ _ _ _ _ := ⟨_, plain_twoSteps
    (colour_halfTurned (.ofCrossed S) (c L.qb) (c L.qe) (c L.qT) (c L.be)
    (c L.bN) (c L.eT) (component_triangle hc L.tri_qb').1 (component_triangle hc L.tri_qb').2
    S.grading.unit_mem (S.grading.reversedColour_mem (hc L.qb) (hc L.be) h02) ha)⟩
  have e := h.left (ε (S.action.F L.qb)) (𝟙 _)
  simp only [id_whiskerRight, Category.comp_id] at e
  exact e.congr (carry_plain S _ _) rfl (before_plain _ _ _ _) rfl

include hdim in
/-- The seventh flip undone, a coupon turned to the left. -/
theorem factors_n₆ :
    TwoFactors (L.n₆ S hc)
      (riseStep S c L.aN L.ae L.eT).map
      (fallStep S c L.aN L.ab L.bN).map
      (before (.ofCrossed S) (fallStep S c L.ae L.ab L.be).map
        (component_triangle hc L.tri_ae).1 [c L.eT])
      (carry S (P := [c L.ab]) (riseStep S c L.bN L.be L.eT).map
        (component_path_singleton S (hc L.ab))) := by
  obtain ⟨a, ha⟩ := hdim L.aN
  have h : TwoFactors _ _ _ _ _ := ⟨_, plain_twoSteps
    (colour_turnLeftNeg (.ofCrossed S) (c L.ab) (c L.ae) (c L.aN) (c L.be)
    (c L.bN) (c L.eT) (component_triangle hc L.tri_ae).1 ha)⟩
  have e := h.right (Category.comp_id (𝟙 _)) (Functor.Monoidal.ε_η (S.action.F L.ab))
  simp only [id_whiskerRight, Category.comp_id] at e
  exact e.congr rfl rfl (before_plain _ _ _ _) (carry_plain S _ _)

include hdim in
/-- The eighth flip undone, an upright coupon. -/
theorem factors_n₇ :
    TwoFactors (L.n₇ S hc)
      (fallStep S c L.Bp L.Bn L.cp).map
      (before (.ofCrossed S) (fallStep S c L.Bn L.Ba L.ac).map
        (component_triangle hc L.tri_Bn).1 [c L.cp])
      (fallStep S c L.Bp L.Ba L.ap).map
      (carry S (P := [c L.Ba]) (fallStep S c L.ap L.ac L.cp).map
        (component_path_singleton S (hc L.Ba))) := by
  obtain ⟨a, ha⟩ := hdim L.Bn
  have h : TwoFactors _ _ _ _ _ := ⟨_, plain_twoSteps
    (colour_upright (.ofCrossed S) (c L.Ba) (c L.Bn) (c L.Bp) (c L.ac)
    (c L.ap) (c L.cp) (component_triangle hc L.tri_Bn).1 ha)⟩
  have e := h.right (Category.comp_id (𝟙 _)) (Functor.Monoidal.ε_η (S.action.F L.Ba))
  simp only [id_whiskerRight, Category.comp_id] at e
  exact e.congr rfl (before_plain _ _ _ _) rfl (carry_plain S _ _)

include hdim in
/-- The ninth flip undone, a coupon turned to the left. -/
theorem factors_n₈ :
    TwoFactors (L.n₈ S hc)
      (riseStep S c L.En L.Bn L.ce').map
      (fallStep S c L.En L.Ba L.ae).map
      (before (.ofCrossed S) (fallStep S c L.Bn L.Ba L.ac).map
        (component_triangle hc L.tri_Bn).1 [c L.ce'])
      (carry S (P := [c L.Ba]) (riseStep S c L.ae L.ac L.ce').map
        (component_path_singleton S (hc L.Ba))) := by
  obtain ⟨a, ha⟩ := hdim L.En
  have h : TwoFactors _ _ _ _ _ := ⟨_, plain_twoSteps
    (colour_turnLeftNeg (.ofCrossed S) (c L.Ba) (c L.Bn) (c L.En) (c L.ac)
    (c L.ae) (c L.ce') (component_triangle hc L.tri_Bn).1 ha)⟩
  have e := h.right (Category.comp_id (𝟙 _)) (Functor.Monoidal.ε_η (S.action.F L.Ba))
  simp only [id_whiskerRight, Category.comp_id] at e
  exact e.congr rfl rfl (before_plain _ _ _ _) (carry_plain S _ _)

end DefectTQFT.BookCells.WindowLabels
