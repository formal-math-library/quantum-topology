/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.CutPageRules
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.FlipPairs

/-!
# The excursions at rest of a row with one slot absorb its cuts

A row with one slot has eight edges that may be cut.  Each of the eight excursions at rest absorbs
one of these cuts, once those absorbed before it are trivial, so all of them together absorb all.

## Main definitions

* `DefectTQFT.BookPage.onePage`: the sweep of a row with one slot, with eight flags.

## Main results

* `DefectTQFT.BookPage.lowRight_absorbs`, `highLeft_absorbs`, `sideLeft_absorbs`,
  `lowLeft_absorbs`, `sideRight_absorbs`, `highRight_absorbs`, `leftCorner_absorbs_one`,
  `rightCorner_absorbs_one`: one excursion each.
* `DefectTQFT.BookPage.staticMap_absorbs_one`: all of them.
-/

open CategoryTheory MonoidalCategory TensorCat
open DefectTQFT.BookCells DefectTQFT.NeutralBraiding

noncomputable section

universe w w' v u

namespace DefectTQFT.BookPage

variable {k : Type w} [Field k] {G : Type w'} [Group G] {ι : Type} {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)
  (hdim : ∀ g, ∃ a : k, η_ (col S c g) ((col S c g)ᘁ : C) ≫ leftEv (col S c g) = a • 𝟙 (𝟙_ C))

section OneSlot

variable (κ : ∀ g, EdgeCut S (col S c g)) {d : ι → G} {r : Rim G} {last : G} {s : Block G ι}
  (obj : ι → C) (hobj : ∀ a, S.grading.component 1 (obj a))
  (h : IsRow d r (⟨[s], last⟩ : Row G ι))

/-- The sweep of a row with one slot, with a flag for each of its cuts. -/
abbrev onePage (corner gap top behindTop low high gap' top' : Bool) :
    Run [col S c r.bv, col S c r.vw, col S c r.wt]
      [col S c r.bg, col S c r.gf, col S c r.ft] :=
  cutPage S c κ d r obj hobj
    ⟨corner, gap, top, fun _ => ⟨behindTop, low, high, gap', top'⟩⟩ ⟨[s], last⟩ h

include hdim in
/-- The excursion below on the right absorbs the cut below the slot on the right. -/
theorem lowRight_absorbs (b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : Bool) :
    Run.Absorbs (𝟙_ C) (onePage S c κ obj hobj h b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇)
      (onePage S c κ obj hobj h b₀ b₁ b₂ b₃ b₄ false b₆ b₇)
      (lowRight S c obj hobj h) := by
  let N := NeutralBraiding.ofCrossed S
  let x := col S c
  have hR := faceDual_mem S c (mul_one s.leg).symm
  have hF := face_mem S c (show s.leg = r.bg * last from h.2.2.2.2.1)
  have t := (((middleBack_cut S c hdim (lowRightTetra r s last) (mul_inv_cancel_left _ _).symm
      (cutAt S c κ b₅ s.leg)).preCut (cutEdge (cutAt S c κ b₄ s.leg).map [x 1])).postCut
    (cutCarry S (cutEdge (cutAt S c κ b₆ last).map [])
      (component_path_singleton S (c r.bg).property))).beforeEdges N hR hF hR hF [x s.behindTop]
  have t' := t.similar (.refl _) (.refl _)
    (((Step.sim_riseHigh_trivial (riseStep S x s.leg s.leg 1) (cutAt S c κ false s.leg)
      rfl).preCut _).before N hR _) (.refl _)
  exact ((((((t'.absorbs _).cons _).cons _).cons _).cons _).cons _)

include hdim in
/-- The excursion above on the left absorbs the cut to the top before the slot. -/
theorem highLeft_absorbs (b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : Bool) :
    Run.Absorbs (𝟙_ C) (onePage S c κ obj hobj h b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇)
      (onePage S c κ obj hobj h b₀ b₁ false b₃ b₄ b₅ b₆ b₇)
      (highLeft S c obj hobj h) := by
  let x := col S c
  have hp := path_mem S c s.leg
  have t := (((middleBack_cut S c hdim (highLeftTetra d r s) (mul_inv_cancel_left _ _).symm
      (cutAt S c κ b₂ s.top)).postCut
    (cutCarry S (cutEdge (cutAt S c κ b₃ s.behindTop).map [])
      (component_path_singleton S (c (d s.lab)).property)))).carryEdges S (P := [x s.leg]) hp
  have t' := t.similar (.refl _) (.refl _)
    ((Step.sim_riseHigh_trivial (riseStep S x s.top s.gap r.wt) (cutAt S c κ false s.top)
      rfl).carry S hp) (.refl _)
  exact (((t'.absorbs _).cons _).cons _)

omit [MonoidalLinear k C] [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- The two edges of the left corner have the degree of the leg. -/
theorem corner_path_mem :
    S.grading.component s.leg (path [col S c r.bv, col S c (r.bv⁻¹ * s.leg)]) := by
  have := path_mem_cons S (c r.bv).property (path_mem S c (r.bv⁻¹ * s.leg))
  rwa [mul_inv_cancel_left] at this

include hdim in
/-- The left corner flip, a cut across the first gap on it. -/
theorem leftDown (K : EdgeCut S (col S c s.gap)) :
    TwoFactors (positiveLeft S c (leftTetra r s.leg s.gap) (mul_inv_cancel_left _ _).symm)
      (before (.ofCrossed S) (riseStep S (col S c) r.bw r.bv r.vw).map (faceDual_mem S c h.1)
        [col S c r.wt])
      (before (.ofCrossed S)
        ((fallStep S (col S c) r.bw s.leg s.gap).fallHigh (c s.leg).property K).map
        (face_mem S c h.2.1) [col S c r.wt])
      (carry S (P := [col S c r.bv])
        (before (.ofCrossed S) (fallStep S (col S c) r.vw (r.bv⁻¹ * s.leg) s.gap).map
          (face_mem S c (vw_eq h)) [col S c r.wt]) (path_mem S c r.bv))
      (before (.ofCrossed S)
        (postCut (before (.ofCrossed S)
            (riseStep S (col S c) s.leg r.bv (r.bv⁻¹ * s.leg)).map
            (faceDual_mem S c (mul_inv_cancel_left _ _).symm) [col S c s.gap])
          (cutCarry S (cutEdge K.map []) (component_path_singleton S (c s.leg).property)))
        (faceDual_mem S c (mul_inv_cancel_left _ _).symm) [col S c r.wt]) := by
  have hB := faceDual_mem S c
    (show s.leg = r.bv * (r.bv⁻¹ * s.leg) from (mul_inv_cancel_left _ _).symm)
  have t := ((cornerDown S c hdim (leftTetra r s.leg s.gap) (mul_inv_cancel_left _ _).symm).postCut
      (cutCarry S (cutEdge K.map []) (component_path_singleton S (c s.leg).property))).beforeEdges
    (.ofCrossed S) (faceDual_mem S c h.1) (face_mem S c h.2.1) (face_mem S c (vw_eq h)) hB
    [col S c r.wt]
  exact t.similar (.refl _) (.refl _)
    (.of_eq (before_carry S (fallStep S (col S c) r.vw (r.bv⁻¹ * s.leg) s.gap).map
      (face_mem S c (vw_eq h)) (path_mem S c r.bv) [col S c r.wt]).symm) (.refl _)

include hdim in
/-- The left corner flip without cuts. -/
theorem leftDown_plain :
    TwoFactors (positiveLeft S c (leftTetra r s.leg s.gap) (mul_inv_cancel_left _ _).symm)
      (before (.ofCrossed S)
        ((riseStep S (col S c) r.bw r.bv r.vw).riseHigh (cutAt S c κ false r.bw)).map
        (faceDual_mem S c h.1) [col S c r.wt])
      (before (.ofCrossed S)
        ((fallStep S (col S c) r.bw s.leg s.gap).fallHigh (c s.leg).property
          (cutAt S c κ false s.gap)).map
        (face_mem S c h.2.1) [col S c r.wt])
      (carry S (P := [col S c r.bv])
        (before (.ofCrossed S) (fallStep S (col S c) r.vw (r.bv⁻¹ * s.leg) s.gap).map
          (face_mem S c (vw_eq h)) [col S c r.wt]) (path_mem S c r.bv))
      (before (.ofCrossed S) (riseStep S (col S c) s.leg r.bv (r.bv⁻¹ * s.leg)).map
        (faceDual_mem S c (mul_inv_cancel_left _ _).symm) [col S c s.gap, col S c r.wt]) := by
  have hB := faceDual_mem S c
    (show s.leg = r.bv * (r.bv⁻¹ * s.leg) from (mul_inv_cancel_left _ _).symm)
  exact (leftDown S c hdim h (cutAt S c κ false s.gap)).similar
    ((Step.sim_riseHigh_trivial _ _ rfl).before _ _ _) (.refl _) (.refl _)
    (((similar_postCut_unit _ _ (Functor.Monoidal.εIso (S.action.F s.leg))
        (cutCarry_unit S (component_path_singleton S (c s.leg).property) [])).before
          (.ofCrossed S) hB [col S c r.wt]).trans (.of_eq (before_before_two_hole _ _ _ _))).symm

include hdim in
/-- The left corner flip undone. -/
theorem leftUp :
    TwoFactors (negativeRight S c (leftTetra r s.leg s.gap) (mul_inv_cancel_left _ _).symm)
      (carry S (P := [col S c r.bv])
        (before (.ofCrossed S) (fallStep S (col S c) r.vw (r.bv⁻¹ * s.leg) s.gap).map
          (face_mem S c (vw_eq h)) [col S c r.wt]) (path_mem S c r.bv))
      (before (.ofCrossed S) (riseStep S (col S c) s.leg r.bv (r.bv⁻¹ * s.leg)).map
        (faceDual_mem S c (mul_inv_cancel_left _ _).symm) [col S c s.gap, col S c r.wt])
      (before (.ofCrossed S)
        ((riseStep S (col S c) r.bw r.bv r.vw).riseHigh (cutAt S c κ false r.bw)).map
        (faceDual_mem S c h.1) [col S c r.wt])
      (before (.ofCrossed S)
        ((fallStep S (col S c) r.bw s.leg s.gap).fallHigh (c s.leg).property
          (cutAt S c κ false s.gap)).map
        (face_mem S c h.2.1) [col S c r.wt]) := by
  have hB := faceDual_mem S c
    (show s.leg = r.bv * (r.bv⁻¹ * s.leg) from (mul_inv_cancel_left _ _).symm)
  have t := (cornerUp S c hdim (leftTetra r s.leg s.gap)
      (mul_inv_cancel_left _ _).symm).beforeEdges
    (.ofCrossed S) (face_mem S c (vw_eq h)) hB (faceDual_mem S c h.1) (face_mem S c h.2.1)
    [col S c r.wt]
  exact t.similar
    (.of_eq (before_carry S (fallStep S (col S c) r.vw (r.bv⁻¹ * s.leg) s.gap).map
      (face_mem S c (vw_eq h)) (path_mem S c r.bv) [col S c r.wt]).symm)
    (.of_eq (before_before_two_hole _ _ _ _).symm)
    ((Step.sim_riseHigh_trivial _ _ rfl).before _ _ _)
    ((Step.sim_fallHigh_trivial _ _ _ rfl).before _ _ _)

include hdim in
/-- The excursion at the left upper corner absorbs the cut across the first gap. -/
theorem sideLeft_absorbs (b₁ b₃ b₄ b₅ b₆ b₇ : Bool) :
    Run.Absorbs (𝟙_ C) (onePage S c κ obj hobj h false b₁ false b₃ b₄ b₅ b₆ b₇)
      (onePage S c κ obj hobj h false false false b₃ b₄ b₅ b₆ b₇)
      (sideLeft S c obj hobj h) := by
  let x := col S c
  let K := cutAt S c κ b₁ s.gap
  let T := cutAt S c κ false s.top
  have hB := faceDual_mem S c
    (show s.leg = r.bv * (r.bv⁻¹ * s.leg) from (mul_inv_cancel_left _ _).symm)
  have hl := component_path_singleton S (c s.leg).property
  have hU := corner_path_mem S c (r := r) (s := s)
  have hb := path_mem S c r.bv
  have t₁ := (leftDown S c hdim h K).similar
    ((Step.sim_riseHigh_trivial (riseStep S x r.bw r.bv r.vw) (cutAt S c κ false r.bw)
      rfl).before (.ofCrossed S) (faceDual_mem S c h.1) _) (.refl _) (.refl _) (.refl _)
  have sT := (Step.sim_riseHigh_trivial (riseStep S x s.top s.gap r.wt) T rfl).carry S
    (P := [x s.leg]) hl
  have hc := fun {B X : C} {R R' : List C} (ψ : path R ⊗ B ⟶ path (X :: R')) =>
    similar_carry_pair S ψ (mul_inv_cancel_left r.bv s.leg) (c r.bv).property
      (path_mem S c (r.bv⁻¹ * s.leg)) hU
  have t₂ := (((moveCut S (φ := before (.ofCrossed S)
        (riseStep S x s.leg r.bv (r.bv⁻¹ * s.leg)).map hB [x s.gap])
      (ψ := (riseStep S x s.top s.gap r.wt).map) K.map hB hl).1).trans
    ((twoFactors_exchange_inv S (riseStep S x s.leg r.bv (r.bv⁻¹ * s.leg)).map hB
        ((riseStep S x s.top s.gap r.wt).riseLow K).map (one_mul s.leg) hU
        S.grading.unit_mem hl).similar
      (.of_eq (before_before_two_hole _ _ _ _)) (.refl _) (.refl _) (.refl _))).similar
    (.refl _) sT (.refl _) (.refl _)
  rw [Category.comp_id] at t₂
  have t₃ := ((middle_cutLow S c hdim (sideLeftTetra r s) (vw_eq h) K).carryEdges S
    (P := [x r.bv]) hb).similar (.refl _) (hc _).symm (.refl _) (hc _).symm
  have t₄ := (twoFactors_exchange S (riseStep S x s.leg r.bv (r.bv⁻¹ * s.leg)).map hB
        (riseStep S x s.top s.gap r.wt).map (one_mul s.leg) hU
        S.grading.unit_mem hl).similar (.refl _) (.refl _) (.refl _) sT
  have t₅ := leftUp S c hdim κ h
  refine Run.Absorbs.congr ((t₁.absorbs _).trans (((t₂.absorbs _).cons _).trans
    ((t₃.absorbs _).trans (((t₄.absorbs _).cons _).trans (t₅.absorbs _))))) rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  iterate 3 refine Eq.trans ?_ (Category.assoc _ _ _).symm
  rfl

include hdim in
/-- The excursion below on the left absorbs the cut below the slot on the left. -/
theorem lowLeft_absorbs (b₂ b₃ b₄ b₅ b₆ b₇ : Bool) :
    Run.Absorbs (𝟙_ C) (onePage S c κ obj hobj h false false b₂ b₃ b₄ b₅ b₆ b₇)
      (onePage S c κ obj hobj h false false b₂ b₃ false b₅ b₆ b₇)
      (lowLeft S c obj hobj h) := by
  let N := NeutralBraiding.ofCrossed S
  let x := col S c
  have hB := faceDual_mem S c
    (show s.leg = r.bv * (r.bv⁻¹ * s.leg) from (mul_inv_cancel_left _ _).symm)
  have hC := faceDual_mem S c (mul_one s.leg).symm
  have hl := component_path_singleton S (c s.leg).property
  have hU := corner_path_mem S c (r := r) (s := s)
  let φ := (riseStep S x s.leg r.bv (r.bv⁻¹ * s.leg)).map
  have out := fun {B X : C} {R R' : List C} (ψ : path R ⊗ B ⟶ path (X :: R')) =>
    twoFactors_exchange_inv S φ hB ψ (one_mul s.leg) hU S.grading.unit_mem hl
  have back := fun {B X : C} {R R' : List C} (ψ : path R ⊗ B ⟶ path (X :: R')) =>
    twoFactors_exchange S φ hB ψ (one_mul s.leg) hU S.grading.unit_mem hl
  let ψ₂ := ((riseStep S x s.top s.gap r.wt).riseHigh (cutAt S c κ b₂ s.top)).map
  let ψ₃ := ((fallStep S x s.top (d s.lab) s.behindTop).fallHigh (c (d s.lab)).property
    (cutAt S c κ b₃ s.behindTop)).map
  let ψ₄ := before N (slotCell S (x (d s.lab)) (x 1) (obj s.lab) (hobj s.lab)) (hobj s.lab)
    [x s.behindTop]
  let H := cutAt S c κ b₅ s.leg
  have t := ((half_cut S c hdim (lowLeftTetra r s) (mul_inv_cancel_left _ _).symm
      (cutAt S c κ b₄ s.leg) H).beforeEdges N hB hC hB hC [x s.behindTop]).similar
    (.of_eq (before_before_two_hole _ _ _ _).symm) (.refl _)
    (.of_eq (before_before_two_hole _ _ _ _).symm)
    ((Step.sim_riseLow_trivial ((riseStep S x s.leg s.leg 1).riseHigh H)
      (cutAt S c κ false s.leg) rfl).before N hC _)
  have t₁ := leftDown_plain S c hdim κ h
  have t₅ := leftUp S c hdim κ h
  refine Run.Absorbs.congr ((t₁.absorbs _).trans ((((out ψ₂).absorbs _).cons _).trans
    (((((out ψ₃).absorbs _).cons _).cons _).trans
      ((((((out ψ₄).absorbs _).cons _).cons _).cons _).trans
        (((((t.absorbs _).cons _).cons _).cons _).cons _ |>.trans
          ((((((back ψ₄).absorbs _).cons _).cons _).cons _).trans
            (((((back ψ₃).absorbs _).cons _).cons _).trans
              ((((back ψ₂).absorbs _).cons _).trans (t₅.absorbs _))))))))) rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  iterate 7 refine Eq.trans ?_ (Category.assoc _ _ _).symm
  rfl

omit [MonoidalLinear k C] [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C] in
include h in
/-- The two edges below on the right have the degree of the leg. -/
theorem bottom_path_mem :
    S.grading.component s.leg (path [col S c r.bg, col S c last]) := by
  have := path_mem_cons S (c r.bg).property (path_mem S c last)
  rwa [← show s.leg = r.bg * last from h.2.2.2.2.1] at this

include hdim in
/-- The right corner flip. -/
theorem rightDown :
    TwoFactors (positiveLeft S c (rightTetra r last s.behindTop) (mul_inv_cancel_left _ _).symm)
      (carry S (P := [col S c r.bg])
        ((riseStep S (col S c) r.gt last s.behindTop).riseHigh (cutAt S c κ false r.gt)).map
        (path_mem S c r.bg))
      (carry S (P := [col S c r.bg]) (fallStep S (col S c) r.gt r.gf r.ft).map
        (path_mem S c r.bg))
      (carry S (P := [col S c r.bg, col S c last])
        (fallStep S (col S c) s.behindTop (last⁻¹ * r.gf) r.ft).map (bottom_path_mem S c h))
      (carry S (P := [col S c r.bg])
        (before (.ofCrossed S) (riseStep S (col S c) r.gf last (last⁻¹ * r.gf)).map
          (faceDual_mem S c (mul_inv_cancel_left _ _).symm) [col S c r.ft])
        (path_mem S c r.bg)) :=
  ((cornerDown S c hdim (rightTetra r last s.behindTop)
      (mul_inv_cancel_left _ _).symm).carryEdges S (P := [col S c r.bg])
        (path_mem S c r.bg)).similar
    ((Step.sim_riseHigh_trivial _ _ rfl).carry S _) (.refl _)
    (similar_carry_pair S _ (show r.bg * last = s.leg from h.2.2.2.2.1.symm) (c r.bg).property
      (path_mem S c last) (bottom_path_mem S c h)).symm (.refl _)

include hdim in
/-- The right corner flip undone. -/
theorem rightUp :
    TwoFactors (negativeRight S c (rightTetra r last s.behindTop) (mul_inv_cancel_left _ _).symm)
      (carry S (P := [col S c r.bg, col S c last])
        (fallStep S (col S c) s.behindTop (last⁻¹ * r.gf) r.ft).map (bottom_path_mem S c h))
      (carry S (P := [col S c r.bg])
        (before (.ofCrossed S) (riseStep S (col S c) r.gf last (last⁻¹ * r.gf)).map
          (faceDual_mem S c (mul_inv_cancel_left _ _).symm) [col S c r.ft])
        (path_mem S c r.bg))
      (carry S (P := [col S c r.bg])
        ((riseStep S (col S c) r.gt last s.behindTop).riseHigh (cutAt S c κ false r.gt)).map
        (path_mem S c r.bg))
      (carry S (P := [col S c r.bg]) (fallStep S (col S c) r.gt r.gf r.ft).map
        (path_mem S c r.bg)) :=
  ((cornerUp S c hdim (rightTetra r last s.behindTop)
      (mul_inv_cancel_left _ _).symm).carryEdges S (P := [col S c r.bg])
        (path_mem S c r.bg)).similar
    (similar_carry_pair S _ (show r.bg * last = s.leg from h.2.2.2.2.1.symm) (c r.bg).property
      (path_mem S c last) (bottom_path_mem S c h)).symm (.refl _)
    ((Step.sim_riseHigh_trivial _ _ rfl).carry S _) (.refl _)

include hdim in
/-- The excursion at the right lower corner absorbs the cut across the last gap. -/
theorem sideRight_absorbs (b₀ b₁ b₂ b₃ b₄ b₅ b₆ : Bool) :
    Run.Absorbs (𝟙_ C) (onePage S c κ obj hobj h b₀ b₁ b₂ b₃ b₄ b₅ b₆ false)
      (onePage S c κ obj hobj h b₀ b₁ b₂ b₃ b₄ b₅ false false)
      (sideRight S c obj hobj h) := by
  let N := NeutralBraiding.ofCrossed S
  let x := col S c
  have f : s.leg = r.bg * last := h.2.2.2.2.1
  have hG := face_mem S c f
  have hD := faceDual_mem S c
    (show r.gf = last * (last⁻¹ * r.gf) from (mul_inv_cancel_left _ _).symm)
  have hV := bottom_path_mem S c h
  let φ := fun b => ((fallStep S x s.leg r.bg last).fallHigh (c r.bg).property
    (cutAt S c κ b last))
  let ψ := (fallStep S x s.behindTop (last⁻¹ * r.gf) r.ft).map
  have t₂ := fun b => twoFactors_exchange_inv S (φ b).map hG ψ (one_mul s.leg)
    (path_mem S c s.leg) (φ b).mem hV
  have t₄ := twoFactors_exchange S (φ false).map hG ψ (one_mul s.leg)
    (path_mem S c s.leg) (φ false).mem hV
  have eD := before_carry S (riseStep S x r.gf last (last⁻¹ * r.gf)).map hD
    (path_mem S c r.bg) [x r.ft]
  have t₃ := ((middle_cutHigh S c hdim (sideRightTetra r s last) f
      (cutAt S c κ b₆ last)).beforeEdges N hG hD hG hD [x r.ft]).similar
    (.of_eq (before_before_one_hole _ _ _ _).symm) (.of_eq eD.symm)
    (((Step.sim_fallHigh_trivial (fallStep S x s.leg r.bg last) (c r.bg).property
      (cutAt S c κ false last) rfl).before N hG _).trans
        (.of_eq (before_before_one_hole _ _ _ _).symm))
    (.of_eq eD.symm)
  refine ((((((Run.Absorbs.congr (g := ?g) ?a rfl rfl ?_).cons _).cons _).cons _).cons _).cons
    _).cons _
  case a =>
    exact ((((rightDown S c hdim κ h).absorbs _).cons _).trans
      (((t₂ b₆).absorbs _).trans (((t₃.absorbs _).cons _).trans
        ((t₄.absorbs _).trans (((rightUp S c hdim κ h).absorbs _).cons _)))))
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine Eq.trans (congrArg (_ ≫ ·) (swapFront_conj_assoc N hG hD _ _ _)) ?_
  iterate 3 refine Eq.trans ?_ (Category.assoc _ _ _).symm
  rfl

include hdim in
/-- The excursion above on the right absorbs the cut to the top behind the slot. -/
theorem highRight_absorbs (b₀ b₁ b₂ b₃ b₄ b₅ b₆ : Bool) :
    Run.Absorbs (𝟙_ C) (onePage S c κ obj hobj h b₀ b₁ b₂ b₃ b₄ b₅ b₆ false)
      (onePage S c κ obj hobj h b₀ b₁ b₂ false b₄ b₅ b₆ false)
      (highRight S c obj hobj h) := by
  let N := NeutralBraiding.ofCrossed S
  let x := col S c
  let ψ := (fallStep S x s.behindTop (last⁻¹ * r.gf) r.ft).map
  have hl := path_mem S c s.leg
  have hV := bottom_path_mem S c h
  have hl1 : S.grading.component s.leg (path [x s.leg, x 1]) := by
    simpa using path_mem_cons S (c s.leg).property (path_mem S c 1)
  have hld := path_mem_cons S (c s.leg).property (path_mem S c (d s.lab))
  let φ₆ := (fallStep S x s.leg r.bg last).fallHigh (c r.bg).property (cutAt S c κ b₆ last)
  let φ₅ := ((riseStep S x s.leg s.leg 1).riseHigh (cutAt S c κ b₅ s.leg)).riseLow
    (cutAt S c κ b₄ s.leg)
  let φ₄ := carry S (P := [x s.leg])
    (slotCell S (x (d s.lab)) (x 1) (obj s.lab) (hobj s.lab)) hl
  have hG := face_mem S c (show s.leg = r.bg * last from h.2.2.2.2.1)
  have hB := faceDual_mem S c (mul_one s.leg).symm
  have hZ := S.map_component s.leg _ _ (slotStep S c (d := d) obj hobj s.lab).mem
  have hm : s.leg * (d s.lab * (1 : G)⁻¹) * s.leg⁻¹ * s.leg = s.leg * d s.lab := by group
  have e₄ := Similar.of_eq (before_carry S (slotCell S (x (d s.lab)) (x 1) (obj s.lab)
    (hobj s.lab)) (hobj s.lab) hl [x s.behindTop]).symm
  have out₄ := (twoFactors_exchange_inv S φ₄ (hobj s.lab) ψ hm hld hZ hl1).similar
    e₄ (.refl _) (.refl _) (.refl _)
  have back₄ := (twoFactors_exchange S φ₄ (hobj s.lab) ψ hm hld hZ hl1).similar
    (.refl _) (.refl _) e₄ (.refl _)
  have out₅ := twoFactors_exchange_inv S φ₅.map hB ψ (one_mul s.leg) hl1 φ₅.mem hl
  have back₅ := twoFactors_exchange S φ₅.map hB ψ (one_mul s.leg) hl1 φ₅.mem hl
  have out₆ := twoFactors_exchange_inv S φ₆.map hG ψ (one_mul s.leg) hl φ₆.mem hV
  have back₆ := twoFactors_exchange S φ₆.map hG ψ (one_mul s.leg) hl φ₆.mem hV
  have hc := similar_carry_pair S ψ (rfl : s.leg * d s.lab = _) (c s.leg).property
    (path_mem S c (d s.lab)) hld
  have t := ((upright_cut S c hdim (highRightTetra d r s last) rfl
      (cutAt S c κ b₃ s.behindTop)).carryEdges S (P := [x s.leg]) hl).similar
    (.refl _) hc.symm
    ((Step.sim_fallHigh_trivial (fallStep S x s.top (d s.lab) s.behindTop) (c (d s.lab)).property
      (cutAt S c κ false s.behindTop) rfl).carry S hl)
    hc.symm
  refine (((Run.Absorbs.congr (g := ?g) ?a rfl rfl ?_).cons _).cons _).cons _
  case a =>
    exact ((((((rightDown S c hdim κ h).absorbs _).cons _).cons _).cons _).cons _).trans
      (((((out₆.absorbs _).cons _).cons _).cons _).trans
        ((((out₅.absorbs _).cons _).cons _).trans
          (((out₄.absorbs _).cons _).trans ((t.absorbs _).trans
            (((back₄.absorbs _).cons _).trans
              ((((back₅.absorbs _).cons _).cons _).trans
                (((((back₆.absorbs _).cons _).cons _).cons _).trans
                  ((((((rightUp S c hdim κ h).absorbs _).cons _).cons _).cons _).cons _))))))))
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  iterate 7 refine Eq.trans ?_ (Category.assoc _ _ _).symm
  rfl

include hdim in
/-- The excursion at the left corner absorbs the cut of the diagonal there. -/
theorem leftCorner_absorbs_one (b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : Bool) :
    Run.Absorbs (𝟙_ C) (onePage S c κ obj hobj h b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇)
      (onePage S c κ obj hobj h false b₁ b₂ b₃ b₄ b₅ b₆ b₇)
      (leftCorner d r S c obj hobj _ h) := by
  let x := col S c
  have hR := faceDual_mem S c h.1
  have hF := face_mem S c h.2.1
  have t := ((cornerPair_cut S c hdim (leftTetra r s.leg s.gap) (mul_inv_cancel_left _ _).symm
      (cutAt S c κ b₀ r.bw)).postCut (cutCarry S (cutEdge (cutAt S c κ b₁ s.gap).map [])
        (component_path_singleton S (c s.leg).property))).beforeEdges
    (.ofCrossed S) hR hF hR hF [x r.wt]
  exact (t.similar (.refl _) (.refl _)
    ((Step.sim_riseHigh_trivial (riseStep S x r.bw r.bv r.vw) (cutAt S c κ false r.bw)
      rfl).before _ hR _) (.refl _)).absorbs _

include hdim in
/-- The excursion at the right corner absorbs the cut of the diagonal there. -/
theorem rightCorner_absorbs_one (b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : Bool) :
    Run.Absorbs (𝟙_ C) (onePage S c κ obj hobj h b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇)
      (onePage S c κ obj hobj h b₀ b₁ b₂ b₃ b₄ b₅ b₆ false)
      (rightCorner d r S c obj hobj _ h) := by
  let x := col S c
  have hb := path_mem S c r.bg
  have t := ((cornerPair_cut S c hdim (rightTetra r last s.behindTop)
      (mul_inv_cancel_left _ _).symm (cutAt S c κ b₇ r.gt)).carryEdges S (P := [x r.bg]) hb).similar
    (.refl _) (.refl _)
    ((Step.sim_riseHigh_trivial (riseStep S x r.gt last s.behindTop) (cutAt S c κ false r.gt)
      rfl).carry S hb) (.refl _)
  exact (((((((t.absorbs _).cons _).cons _).cons _).cons _).cons _).cons _).cons _

include hdim in
/-- **The excursions at rest of a row with one slot absorb all its cuts.** -/
theorem staticMap_absorbs_one (F : Cuts) :
    Run.Absorbs (𝟙_ C) (cutPage S c κ d r obj hobj F ⟨[s], last⟩ h)
      (cutPage S c κ d r obj hobj noCuts ⟨[s], last⟩ h)
      (staticMap d r S c obj hobj ⟨[s], last⟩ h) := by
  let B := F.blocks 0
  refine Run.Absorbs.congr
    ((((((((leftCorner_absorbs_one S c hdim κ obj hobj h F.corner F.gap F.top B.behindTop B.low
        B.high B.gap B.top).trans
      (rightCorner_absorbs_one S c hdim κ obj hobj h _ _ _ _ _ _ _ _)).trans
      (lowRight_absorbs S c hdim κ obj hobj h _ _ _ _ _ _ _ _)).trans
      (highLeft_absorbs S c hdim κ obj hobj h _ _ _ _ _ _ _ _)).trans
      (sideLeft_absorbs S c hdim κ obj hobj h _ _ _ _ _ _)).trans
      (lowLeft_absorbs S c hdim κ obj hobj h _ _ _ _ _ _)).trans
      (sideRight_absorbs S c hdim κ obj hobj h _ _ _ _ _ _ _)).trans
      (highRight_absorbs S c hdim κ obj hobj h _ _ _ _ _ _ _)) rfl rfl ?_
  simp [staticMap]

end OneSlot

end DefectTQFT.BookPage

end
