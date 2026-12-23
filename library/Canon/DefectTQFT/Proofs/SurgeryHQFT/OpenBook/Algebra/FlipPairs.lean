/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.StaticPage
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookPairRules

/-!
# A flip and back absorbs a cut

Each of the flips that the excursions at rest make, followed by the flip back, absorbs a cut of
the edge that it removes: the two steps with the cut factor through the same steps without it.

## Main results

* `DefectTQFT.BookPage.middleBack_cut`, `middle_cutLow`, `middle_cutHigh`, `half_cut`,
  `upright_cut`, `cornerPair_cut`: the flips and back.
* `DefectTQFT.BookPage.cornerDown`, `cornerUp`: the corner flips.
-/

open CategoryTheory MonoidalCategory TensorCat
open DefectTQFT.BookCells DefectTQFT.NeutralBraiding

noncomputable section

universe w w' v u

namespace DefectTQFT.BookPage

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)
  (hdim : ∀ g, ∃ a : k, η_ (col S c g) ((col S c g)ᘁ : C) ≫ leftEv (col S c g) = a • 𝟙 (𝟙_ C))

section Pairs

variable (T : Tetra G) (h : T.g02 = T.g01 * T.g12)

include hdim in
/-- A middle flip and back absorbs the cut of the long edge. -/
theorem middleBack_cut (K : EdgeCut S (col S c T.g03)) :
    TwoFactors (positiveRight S c T h ≫ negativeLeft S c T h)
      ((riseStep S (col S c) T.g03 T.g02 T.g23).riseHigh K).map
      (fallStep S (col S c) T.g03 T.g01 T.g13).map
      (riseStep S (col S c) T.g03 T.g02 T.g23).map
      (fallStep S (col S c) T.g03 T.g01 T.g13).map := by
  have t : TwoFactors _ _ _ _ _ := cut_twoSteps
    (cut_turnLeftNeg (.ofCrossed S) (col S c T.g01) (col S c T.g02) (col S c T.g03)
      (col S c T.g12) (col S c T.g13) (col S c T.g23) (face_mem S c h) K.map)
  have t' : TwoFactors _ _ _ _ _ := ⟨_, plain_twoSteps
    (colour_turnRight (.ofCrossed S) _ _ (col S c T.g03) _ (col S c T.g13) (col S c T.g23)
      (face_mem S c h) (hdim T.g12).choose_spec)⟩
  exact t.trans t'

include hdim in
/-- A middle flip and back, the other way, absorbs the cut of the edge in between, given to
the rise. -/
theorem middle_cutLow (K : EdgeCut S (col S c T.g12)) :
    TwoFactors (negativeLeft S c T h ≫ positiveRight S c T h)
      (before (.ofCrossed S) (fallStep S (col S c) T.g02 T.g01 T.g12).map (face_mem S c h)
        [col S c T.g23])
      (carry S (P := [col S c T.g01]) ((riseStep S (col S c) T.g13 T.g12 T.g23).riseLow K).map
        (path_mem S c T.g01))
      (before (.ofCrossed S) (fallStep S (col S c) T.g02 T.g01 T.g12).map (face_mem S c h)
        [col S c T.g23])
      (carry S (P := [col S c T.g01]) (riseStep S (col S c) T.g13 T.g12 T.g23).map
        (path_mem S c T.g01)) := by
  have hp := path_mem S c T.g01
  have t : TwoFactors _ _ _ _ _ := cut_twoSteps (W := [col S c T.g01, col S c T.g13])
    (carry_behind_cut S hp
      (cut_turnRight (.ofCrossed S) (col S c T.g01) (col S c T.g02) (col S c T.g03)
        (col S c T.g12) (col S c T.g13) (col S c T.g23) (face_mem S c h) K.map))
  have t' : TwoFactors _ _ _ _ _ := ⟨_, plain_twoSteps
    (colour_turnLeftNeg (.ofCrossed S) _ _ _ _ (col S c T.g13) (col S c T.g23)
      (face_mem S c h) (hdim T.g03).choose_spec)⟩
  exact (t.moveBack.trans t').similar (.of_eq (before_plain _ _ _ _))
    ((similar_carry_preCut S _ _ hp).trans ((similar_carry_plain S _ hp).preCut _))
    (.of_eq (before_plain _ _ _ _)) (similar_carry_plain S _ hp)

include hdim in
/-- A middle flip and back, the other way, absorbs the cut of the edge in between, given to
the fall. -/
theorem middle_cutHigh (K : EdgeCut S (col S c T.g12)) :
    TwoFactors (negativeLeft S c T h ≫ positiveRight S c T h)
      (before (.ofCrossed S)
        ((fallStep S (col S c) T.g02 T.g01 T.g12).fallHigh (c T.g01).property K).map
        (face_mem S c h) [col S c T.g23])
      (carry S (P := [col S c T.g01]) (riseStep S (col S c) T.g13 T.g12 T.g23).map
        (path_mem S c T.g01))
      (before (.ofCrossed S) (fallStep S (col S c) T.g02 T.g01 T.g12).map (face_mem S c h)
        [col S c T.g23])
      (carry S (P := [col S c T.g01]) (riseStep S (col S c) T.g13 T.g12 T.g23).map
        (path_mem S c T.g01)) := by
  have hp := path_mem S c T.g01
  have t : TwoFactors _ _ _ _ _ := cut_twoSteps (W := [col S c T.g01, col S c T.g13])
    (carry_behind_cut S hp
      (cut_turnRight (.ofCrossed S) (col S c T.g01) (col S c T.g02) (col S c T.g03)
        (col S c T.g12) (col S c T.g13) (col S c T.g23) (face_mem S c h) K.map))
  have t' : TwoFactors _ _ _ _ _ := ⟨_, plain_twoSteps
    (colour_turnLeftNeg (.ofCrossed S) _ _ _ _ (col S c T.g13) (col S c T.g23)
      (face_mem S c h) (hdim T.g03).choose_spec)⟩
  exact (t.trans t').similar
    (.of_eq ((before_postCut _ _ _ _ _).trans
      (congrArg₂ postCut (before_plain _ _ _ _) (cutBefore_cutCarry S _ _ _))))
    (similar_carry_plain S _ hp) (.of_eq (before_plain _ _ _ _)) (similar_carry_plain S _ hp)

include hdim in
/-- A flip turned half round and back absorbs the cut of the edge between its rises; a cut
after them stays. -/
theorem half_cut (K : EdgeCut S (col S c T.g02)) (H : EdgeCut S (col S c T.g03)) :
    TwoFactors (positiveHalf S c T h ≫ negativeHalf S c T h)
      (before (.ofCrossed S) (riseStep S (col S c) T.g02 T.g01 T.g12).map (faceDual_mem S c h)
        [col S c T.g23])
      (((riseStep S (col S c) T.g03 T.g02 T.g23).riseHigh H).riseLow K).map
      (before (.ofCrossed S) (riseStep S (col S c) T.g02 T.g01 T.g12).map (faceDual_mem S c h)
        [col S c T.g23])
      ((riseStep S (col S c) T.g03 T.g02 T.g23).riseHigh H).map := by
  have hP := faceReversed_mem S c T h
  have t : TwoFactors _ _ _ _ _ := cut_twoSteps
    (cut_halfTurnedNeg (.ofCrossed S) (col S c T.g01) (col S c T.g02) (col S c T.g03)
      (col S c T.g12) (col S c T.g13) (col S c T.g23) (face_mem S c h) (faceDual_mem S c h)
      S.grading.unit_mem hP K.map)
  have t' : TwoFactors _ _ _ _ _ := ⟨_, plain_twoSteps
    (colour_halfTurned (.ofCrossed S) _ _ (col S c T.g03) _ _ (col S c T.g23)
      (face_mem S c h) (faceDual_mem S c h) S.grading.unit_mem hP
      (hdim T.g13).choose_spec)⟩
  exact ((t.postCut (cutEdge H.map [])).moveBack.trans (t'.postCut (cutEdge H.map []))).similar
    (.of_eq (before_plain _ _ _ _)) (.refl _) (.of_eq (before_plain _ _ _ _)) (.refl _)

include hdim in
/-- An upright flip and back absorbs the cut of the edge between its falls. -/
theorem upright_cut (K : EdgeCut S (col S c T.g13)) :
    TwoFactors (positive S c T h ≫ negative S c T h)
      ((fallStep S (col S c) T.g03 T.g01 T.g13).fallHigh (c T.g01).property K).map
      (carry S (P := [col S c T.g01]) (fallStep S (col S c) T.g13 T.g12 T.g23).map
        (path_mem S c T.g01))
      (fallStep S (col S c) T.g03 T.g01 T.g13).map
      (carry S (P := [col S c T.g01]) (fallStep S (col S c) T.g13 T.g12 T.g23).map
        (path_mem S c T.g01)) := by
  have hp := path_mem S c T.g01
  have t : TwoFactors _ _ _ _ _ := cut_twoSteps
    (W := [col S c T.g01, col S c T.g12, col S c T.g23])
    (carry_behind_cut S hp
      (cut_uprightNeg (.ofCrossed S) (col S c T.g01) (col S c T.g02) (col S c T.g03)
        (col S c T.g12) (col S c T.g13) (col S c T.g23) (face_mem S c h) K.map))
  have t' : TwoFactors _ _ _ _ _ := ⟨_, plain_twoSteps
    (colour_upright (.ofCrossed S) _ _ (col S c T.g03) _ (col S c T.g13) (col S c T.g23)
      (face_mem S c h) (hdim T.g02).choose_spec)⟩
  exact (t.trans t').similar (.refl _) (similar_carry_plain S _ hp) (.refl _)
    (similar_carry_plain S _ hp)

include hdim in
/-- A corner flip. -/
theorem cornerDown :
    TwoFactors (positiveLeft S c T h)
      (riseStep S (col S c) T.g03 T.g01 T.g13).map (fallStep S (col S c) T.g03 T.g02 T.g23).map
      (carry S (P := [col S c T.g01]) (fallStep S (col S c) T.g13 T.g12 T.g23).map
        (path_mem S c T.g01))
      (before (.ofCrossed S) (riseStep S (col S c) T.g02 T.g01 T.g12).map (faceDual_mem S c h)
        [col S c T.g23]) := by
  have t : TwoFactors _ _ _ _ _ := ⟨_, plain_twoSteps
    (colour_turnLeft (.ofCrossed S) (col S c T.g01) (col S c T.g02) _ (col S c T.g12)
      (col S c T.g13) (col S c T.g23) (face_mem S c h) (faceDual_mem S c h)
      S.grading.unit_mem (faceReversed_mem S c T h) (hdim T.g03).choose_spec)⟩
  exact t.similar (.refl _) (.refl _) (similar_carry_plain S _ _) (.of_eq (before_plain _ _ _ _))

include hdim in
/-- A corner flip undone. -/
theorem cornerUp :
    TwoFactors (negativeRight S c T h)
      (carry S (P := [col S c T.g01]) (fallStep S (col S c) T.g13 T.g12 T.g23).map
        (path_mem S c T.g01))
      (before (.ofCrossed S) (riseStep S (col S c) T.g02 T.g01 T.g12).map (faceDual_mem S c h)
        [col S c T.g23])
      (riseStep S (col S c) T.g03 T.g01 T.g13).map
      (fallStep S (col S c) T.g03 T.g02 T.g23).map := by
  have t : TwoFactors _ _ _ _ _ := ⟨_, plain_twoSteps
    (colour_turnRightNeg (.ofCrossed S) (col S c T.g01) (col S c T.g02) (col S c T.g03) _
      (col S c T.g13) (col S c T.g23) (face_mem S c h) (faceDual_mem S c h)
      S.grading.unit_mem (faceReversed_mem S c T h) (hdim T.g12).choose_spec)⟩
  exact t.similar (similar_carry_plain S _ _) (.of_eq (before_plain _ _ _ _)) (.refl _) (.refl _)

include hdim in
/-- A corner flip and back absorbs the cut of the edge to the corner. -/
theorem cornerPair_cut (K : EdgeCut S (col S c T.g03)) :
    TwoFactors (cornerPair S c T h)
      ((riseStep S (col S c) T.g03 T.g01 T.g13).riseHigh K).map
      (fallStep S (col S c) T.g03 T.g02 T.g23).map
      (riseStep S (col S c) T.g03 T.g01 T.g13).map
      (fallStep S (col S c) T.g03 T.g02 T.g23).map := by
  have t : TwoFactors _ _ _ _ _ := cut_twoSteps
    (cut_turnLeft (.ofCrossed S) (col S c T.g01) (col S c T.g02) (col S c T.g03)
      (col S c T.g12) (col S c T.g13) (col S c T.g23) (face_mem S c h) (faceDual_mem S c h)
      S.grading.unit_mem (faceReversed_mem S c T h) K.map)
  exact t.trans ((cornerUp S c hdim T h).similar (similar_carry_plain S _ _).symm
    (.of_eq (before_plain _ _ _ _).symm) (.refl _) (.refl _))

end Pairs

end DefectTQFT.BookPage

end
