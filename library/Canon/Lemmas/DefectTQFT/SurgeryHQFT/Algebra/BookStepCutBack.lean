/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookColourNeutral
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookCutHalf
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookCutTurns
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookCutUpright
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookStepSaddles

/-!
# The flips of a crossing run backwards, with cut edges

A flip of a crossing run backwards absorbs the cut of the edge it makes, and hands the cuts of
its other edges on to the steps of the triangles after it.  So the pair of steps with the new edge
cut factors through the pair of steps of the old triangles.

## Main definitions

* `DefectTQFT.BookCells.passEdge`: an object carried past an edge.

## Main results

* `DefectTQFT.BookCells.WindowLabels.cutFactors_n₂` to `cutFactors_n₈`: the seven flips.
-/

open CategoryTheory MonoidalCategory TensorCat Autonomous DefectTQFT.NeutralBraiding
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

universe w w' v u

namespace DefectTQFT.BookCells

section Plain

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A Q Z Z' x : C} {U U' V V' : List C}

/-- A cut edge before further edges is cut in the longer path. -/
theorem cutBefore_cutEdge (κ : x ⟶ Q ⊗ x) (R : List C) :
    cutBefore (cutEdge κ []) R = cutEdge κ R := by
  simp only [cutBefore, cutEdge, path, List.cons_append, List.nil_append, appIso_cons_hom,
    appIso_cons_inv, appIso_nil_hom, appIso_nil_inv, listObj]
  monoidal

/-- A change of what a cell leaves behind may be made after the cut that follows it. -/
theorem postCut_front (φ : path U ⊗ A ⟶ path (Z :: V)) (θ : Z ⟶ Z')
    (σ : path V ⟶ path (Q :: V')) :
    postCut (φ ≫ θ ▷ path V) σ = postCut φ σ ≫ (θ ▷ Q) ▷ path V' := by
  calc _ = φ ≫ (θ ▷ path V ≫ Z' ◁ σ) ≫ (α_ Z' Q (path V')).inv := by
        simp only [postCut, Category.assoc]
    _ = _ := by
        rw [← whisker_exchange]; simp only [postCut, path, listObj]; monoidal

/-- A change of what a cell leaves behind may be made after the cut that precedes it. -/
theorem preCut_front (σ : path U ⟶ path (Q :: U')) (φ : path U' ⊗ A ⟶ path (Z :: V))
    (θ : Z ⟶ Z') :
    preCut σ (φ ≫ θ ▷ path V) = preCut σ φ ≫ (Q ◁ θ) ▷ path V := by
  simp only [preCut, path, listObj]; monoidal

end Plain

section Holes

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)
  {g : G} {A Q p x : C} {P U U' V V' : List C}

/-- A cut behind an edge and before further edges, in either order. -/
theorem cutBefore_cutCarry (κ : x ⟶ Q ⊗ x) (hp : S.grading.component g (path [p]))
    (R : List C) :
    cutBefore (cutCarry S (cutEdge κ []) hp) R = cutCarry S (cutEdge κ R) hp := by
  simp only [cutBefore, cutCarry, cutEdge, path, List.cons_append, List.nil_append,
    appIso_cons_hom, appIso_cons_inv, appIso_nil_hom, appIso_nil_inv, listObj]
  monoidal

/-- A plain step with a cut after it, both behind further edges. -/
theorem carry_postCut_plain (φ : path U ⊗ A ⟶ path V) (σ : path V ⟶ path (Q :: V'))
    (hP : S.grading.component g (path P)) :
    carry S (postCut (plain φ) σ) hP =
      postCut (plain (behind P φ)) (cutCarry S σ hP) ≫
        (ε (S.action.F g) ▷ (S.action.F g).obj Q ≫ μ (S.action.F g) (𝟙_ C) Q) ▷
          path (P ++ V') := by
  rw [carry_postCut, carry_plain, postCut_front, Category.assoc, ← comp_whiskerRight]

/-- A plain step after a cut, both behind further edges. -/
theorem carry_preCut_plain (σ : path U ⟶ path (Q :: U')) (φ : path U' ⊗ A ⟶ path V)
    (hP : S.grading.component g (path P)) :
    carry S (preCut σ (plain φ)) hP =
      preCut (cutCarry S σ hP) (plain (behind P φ)) ≫
        ((S.action.F g).obj Q ◁ ε (S.action.F g) ≫ μ (S.action.F g) Q (𝟙_ C)) ▷
          path (P ++ V) := by
  rw [carry_preCut, carry_plain, preCut_front, Category.assoc, ← comp_whiskerRight]

/-- The carried unit beside an object has a left inverse. -/
theorem carryUnit_retraction (Q : C) :
    (ε (S.action.F g) ▷ (S.action.F g).obj Q ≫ μ (S.action.F g) (𝟙_ C) Q) ≫
      δ (S.action.F g) (𝟙_ C) Q ≫ η (S.action.F g) ▷ (S.action.F g).obj Q = 𝟙 _ := by
  simp [← comp_whiskerRight]

/-- An object past an edge, carried by the degree of the edge. -/
def passEdge (hp : S.grading.component g (path [p])) (Q : C) :
    p ⊗ Q ⟶ (S.action.F g).obj Q ⊗ p :=
  (ρ_ p).inv ▷ Q ≫ (S.braiding g (path [p]) hp Q).hom ≫ (S.action.F g).obj Q ◁ (ρ_ p).hom

/-- An object from nothing passes an edge as one from nothing. -/
theorem passEdge_natural (hp : S.grading.component g (path [p])) (ω : 𝟙_ C ⟶ Q) :
    (ρ_ p).inv ≫ p ◁ ω ≫ passEdge S hp Q =
      (λ_ p).inv ≫ (ε (S.action.F g) ≫ (S.action.F g).map ω) ▷ p := by
  have hω : path [p] ◁ ω ≫ (S.braiding g (path [p]) hp Q).hom =
      (ρ_ (path [p])).hom ≫ (λ_ (path [p])).inv ≫
        (ε (S.action.F g) ≫ (S.action.F g).map ω) ▷ path [p] := by
    rw [S.braiding_naturality_right g (path [p]) hp ω,
      ← reassoc_of% S.braiding_unit_right g (path [p]) hp]
    rw [← comp_whiskerRight, Functor.Monoidal.η_ε_assoc]
  calc _ = (ρ_ p).inv ≫ (ρ_ p).inv ▷ 𝟙_ C ≫
        (path [p] ◁ ω ≫ (S.braiding g (path [p]) hp Q).hom) ≫
          (S.action.F g).obj Q ◁ (ρ_ p).hom := by
        simp only [passEdge, path, Category.assoc]
        rw [whisker_exchange_assoc]
    _ = 𝟙 _ ⊗≫ ((ε (S.action.F g) ≫ (S.action.F g).map ω) ▷ path [p] ≫
          (S.action.F g).obj Q ◁ (ρ_ p).hom) ⊗≫ 𝟙 _ := by
        rw [hω]; simp only [path, listObj]; monoidal
    _ = _ := by
        rw [← whisker_exchange]; simp only [path, listObj]; monoidal

/-- A cut behind an edge is the cut passed by the edge. -/
theorem cutEdge_passEdge (κ : x ⟶ Q ⊗ x) (hp : S.grading.component g (path [p])) (R : List C) :
    p ◁ cutEdge κ R ≫ (α_ p Q (path (x :: R))).inv ≫ passEdge S hp Q ▷ path (x :: R) ≫
        (α_ ((S.action.F g).obj Q) p _).hom =
      cutCarry S (cutEdge κ R) hp := by
  simp only [passEdge, cutCarry, cutEdge, path, List.cons_append, List.nil_append,
    appIso_cons_hom, appIso_cons_inv, appIso_nil_hom, appIso_nil_inv, listObj]
  monoidal

end Holes

namespace WindowLabels

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RightRigidCategory C] [PivotalCategoryB C] (S : BraidedGCrossed k G C) {c : G → C}
  (hc : ∀ g, S.grading.component g (c g)) (L : WindowLabels G)

/-- The ninth flip undone, with the edges `Bn`, `En` and `ae` cut. -/
theorem cutFactors_n₈ (κBn : EdgeCut S (c L.Bn)) (κEn : EdgeCut S (c L.En))
    (κae : EdgeCut S (c L.ae)) :
    TwoFactors (L.n₈ S hc)
      (((riseStep S c L.En L.Bn L.ce').riseHigh κEn).riseLow κBn).map
      ((fallStep S c L.En L.Ba L.ae).fallHigh (hc L.Ba) κae).map
      (before (.ofCrossed S) ((fallStep S c L.Bn L.Ba L.ac).fallLong κBn).map
        (component_triangle hc L.tri_Bn).1 [c L.ce'])
      (carry S (P := [c L.Ba]) ((riseStep S c L.ae L.ac L.ce').riseHigh κae).map
        (component_path_singleton S (hc L.Ba))) := by
  have t : TwoFactors _ _ _ _ _ := cut_twoSteps
    (cut_turnLeftNeg (.ofCrossed S) (c L.Ba) (c L.Bn) (c L.En) (c L.ac) (c L.ae) (c L.ce')
      (component_triangle hc L.tri_Bn).1 κEn.map)
  have e := ((t.preCut (cutEdge κBn.map [c L.ce'])).postCut
      (cutCarry S (P := [c L.Ba]) (cutEdge κae.map []) (component_path_singleton S
        (hc L.Ba)))).right
    (Category.comp_id (𝟙 _)) (carryUnit_retraction S (g := L.Ba) κae.obj)
  simp only [id_whiskerRight, Category.comp_id] at e
  refine e.congr rfl rfl ?_ (carry_postCut_plain S _ _ _)
  exact (before_preCut _ _ _ _ _).trans
    (congrArg₂ preCut (cutBefore_cutEdge _ _) (before_plain _ _ _ _))

/-- The eighth flip undone, with the edge `Bn` cut. -/
theorem cutFactors_n₇ (κBn : EdgeCut S (c L.Bn)) :
    TwoFactors (L.n₇ S hc) (fallStep S c L.Bp L.Bn L.cp).map
      (before (.ofCrossed S) ((fallStep S c L.Bn L.Ba L.ac).fallLong κBn).map
        (component_triangle hc L.tri_Bn).1 [c L.cp])
      (fallStep S c L.Bp L.Ba L.ap).map
      (carry S (P := [c L.Ba]) (fallStep S c L.ap L.ac L.cp).map
        (component_path_singleton S (hc L.Ba))) := by
  have t : TwoFactors _ _ _ _ _ := cut_twoSteps
    (cut_upright (.ofCrossed S) (c L.Ba) (c L.Bn) (c L.Bp) (c L.ac) (c L.ap) (c L.cp)
      (component_triangle hc L.tri_Bn).1 κBn.map)
  have e := t.moveBack.right (Category.comp_id (𝟙 _)) (Functor.Monoidal.ε_η (S.action.F L.Ba))
  simp only [id_whiskerRight, Category.comp_id] at e
  exact e.congr rfl ((before_preCut _ _ _ _ _).trans
    (congrArg₂ preCut (cutBefore_cutEdge _ _) (before_plain _ _ _ _))) rfl (carry_plain S _ _)

/-- The seventh flip undone, with the edges `aN` and `bN` cut. -/
theorem cutFactors_n₆ (κaN : EdgeCut S (c L.aN)) (κbN : EdgeCut S (c L.bN)) :
    TwoFactors (L.n₆ S hc) ((riseStep S c L.aN L.ae L.eT).riseHigh κaN).map
      ((fallStep S c L.aN L.ab L.bN).fallHigh (hc L.ab) κbN).map
      (before (.ofCrossed S) (fallStep S c L.ae L.ab L.be).map (component_triangle hc L.tri_ae).1
        [c L.eT])
      (carry S (P := [c L.ab]) ((riseStep S c L.bN L.be L.eT).riseHigh κbN).map
        (component_path_singleton S (hc L.ab))) := by
  have t : TwoFactors _ _ _ _ _ := cut_twoSteps
    (cut_turnLeftNeg (.ofCrossed S) (c L.ab) (c L.ae) (c L.aN) (c L.be) (c L.bN) (c L.eT)
      (component_triangle hc L.tri_ae).1 κaN.map)
  have e := (t.postCut
      (cutCarry S (P := [c L.ab]) (cutEdge κbN.map []) (component_path_singleton S
        (hc L.ab)))).right
    (Category.comp_id (𝟙 _)) (carryUnit_retraction S (g := L.ab) κbN.obj)
  simp only [id_whiskerRight, Category.comp_id] at e
  exact e.congr rfl rfl (before_plain _ _ _ _) (carry_postCut_plain S _ _ _)

/-- The sixth flip undone, with the edge `bN` cut. -/
theorem cutFactors_n₅ (κbN : EdgeCut S (c L.bN)) :
    TwoFactors (L.n₅ S hc)
      (carry S (P := [c L.qb]) ((riseStep S c L.bN L.be L.eT).riseHigh κbN).map
        (component_path_singleton S (hc L.qb))) (riseStep S c L.qT L.qb L.bN).map
      (before (.ofCrossed S) (riseStep S c L.qe L.qb L.be).map
        (component_triangle hc L.tri_qb').2 [c L.eT]) (riseStep S c L.qT L.qe L.eT).map := by
  have h02 : S.grading.component (L.qb * L.be) (c L.qe) := L.tri_qb' ▸ hc L.qe
  have hp := component_path_singleton S (hc L.qb)
  have h := cut_halfTurned (.ofCrossed S) (c L.qb) (c L.qe) (c L.qT) (c L.be) (c L.bN) (c L.eT)
    (component_triangle hc L.tri_qb').1 (component_triangle hc L.tri_qb').2
    S.grading.unit_mem (S.grading.reversedColour_mem (hc L.qb) (hc L.be) h02) κbN.map
    (passEdge S hp κbN.obj) (ε (S.action.F L.qb) ≫ (S.action.F L.qb).map (cutLoop κbN.map))
    (passEdge_natural S hp _)
  rw [cutEdge_passEdge S κbN.map hp []] at h
  have t : TwoFactors _ _ _ _ _ := cut_twoSteps h
  have e := t.left
    (ε (S.action.F L.qb) ▷ (S.action.F L.qb).obj κbN.obj ≫
      μ (S.action.F L.qb) (𝟙_ C) κbN.obj) (𝟙 _)
  simp only [id_whiskerRight, Category.comp_id] at e
  exact e.congr (carry_postCut_plain S _ _ _) rfl (before_plain _ _ _ _) rfl

/-- The fifth flip undone, with the edge `ae` cut. -/
theorem cutFactors_n₄ (κae : EdgeCut S (c L.ae)) :
    TwoFactors (L.n₄ S hc) ((riseStep S c L.ae L.ac L.ce').riseHigh κae).map
      (fallStep S c L.ae L.ab L.be).map
      (carry S (P := [c L.ac]) (fallStep S c L.ce' L.cb L.be).map
        (component_path_singleton S (hc L.ac)))
      (before (.ofCrossed S) (riseStep S c L.ab L.ac L.cb).map (component_triangle hc L.tri_ac').2
        [c L.be]) := by
  have h02 : S.grading.component (L.ac * L.cb) (c L.ab) := L.tri_ac' ▸ hc L.ab
  have t : TwoFactors _ _ _ _ _ := cut_twoSteps
    (cut_turnLeft (.ofCrossed S) (c L.ac) (c L.ab) (c L.ae) (c L.cb) (c L.ce') (c L.be)
      (component_triangle hc L.tri_ac').1 (component_triangle hc L.tri_ac').2
      S.grading.unit_mem (S.grading.reversedColour_mem (hc L.ac) (hc L.cb) h02) κae.map)
  have e := t.right (Functor.Monoidal.ε_η (S.action.F L.ac)) (Category.comp_id (𝟙 _))
  simp only [id_whiskerRight, Category.comp_id] at e
  exact e.congr rfl rfl (carry_plain S _ _) (before_plain _ _ _ _)

/-- The fourth flip undone, with the edge `qb` cut. -/
theorem cutFactors_n₃ (κqb : EdgeCut S (c L.qb)) :
    TwoFactors (L.n₃ S hc)
      (before (.ofCrossed S) ((fallStep S c L.Bb L.Bq L.qb).fallHigh (hc L.Bq) κqb).map
        (component_triangle hc L.tri_qb).1 [c L.be])
      (carry S (P := [c L.Bq]) (riseStep S c L.qe L.qb L.be).map
        (component_path_singleton S (hc L.Bq)))
      (riseStep S c L.Be L.Bb L.be).map (fallStep S c L.Be L.Bq L.qe).map := by
  have t : TwoFactors _ _ _ _ _ := cut_twoSteps (W := [c L.Bq, c L.qe]) (carry_behind_cut S
    (component_path_singleton S (hc L.Bq))
    (cut_turnRight (.ofCrossed S) (c L.Bq) (c L.Bb) (c L.Be) (c L.qb) (c L.qe) (c L.be)
      (component_triangle hc L.tri_qb).1 κqb.map))
  have e := t.left (𝟙 _) (ε (S.action.F L.Bq))
  simp only [id_whiskerRight, Category.comp_id] at e
  exact e.congr ((before_postCut _ _ _ _ _).trans
    (congrArg₂ postCut (before_plain _ _ _ _) (cutBefore_cutCarry S _ _ _)))
    (carry_plain S _ _) rfl rfl

/-- The third flip undone, with the edge `cp` cut. -/
theorem cutFactors_n₂ (κcp : EdgeCut S (c L.cp)) :
    TwoFactors (L.n₂ S hc)
      (before (.ofCrossed S) (fallStep S c L.ap L.ac L.cp).map (component_triangle hc L.tri_cp).1
        [c L.pT])
      (carry S (P := [c L.ac]) ((riseStep S c L.cT L.cp L.pT).riseLow κcp).map
        (component_path_singleton S (hc L.ac)))
      (riseStep S c L.aT L.ap L.pT).map (fallStep S c L.aT L.ac L.cT).map := by
  have t : TwoFactors _ _ _ _ _ := cut_twoSteps (W := [c L.ac, c L.cT]) (carry_behind_cut S
    (component_path_singleton S (hc L.ac))
    (cut_turnRight (.ofCrossed S) (c L.ac) (c L.ap) (c L.aT) (c L.cp) (c L.cT) (c L.pT)
      (component_triangle hc L.tri_cp).1 κcp.map))
  have e := t.moveBack.left (𝟙 _)
    ((S.action.F L.ac).obj κcp.obj ◁ ε (S.action.F L.ac) ≫
      μ (S.action.F L.ac) κcp.obj (𝟙_ C))
  simp only [id_whiskerRight, Category.comp_id] at e
  exact e.congr (before_plain _ _ _ _) (carry_preCut_plain S _ _ _) rfl rfl

end WindowLabels

end DefectTQFT.BookCells

end
