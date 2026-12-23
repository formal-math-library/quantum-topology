/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookFlipRules
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookWindowCoupons
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookColourHalf
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookColourSaddles

/-!
# The saddles of a window as factorisations of two steps

At each of the two saddles of a crossing the steps of two triangles may be exchanged for two
others, and the coupon of the flip there takes one pair to the other up to a loop.  In both cases
one pair of steps of the window factors through the other, in either direction.

## Main results

* `DefectTQFT.BookCells.WindowLabels.factors_exchange₀`, `factors_exchange₁` and their
  inverses: the two exchanges.
* `DefectTQFT.BookCells.WindowLabels.factors_m₀`, `factors_m₁`, `factors_n₀`, `factors_n₁`: the
  two saddles and their inverses.
-/

open CategoryTheory MonoidalCategory TensorCat Autonomous DefectTQFT.NeutralBraiding
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

universe w w' v u

namespace DefectTQFT.BookCells

section Plain

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A factorisation of two steps is one of equal steps. -/
theorem TwoFactors.congr {A A' B B' Z Z' X X' : C} {U V V' W : List C} {f : A' ⊗ B' ⟶ A ⊗ B}
    {φ φ₂ : path U ⊗ A ⟶ path (Z :: V)} {ψ ψ₂ : path V ⊗ B ⟶ path (X :: W)}
    {φ' φ₂' : path U ⊗ A' ⟶ path (Z' :: V')} {ψ' ψ₂' : path V' ⊗ B' ⟶ path (X' :: W)}
    (h : TwoFactors f φ ψ φ' ψ') (hφ : φ₂ = φ) (hψ : ψ₂ = ψ) (hφ' : φ₂' = φ') (hψ' : ψ₂' = ψ') :
    TwoFactors f φ₂ ψ₂ φ₂' ψ₂' := by
  subst hφ hψ hφ' hψ'; exact h

/-- Two plain steps are their two cells with the units in front. -/
theorem twoSteps_plain {A B : C} {U V W : List C} (φ : path U ⊗ A ⟶ path V)
    (ψ : path V ⊗ B ⟶ path W) :
    Run.twoSteps (plain φ) (plain ψ) =
      pairCell φ ψ ≫ (λ_ (path W)).inv ≫ (λ_ (𝟙_ C ⊗ path W)).inv := by
  simp only [Run.twoSteps, plain, pairCell, behind_cons, behind_nil, leftCell, path, listObj]
  monoidal

variable {A A' B B' : C} {U V V' W : List C} {φ : path U ⊗ A ⟶ path V}
  {ψ : path V ⊗ B ⟶ path W} {φ' : path U ⊗ A' ⟶ path V'} {ψ' : path V' ⊗ B' ⟶ path W}

/-- Plain steps of cells that agree after a morphism of their objects factor through each
other. -/
theorem TwoFactors.of_eq {f : A' ⊗ B' ⟶ A ⊗ B}
    (h : path U ◁ f ≫ pairCell φ ψ = pairCell φ' ψ') :
    TwoFactors f (plain φ) (plain ψ) (plain φ') (plain ψ') :=
  ⟨𝟙 _, by rw [twoSteps_plain, twoSteps_plain, reassoc_of% h]; simp [Run.frontMap, path]⟩

/-- An exchange of two cells factors the original pair of plain steps through the exchanged
one. -/
theorem TwoFactors.of_exchange_inv (b : A' ⊗ B' ≅ A ⊗ B)
    (h : pairCell φ' ψ' = path U ◁ b.hom ≫ pairCell φ ψ) :
    TwoFactors b.inv (plain φ') (plain ψ') (plain φ) (plain ψ) :=
  TwoFactors.of_eq (by rw [h, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp])

end Plain

namespace WindowLabels

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] (S : BraidedGCrossed k G C) {c : G → C}
  (hc : ∀ g, S.grading.component g (c g))
  [IsSpherical C] (hnd : IsNonDegenerate C)
  (hdim : ∀ g, ∃ a : k, η_ (c g) ((c g)ᘁ : C) ≫ leftEv (c g) = a • 𝟙 (𝟙_ C))
  (L : WindowLabels G)

omit [MonoidalLinear k C] [IsSpherical C] in
/-- At the first saddle a fall and a rise behind it are a bend and a shutting. -/
theorem factors_exchange₀ :
    TwoFactors ((NeutralBraiding.ofCrossed S).β _ (component_triangle hc L.tri₄).1
        ((faceObj c L.cT L.cb L.bT)ᘁ : C)).inv
      (before (.ofCrossed S) (fallStep S c L.Bb L.Bc L.cb).map (component_triangle hc L.tri₄).1
        [c L.bT])
      (carry S (P := [c L.Bc]) (riseStep S c L.cT L.cb L.bT).map
        (component_path_singleton S (hc L.Bc)))
      (carry S (P := [c L.Bb]) (L.bendStep S).map (component_path_singleton S (hc L.Bb)))
      (before (.ofCrossed S) (L.shutStep S hc).map (component_triangle hc L.tri₄).1 [c L.cT]) := by
  have h := TwoFactors.of_exchange_inv _
    (pairCell_bend_shut (.ofCrossed S) (c L.Bc) (c L.Bb) (c L.cb) (c L.cT) (c L.bT)
      (component_triangle hc L.tri₄).1)
  have e := (h.left (𝟙 _) (ε (S.action.F L.Bc))).right
    (Functor.Monoidal.ε_η (S.action.F L.Bb)) (Category.comp_id (𝟙 _))
  simp only [id_whiskerRight, Category.comp_id] at e
  exact e.congr (before_plain _ _ _ _) (carry_plain S _ _) (carry_plain S _ _)
    (before_plain _ _ _ _)

omit [MonoidalLinear k C] [IsSpherical C] in
/-- At the first saddle a bend and a shutting are a fall and a rise behind it. -/
theorem factors_exchange₀_back :
    TwoFactors ((NeutralBraiding.ofCrossed S).β _ (component_triangle hc L.tri₄).1
        ((faceObj c L.cT L.cb L.bT)ᘁ : C)).hom
      (carry S (P := [c L.Bb]) (L.bendStep S).map (component_path_singleton S (hc L.Bb)))
      (before (.ofCrossed S) (L.shutStep S hc).map (component_triangle hc L.tri₄).1 [c L.cT])
      (before (.ofCrossed S) (fallStep S c L.Bb L.Bc L.cb).map (component_triangle hc L.tri₄).1
        [c L.bT])
      (carry S (P := [c L.Bc]) (riseStep S c L.cT L.cb L.bT).map
        (component_path_singleton S (hc L.Bc))) := by
  have h := TwoFactors.of_eq
    (pairCell_bend_shut (.ofCrossed S) (c L.Bc) (c L.Bb) (c L.cb) (c L.cT) (c L.bT)
      (component_triangle hc L.tri₄).1).symm
  have e := (h.left (ε (S.action.F L.Bb)) (𝟙 _)).right
    (Category.comp_id (𝟙 _)) (Functor.Monoidal.ε_η (S.action.F L.Bc))
  simp only [id_whiskerRight, Category.comp_id] at e
  exact e.congr (carry_plain S _ _) (before_plain _ _ _ _) (before_plain _ _ _ _)
    (carry_plain S _ _)

omit [MonoidalLinear k C] [IsSpherical C] in
/-- At the second saddle an opening and a closing are a fall behind an edge and a rise. -/
theorem factors_exchange₁ :
    TwoFactors ((NeutralBraiding.ofCrossed S).β _ (component_triangle hc L.tri_ac').2
        (faceObj c L.ce' L.cb L.be)).inv
      (before (.ofCrossed S) (L.openStep S hc).map (component_triangle hc L.tri_ac').2 [c L.ce'])
      (carry S (P := [c L.ab]) (L.closeStep S).map (component_path_singleton S (hc L.ab)))
      (carry S (P := [c L.ac]) (fallStep S c L.ce' L.cb L.be).map
        (component_path_singleton S (hc L.ac)))
      (before (.ofCrossed S) (riseStep S c L.ab L.ac L.cb).map (component_triangle hc L.tri_ac').2
        [c L.be]) := by
  have h02 : S.grading.component (L.ac * L.cb) (c L.ab) := L.tri_ac' ▸ hc L.ab
  have h := TwoFactors.of_exchange_inv _
    (pairCell_open_close (.ofCrossed S) (c L.ac) (c L.ab) (c L.cb) (c L.ce') (c L.be)
      (component_triangle hc L.tri_ac').2
      (S.grading.reversedColour_mem (hc L.ac) (hc L.cb) h02))
  have e := (h.left (𝟙 _) (ε (S.action.F L.ab))).right
    (Functor.Monoidal.ε_η (S.action.F L.ac)) (Category.comp_id (𝟙 _))
  simp only [id_whiskerRight, Category.comp_id] at e
  exact e.congr (before_plain _ _ _ _) (carry_plain S _ _) (carry_plain S _ _)
    (before_plain _ _ _ _)

omit [MonoidalLinear k C] [IsSpherical C] in
/-- At the second saddle a fall behind an edge and a rise are an opening and a closing. -/
theorem factors_exchange₁_back :
    TwoFactors ((NeutralBraiding.ofCrossed S).β _ (component_triangle hc L.tri_ac').2
        (faceObj c L.ce' L.cb L.be)).hom
      (carry S (P := [c L.ac]) (fallStep S c L.ce' L.cb L.be).map
        (component_path_singleton S (hc L.ac)))
      (before (.ofCrossed S) (riseStep S c L.ab L.ac L.cb).map (component_triangle hc L.tri_ac').2
        [c L.be])
      (before (.ofCrossed S) (L.openStep S hc).map (component_triangle hc L.tri_ac').2 [c L.ce'])
      (carry S (P := [c L.ab]) (L.closeStep S).map (component_path_singleton S (hc L.ab))) := by
  have h02 : S.grading.component (L.ac * L.cb) (c L.ab) := L.tri_ac' ▸ hc L.ab
  have h := TwoFactors.of_eq
    (pairCell_open_close (.ofCrossed S) (c L.ac) (c L.ab) (c L.cb) (c L.ce') (c L.be)
      (component_triangle hc L.tri_ac').2
      (S.grading.reversedColour_mem (hc L.ac) (hc L.cb) h02)).symm
  have e := (h.left (ε (S.action.F L.ac)) (𝟙 _)).right
    (Category.comp_id (𝟙 _)) (Functor.Monoidal.ε_η (S.action.F L.ab))
  simp only [id_whiskerRight, Category.comp_id] at e
  exact e.congr (carry_plain S _ _) (before_plain _ _ _ _) (before_plain _ _ _ _)
    (carry_plain S _ _)

omit [IsSpherical C] in
include hdim in
/-- The saddle of the second flip. -/
theorem factors_m₁ :
    TwoFactors (L.m₁ S hc) (fallStep S c L.aT L.ab L.bT).map
      (carry S (P := [c L.ab]) (L.bendStep S).map (component_path_singleton S (hc L.ab)))
      (fallStep S c L.aT L.ac L.cT).map
      (before (.ofCrossed S) (L.openStep S hc).map (component_triangle hc L.tri_ac').2
        [c L.cT]) := by
  have h02 : S.grading.component (L.ac * L.cb) (c L.ab) := L.tri_ac' ▸ hc L.ab
  obtain ⟨a, ha⟩ := hdim L.bT
  have h : TwoFactors _ _ _ _ _ := ⟨_, plain_twoSteps
    (colour_saddle (.ofCrossed S) (c L.ac) (c L.ab) (c L.aT) (c L.cb)
    (c L.cT) (c L.bT) (component_triangle hc L.tri_ac').1 (component_triangle hc L.tri_ac').2
    S.grading.unit_mem (S.grading.reversedColour_mem (hc L.ac) (hc L.cb) h02) ha)⟩
  have e := h.left (𝟙 _) (ε (S.action.F L.ab))
  simp only [id_whiskerRight, Category.comp_id] at e
  exact e.congr rfl (carry_plain S _ _) rfl
    (before_plain _ _ _ _)

include hnd hdim in
/-- The saddle of the first flip, turned half round. -/
theorem factors_m₀ :
    TwoFactors (L.m₀ S hc)
      (before (.ofCrossed S) (L.shutStep S hc).map (component_triangle hc L.tri₄).1 [c L.ce'])
      (riseStep S c L.Be L.Bc L.ce').map
      (carry S (P := [c L.Bb]) (L.closeStep S).map (component_path_singleton S (hc L.Bb)))
      (riseStep S c L.Be L.Bb L.be).map := by
  have h02 : S.grading.component (L.Bc * L.cb) (c L.Bb) := L.tri₄ ▸ hc L.Bb
  have t := S.grading.turn_mem (hc L.Bc) (hc L.cb) h02
  obtain ⟨a, ha⟩ := hdim L.Bc
  have h : TwoFactors _ _ _ _ _ := ⟨_, plain_twoSteps
    (colour_saddleTurned (.ofCrossed S) (c L.Bc) (c L.Bb) (c L.Be)
    (c L.cb) (c L.ce') (c L.be) (component_triangle hc L.tri₄).1 (component_triangle hc L.tri₄).2
    S.grading.unit_mem (S.grading.reversedColour_mem (hc L.Bc) (hc L.cb) h02)
    hnd t.1 t.2.1 t.2.2 ha)⟩
  have e := h.right (Functor.Monoidal.ε_η (S.action.F L.Bb)) (Category.comp_id (𝟙 _))
  simp only [id_whiskerRight, Category.comp_id] at e
  exact e.congr (before_plain _ _ _ _) rfl (carry_plain S _ _)
    rfl

include hnd hdim in
/-- The saddle of the second flip undone. -/
theorem factors_n₁ :
    TwoFactors (L.n₁ S hc) (fallStep S c L.aT L.ac L.cT).map
      (before (.ofCrossed S) (L.openStep S hc).map (component_triangle hc L.tri_ac').2 [c L.cT])
      (fallStep S c L.aT L.ab L.bT).map
      (carry S (P := [c L.ab]) (L.bendStep S).map (component_path_singleton S (hc L.ab))) := by
  have h02 : S.grading.component (L.ac * L.cb) (c L.ab) := L.tri_ac' ▸ hc L.ab
  have t := S.grading.curl_mem (hc L.ac) (hc L.cb) h02
  obtain ⟨a, ha⟩ := hdim L.ac
  have h : TwoFactors _ _ _ _ _ := ⟨_, plain_twoSteps
    (colour_saddleNeg (.ofCrossed S) (c L.ac) (c L.ab) (c L.aT) (c L.cb)
    (c L.cT) (c L.bT) (component_triangle hc L.tri_ac').1 (component_triangle hc L.tri_ac').2
    S.grading.unit_mem (S.grading.reversedColour_mem (hc L.ac) (hc L.cb) h02)
    hnd t.1 t.2.1 t.2.2 ha)⟩
  have e := h.right (Category.comp_id (𝟙 _)) (Functor.Monoidal.ε_η (S.action.F L.ab))
  simp only [id_whiskerRight, Category.comp_id] at e
  exact e.congr rfl (before_plain _ _ _ _) rfl
    (carry_plain S _ _)

omit [IsSpherical C] in
include hdim in
/-- The saddle of the first flip undone, turned half round. -/
theorem factors_n₀ :
    TwoFactors (L.n₀ S hc)
      (carry S (P := [c L.Bb]) (L.closeStep S).map (component_path_singleton S (hc L.Bb)))
      (riseStep S c L.Be L.Bb L.be).map
      (before (.ofCrossed S) (L.shutStep S hc).map (component_triangle hc L.tri₄).1 [c L.ce'])
      (riseStep S c L.Be L.Bc L.ce').map := by
  have h02 : S.grading.component (L.Bc * L.cb) (c L.Bb) := L.tri₄ ▸ hc L.Bb
  obtain ⟨a, ha⟩ := hdim L.be
  have h : TwoFactors _ _ _ _ _ := ⟨_, plain_twoSteps
    (colour_saddleTurnedNeg (.ofCrossed S) (c L.Bc) (c L.Bb) (c L.Be)
    (c L.cb) (c L.ce') (c L.be) (component_triangle hc L.tri₄).1
    S.grading.unit_mem (S.grading.reversedColour_mem (hc L.Bc) (hc L.cb) h02) ha)⟩
  have e := h.left (ε (S.action.F L.Bb)) (𝟙 _)
  simp only [id_whiskerRight, Category.comp_id] at e
  exact e.congr (carry_plain S _ _) rfl (before_plain _ _ _ _)
    rfl

end WindowLabels

end DefectTQFT.BookCells

end
