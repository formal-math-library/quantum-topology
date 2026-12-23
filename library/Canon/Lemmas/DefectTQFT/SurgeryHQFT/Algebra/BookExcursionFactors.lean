/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookStepCutBack
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookStepCutForward
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookStepFlips
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookStepSaddles
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookWindowFactors

/-!
# Excursions absorb cuts

An excursion makes a crossing and undoes it.  The edges that its first crossing removes are made
again by the flips, so cuts on them become loops: the sweep with these edges cut, after the
excursion, is the sweep without the cuts followed by a morphism of what is left behind.

## Main definitions

* `DefectTQFT.BookCells.InverseCuts`, `DirectCuts`: cuts of the edges that are removed.

## Main results

* `DefectTQFT.BookCells.WindowLabels.inverseExcursion_factors`: the crossing undone and made.
* `DefectTQFT.BookCells.WindowLabels.directExcursion_factors`: the crossing made and undone.
-/

open CategoryTheory MonoidalCategory TensorCat Autonomous DefectTQFT.NeutralBraiding
open DefectTQFT.BookCells.Run (Factors)

noncomputable section

universe w w' v u

namespace DefectTQFT.BookCells

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- Cuts of the edges that a crossing run backwards removes. -/
structure InverseCuts (S : BraidedGCrossed k G C) (c : G → C) (L : WindowLabels G) where
  /-- The cut. -/
  (cp : EdgeCut S (c L.cp))
  (Bn : EdgeCut S (c L.Bn))
  (En : EdgeCut S (c L.En))
  (ae : EdgeCut S (c L.ae))
  (aN : EdgeCut S (c L.aN))
  (bN : EdgeCut S (c L.bN))
  (qb : EdgeCut S (c L.qb))

/-- Cuts of edges that a crossing removes. -/
structure DirectCuts (S : BraidedGCrossed k G C) (c : G → C) (L : WindowLabels G) where
  /-- The cut. -/
  (aT : EdgeCut S (c L.aT))
  (bT : EdgeCut S (c L.bT))
  (Bc : EdgeCut S (c L.Bc))
  (Be : EdgeCut S (c L.Be))

variable [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) {c : G → C} (hc : ∀ g, S.grading.component g (c g))
  [IsSpherical C] (hnd : IsNonDegenerate C)
  (hdim : ∀ g, ∃ a : k, η_ (c g) ((c g)ᘁ : C) ≫ leftEv (c g) = a • 𝟙 (𝟙_ C))

namespace WindowLabels

variable (L : WindowLabels G) {i j : C}

/-- The steps with the edges cut that a crossing run backwards removes, in its window. -/
def inverseCutCells (κ : InverseCuts S c L) (K : WindowCells S c L.next j i) :
    WindowCells S c L.next j i :=
  { K with
    t₁ := (riseStep S c L.cT L.cp L.pT).riseLow κ.cp
    t₂ := ((riseStep S c L.En L.Bn L.ce').riseHigh κ.En).riseLow κ.Bn
    t₄ := (fallStep S c L.En L.Ba L.ae).fallHigh (hc L.Ba) κ.ae
    t₅ := (riseStep S c L.aN L.ae L.eT).riseHigh κ.aN
    t₇ := (fallStep S c L.aN L.ab L.bN).fallHigh (hc L.ab) κ.bN
    t₈ := (fallStep S c L.Bb L.Bq L.qb).fallHigh (hc L.Bq) κ.qb }

/-- The steps with the edges cut that a crossing removes and no other. -/
def directCutCells (κ : DirectCuts S c L) (K : WindowCells S c L.toWindowEdges i j) :
    WindowCells S c L.toWindowEdges i j :=
  { K with
    t₁ := (riseStep S c L.aT L.ap L.pT).riseHigh κ.aT
    t₃ := (fallStep S c L.aT L.ab L.bT).fallHigh (hc L.ab) κ.bT
    t₆ := ((riseStep S c L.Be L.Bc L.ce').riseHigh κ.Be).riseLow κ.Bc }

variable (hi : S.grading.component 1 i) (hj : S.grading.component 1 j)
  (s : Step S (L.ab * L.ab'⁻¹) [c L.ab] i [c L.ab'])
  (s' : Step S (L.ce * L.ce'⁻¹) [c L.ce] j [c L.ce']) (R : C)

include hnd hdim in
/-- **A crossing undone and made again absorbs cuts**, whatever the steps at `t₃` and `t₆`; the
edge behind the window may be cut. -/
theorem inverseExcursion_factors (κ : InverseCuts S c L) (κ₉ : EdgeCut S (c L.qT))
    (P₃ : Step S 1 [c L.cT] (faceObj c L.cT L.ce L.eT) [c L.ce, c L.eT])
    (P₆ : Step S 1 [c L.Ba, c L.ab'] ((faceObj c L.Bb L.Ba L.ab')ᘁ : C) [c L.Bb]) :
    Factors
      (L.next.run S hc (L.inverseCutCells S hc κ
        { WindowCells.plain S L.next s' s with
          t₃ := P₃, t₆ := P₆, t₉ := (riseStep S c L.qT L.qb L.bN).riseHigh κ₉ }) hj hi)
      (L.next.run S hc { WindowCells.plain S L.next s' s with
          t₃ := P₃, t₆ := P₆, t₉ := (riseStep S c L.qT L.qb L.bN).riseHigh κ₉ } hj hi)
      (L.forward S hc hi j R ≫ L.backward S hc hi j R) := by
  let K : WindowCells S c L.toWindowEdges i j :=
    { WindowCells.plain S L.toWindowEdges s s' with
      t₇ := P₃, t₂ := P₆, t₉ := (riseStep S c L.qT L.qe L.eT).riseHigh κ₉ }
  have h₁ := L.flipsBack_factors S hc hi hj R K (fallStep S c L.aT L.ac L.cT)
    (fallStep S c L.ce' L.cb L.be) (riseStep S c L.ab L.ac L.cb) (riseStep S c L.Be L.Bb L.be)
    (fallStep S c L.ap L.ac L.cp) ((riseStep S c L.cT L.cp L.pT).riseLow κ.cp)
    ((fallStep S c L.Bb L.Bq L.qb).fallHigh (hc L.Bq) κ.qb) (riseStep S c L.qe L.qb L.be)
    ((riseStep S c L.ae L.ac L.ce').riseHigh κ.ae) (fallStep S c L.ae L.ab L.be)
    ((riseStep S c L.bN L.be L.eT).riseHigh κ.bN) ((riseStep S c L.qT L.qb L.bN).riseHigh κ₉)
    ((riseStep S c L.aN L.ae L.eT).riseHigh κ.aN)
    ((fallStep S c L.aN L.ab L.bN).fallHigh (hc L.ab) κ.bN) (fallStep S c L.Bp L.Bn L.cp)
    ((fallStep S c L.Bn L.Ba L.ac).fallLong κ.Bn)
    (((riseStep S c L.En L.Bn L.ce').riseHigh κ.En).riseLow κ.Bn)
    ((fallStep S c L.En L.Ba L.ae).fallHigh (hc L.Ba) κ.ae)
    (L.cutFactors_n₂ S hc κ.cp) (L.cutFactors_n₃ S hc κ.qb) (L.cutFactors_n₄ S hc κ.ae)
    ((L.cutFactors_n₅ S hc κ.bN).postCut (cutEdge κ₉.map [])) (L.cutFactors_n₆ S hc κ.aN κ.bN)
    (L.cutFactors_n₇ S hc κ.Bn)
    (L.cutFactors_n₈ S hc κ.Bn κ.En κ.ae)
  have h₂ := L.saddlesBack_factors S hc hi hj R K (fallStep S c L.aT L.ac L.cT)
    (fallStep S c L.ce' L.cb L.be) (riseStep S c L.ab L.ac L.cb) (riseStep S c L.Be L.Bb L.be)
    (L.bendStep S) (L.shutStep S hc) (L.openStep S hc) (L.closeStep S)
    (L.factors_exchange₀_back S hc) (L.factors_exchange₁_back S hc) (factors_n₁ S hc hnd hdim L)
    (factors_n₀ S hc hdim L)
  have h₃ := L.saddles_factors S hc hi hj R K (fallStep S c L.aT L.ac L.cT)
    (fallStep S c L.ce' L.cb L.be) (riseStep S c L.ab L.ac L.cb) (riseStep S c L.Be L.Bb L.be)
    (L.bendStep S) (L.shutStep S hc) (L.openStep S hc) (L.closeStep S)
    (L.factors_exchange₀ S hc) (L.factors_exchange₁ S hc) (factors_m₁ S hc hdim L)
    (factors_m₀ S hc hnd hdim L)
  have h₄ := L.flips_factors S hc hi hj R K (fallStep S c L.aT L.ac L.cT)
    (fallStep S c L.ce' L.cb L.be) (riseStep S c L.ab L.ac L.cb) (riseStep S c L.Be L.Bb L.be)
    (fallStep S c L.ap L.ac L.cp) (riseStep S c L.cT L.cp L.pT) (fallStep S c L.Bb L.Bq L.qb)
    (riseStep S c L.qe L.qb L.be) (riseStep S c L.ae L.ac L.ce') (fallStep S c L.ae L.ab L.be)
    (riseStep S c L.bN L.be L.eT) ((riseStep S c L.qT L.qb L.bN).riseHigh κ₉)
    (riseStep S c L.aN L.ae L.eT)
    (fallStep S c L.aN L.ab L.bN) (fallStep S c L.Bp L.Bn L.cp) (fallStep S c L.Bn L.Ba L.ac)
    (riseStep S c L.En L.Bn L.ce') (fallStep S c L.En L.Ba L.ae)
    (factors_m₂ S hc hdim L) (factors_m₃ S hc hdim L) (factors_m₄ S hc hdim L)
    ((factors_m₅ S hc hdim L).postCut (cutEdge κ₉.map []))
    (factors_m₆ S hc hdim L) (factors_m₇ S hc hdim L) (factors_m₈ S hc hdim L)
  exact (h₁.trans h₂).trans (h₃.trans h₄)

include hnd hdim in
/-- **A crossing made and undone absorbs cuts**; the edge behind the window may be cut. -/
theorem directExcursion_factors (κ : DirectCuts S c L) (κ₉ : EdgeCut S (c L.qT)) :
    Factors
      (L.toWindowEdges.run S hc
        (L.directCutCells S hc κ { WindowCells.plain S L.toWindowEdges s s' with
          t₉ := (riseStep S c L.qT L.qe L.eT).riseHigh κ₉ }) hi hj)
      (L.toWindowEdges.run S hc { WindowCells.plain S L.toWindowEdges s s' with
          t₉ := (riseStep S c L.qT L.qe L.eT).riseHigh κ₉ } hi hj)
      (L.backward S hc hi j R ≫ L.forward S hc hi j R) := by
  let K' : WindowCells S c L.toWindowEdges i j := { WindowCells.plain S L.toWindowEdges s s' with
    t₉ := (riseStep S c L.qT L.qe L.eT).riseHigh κ₉ }
  let K := L.directCutCells S hc κ K'
  have h₁ := L.saddles_factors S hc hi hj R K (fallStep S c L.aT L.ac L.cT)
    (fallStep S c L.ce' L.cb L.be) (riseStep S c L.ab L.ac L.cb)
    ((riseStep S c L.Be L.Bb L.be).riseHigh κ.Be)
    (L.bendStep S) (L.shutStep S hc) (L.openStep S hc) (L.closeStep S)
    (L.factors_exchange₀ S hc) (L.factors_exchange₁ S hc)
    (L.cutFactors_m₁ S hc κ.bT) (cutFactors_m₀ S hc hnd L κ.Bc κ.Be)
  have h₂ := L.flips_factors S hc hi hj R K (fallStep S c L.aT L.ac L.cT)
    (fallStep S c L.ce' L.cb L.be) (riseStep S c L.ab L.ac L.cb)
    ((riseStep S c L.Be L.Bb L.be).riseHigh κ.Be)
    (fallStep S c L.ap L.ac L.cp) (riseStep S c L.cT L.cp L.pT) (fallStep S c L.Bb L.Bq L.qb)
    (riseStep S c L.qe L.qb L.be) (riseStep S c L.ae L.ac L.ce') (fallStep S c L.ae L.ab L.be)
    (riseStep S c L.bN L.be L.eT) ((riseStep S c L.qT L.qb L.bN).riseHigh κ₉)
    (riseStep S c L.aN L.ae L.eT)
    (fallStep S c L.aN L.ab L.bN) (fallStep S c L.Bp L.Bn L.cp) (fallStep S c L.Bn L.Ba L.ac)
    (riseStep S c L.En L.Bn L.ce') (fallStep S c L.En L.Ba L.ae)
    (L.cutFactors_m₂ S hc κ.aT) (L.cutFactors_m₃ S hc κ.Be) (factors_m₄ S hc hdim L)
    ((factors_m₅ S hc hdim L).postCut (cutEdge κ₉.map [])) (factors_m₆ S hc hdim L)
    (factors_m₇ S hc hdim L)
    (factors_m₈ S hc hdim L)
  have h₃ := L.flipsBack_factors S hc hi hj R K' (fallStep S c L.aT L.ac L.cT)
    (fallStep S c L.ce' L.cb L.be) (riseStep S c L.ab L.ac L.cb) (riseStep S c L.Be L.Bb L.be)
    (fallStep S c L.ap L.ac L.cp) (riseStep S c L.cT L.cp L.pT) (fallStep S c L.Bb L.Bq L.qb)
    (riseStep S c L.qe L.qb L.be) (riseStep S c L.ae L.ac L.ce') (fallStep S c L.ae L.ab L.be)
    (riseStep S c L.bN L.be L.eT) ((riseStep S c L.qT L.qb L.bN).riseHigh κ₉)
    (riseStep S c L.aN L.ae L.eT)
    (fallStep S c L.aN L.ab L.bN) (fallStep S c L.Bp L.Bn L.cp) (fallStep S c L.Bn L.Ba L.ac)
    (riseStep S c L.En L.Bn L.ce') (fallStep S c L.En L.Ba L.ae)
    (factors_n₂ S hc hdim L) (factors_n₃ S hc hdim L) (factors_n₄ S hc hdim L)
    ((factors_n₅ S hc hdim L).postCut (cutEdge κ₉.map []))
    (factors_n₆ S hc hdim L) (factors_n₇ S hc hdim L) (factors_n₈ S hc hdim L)
  have h₄ := L.saddlesBack_factors S hc hi hj R K' (fallStep S c L.aT L.ac L.cT)
    (fallStep S c L.ce' L.cb L.be) (riseStep S c L.ab L.ac L.cb) (riseStep S c L.Be L.Bb L.be)
    (L.bendStep S) (L.shutStep S hc) (L.openStep S hc) (L.closeStep S)
    (L.factors_exchange₀_back S hc) (L.factors_exchange₁_back S hc) (factors_n₁ S hc hnd hdim L)
    (factors_n₀ S hc hdim L)
  exact (h₁.trans h₂).trans (h₃.trans h₄)

end WindowLabels

end DefectTQFT.BookCells

end
