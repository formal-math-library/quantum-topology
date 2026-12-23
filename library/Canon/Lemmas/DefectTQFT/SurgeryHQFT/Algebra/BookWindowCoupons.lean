/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookBackProgramme
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookPicture
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookWindowLabels

/-!
# The coupons of a crossing with colours

Each of the nine flips of a crossing has a coupon in the colours of the window, an upright one
or one with some legs turned round, and so has each of the flips run backwards.

## Main definitions

* `DefectTQFT.BookCells.tetraColour`, `tetraNegColour`: the two coupons in the colours of degrees.
* `DefectTQFT.BookCells.WindowLabels.m₀` to `m₈`, `n₀` to `n₈`: the coupons of a crossing and
  those of the crossing run backwards.
* `DefectTQFT.BookCells.WindowLabels.bendStep`, `shutStep`, `openStep`, `closeStep`: the cells
  between the two saddles.
* `DefectTQFT.BookCells.WindowLabels.forward`, `backward`: the programmes with these coupons.
-/

open CategoryTheory MonoidalCategory TensorCat Autonomous DefectTQFT.NeutralBraiding
open DefectTQFT.BookPicture (turnRight turnLeft saddle saddleTurned)
open CategoryTheory.PivotalCategoryB (leftDualPairing)

noncomputable section

universe w w' v u

namespace DefectTQFT.BookCells

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [RightRigidCategory C]
  [PivotalCategoryB C] (S : BraidedGCrossed k G C) {c : G → C}
  (hc : ∀ g, S.grading.component g (c g))

/-- The coupon of four triangles in the colours of their degrees. -/
def tetraColour (e01 e02 e03 e12 e13 e23 : G) (h : e02 = e01 * e12) :
    faceObj c e03 e01 e13 ⊗ faceObj c e13 e12 e23 ⟶
      faceObj c e03 e02 e23 ⊗ faceObj c e02 e01 e12 :=
  (NeutralBraiding.ofCrossed S).tetra ((c e03)ᘁ : C) (c e01) (c e12) (c e23) (leftEv (c e13))
    (η_ (c e02) ((c e02)ᘁ : C)) (component_triangle hc h).1

/-- The coupon of four triangles in the colours of their degrees, negative. -/
def tetraNegColour (e01 e02 e03 e12 e13 e23 : G) (h : e02 = e01 * e12) :
    faceObj c e03 e02 e23 ⊗ faceObj c e02 e01 e12 ⟶
      faceObj c e03 e01 e13 ⊗ faceObj c e13 e12 e23 :=
  (NeutralBraiding.ofCrossed S).tetraNeg ((c e03)ᘁ : C) (c e01) (c e12) (c e23)
    (leftEv (c e02)) (η_ (c e13) ((c e13)ᘁ : C)) (component_triangle hc h).1

/-- The crossing of the first and last triangle of a saddle. -/
def saddleBraid {e01 e02 e12 : G} (e13 e23 : G) (h : e02 = e01 * e12) :
    ((faceObj c e02 e01 e12)ᘁ : C) ⊗ faceObj c e13 e12 e23 ⟶
      faceObj c e13 e12 e23 ⊗ ((faceObj c e02 e01 e12)ᘁ : C) :=
  ((NeutralBraiding.ofCrossed S).β _ (component_triangle hc h).2 _).hom

/-- The crossing of the first and last triangle of a negative saddle. -/
def saddleBraidNeg {e01 e02 e12 : G} (e13 e23 : G) (h : e02 = e01 * e12) :
    ((faceObj c e13 e12 e23)ᘁ : C) ⊗ faceObj c e02 e01 e12 ⟶
      faceObj c e02 e01 e12 ⊗ ((faceObj c e13 e12 e23)ᘁ : C) :=
  ((NeutralBraiding.ofCrossed S).β _ (component_triangle hc h).1 _).inv

namespace WindowLabels

variable (L : WindowLabels G)

/-- The coupon of the first flip, a saddle turned half round. -/
def m₀ : faceObj c L.ce' L.cb L.be ⊗ ((faceObj c L.Be L.Bb L.be)ᘁ : C) ⟶
    faceObj c L.Bb L.Bc L.cb ⊗ ((faceObj c L.Be L.Bc L.ce')ᘁ : C) :=
  saddleTurned
    (turnRight
      (turnRight (tetraColour S hc L.Bc L.Bb L.Be L.cb L.ce' L.be L.tri₄) (η_ _ _) (ε_ _ _))
      (η_ _ _) (ε_ _ _))
    (saddleBraid S hc L.ce' L.be L.tri₄) (η_ _ _) (leftEv _)

/-- The coupon of the second flip, a saddle. -/
def m₁ : faceObj c L.aT L.ac L.cT ⊗ ((faceObj c L.ab L.ac L.cb)ᘁ : C) ⟶
    faceObj c L.aT L.ab L.bT ⊗ ((faceObj c L.cT L.cb L.bT)ᘁ : C) :=
  saddle (tetraColour S hc L.ac L.ab L.aT L.cb L.cT L.bT L.tri_ac')
    (saddleBraid S hc L.cT L.bT L.tri_ac') (η_ _ _) (leftEv _)

/-- The coupon of the third flip, turned to the left. -/
def m₂ : faceObj c L.ap L.ac L.cp ⊗ ((faceObj c L.cT L.cp L.pT)ᘁ : C) ⟶
    ((faceObj c L.aT L.ap L.pT)ᘁ : C) ⊗ faceObj c L.aT L.ac L.cT :=
  turnLeft (tetraNegColour S hc L.ac L.ap L.aT L.cp L.cT L.pT L.tri_cp)
    (@ExactPairing.coevaluation C _ _ _ _ (leftDualPairing _)) (leftEv _)

/-- The coupon of the fourth flip, turned to the left. -/
def m₃ : faceObj c L.Bb L.Bq L.qb ⊗ ((faceObj c L.qe L.qb L.be)ᘁ : C) ⟶
    ((faceObj c L.Be L.Bb L.be)ᘁ : C) ⊗ faceObj c L.Be L.Bq L.qe :=
  turnLeft (tetraNegColour S hc L.Bq L.Bb L.Be L.qb L.qe L.be L.tri_qb)
    (@ExactPairing.coevaluation C _ _ _ _ (leftDualPairing _)) (leftEv _)

/-- The coupon of the fifth flip, turned to the right. -/
def m₄ : ((faceObj c L.ae L.ac L.ce')ᘁ : C) ⊗ faceObj c L.ae L.ab L.be ⟶
    faceObj c L.ce' L.cb L.be ⊗ ((faceObj c L.ab L.ac L.cb)ᘁ : C) :=
  turnRight (tetraNegColour S hc L.ac L.ab L.ae L.cb L.ce' L.be L.tri_ac') (η_ _ _) (ε_ _ _)

/-- The coupon of the sixth flip, turned half round. -/
def m₅ : ((faceObj c L.bN L.be L.eT)ᘁ : C) ⊗ ((faceObj c L.qT L.qb L.bN)ᘁ : C) ⟶
    ((faceObj c L.qe L.qb L.be)ᘁ : C) ⊗ ((faceObj c L.qT L.qe L.eT)ᘁ : C) :=
  turnRight
    (turnRight (tetraNegColour S hc L.qb L.qe L.qT L.be L.bN L.eT L.tri_qb') (η_ _ _) (ε_ _ _))
    (η_ _ _) (ε_ _ _)

/-- The coupon of the seventh flip, turned to the right. -/
def m₆ : ((faceObj c L.aN L.ae L.eT)ᘁ : C) ⊗ faceObj c L.aN L.ab L.bN ⟶
    faceObj c L.ae L.ab L.be ⊗ ((faceObj c L.bN L.be L.eT)ᘁ : C) :=
  turnRight (tetraColour S hc L.ab L.ae L.aN L.be L.bN L.eT L.tri_ae) (η_ _ _) (ε_ _ _)

/-- The coupon of the eighth flip. -/
def m₇ : faceObj c L.Bp L.Bn L.cp ⊗ faceObj c L.Bn L.Ba L.ac ⟶
    faceObj c L.Bp L.Ba L.ap ⊗ faceObj c L.ap L.ac L.cp :=
  tetraNegColour S hc L.Ba L.Bn L.Bp L.ac L.ap L.cp L.tri_Bn

/-- The coupon of the ninth flip, turned to the right. -/
def m₈ : ((faceObj c L.En L.Bn L.ce')ᘁ : C) ⊗ faceObj c L.En L.Ba L.ae ⟶
    faceObj c L.Bn L.Ba L.ac ⊗ ((faceObj c L.ae L.ac L.ce')ᘁ : C) :=
  turnRight (tetraColour S hc L.Ba L.Bn L.En L.ac L.ae L.ce' L.tri_Bn) (η_ _ _) (ε_ _ _)

/-- The coupon of the first flip undone. -/
def n₀ : faceObj c L.Bb L.Bc L.cb ⊗ ((faceObj c L.Be L.Bc L.ce')ᘁ : C) ⟶
    faceObj c L.ce' L.cb L.be ⊗ ((faceObj c L.Be L.Bb L.be)ᘁ : C) :=
  saddleTurned
    (turnRight
      (turnRight (tetraNegColour S hc L.Bc L.Bb L.Be L.cb L.ce' L.be L.tri₄) (η_ _ _) (ε_ _ _))
      (η_ _ _) (ε_ _ _))
    (saddleBraidNeg S hc L.ce' L.be L.tri₄) (η_ _ _) (leftEv _)

/-- The coupon of the second flip undone. -/
def n₁ : faceObj c L.aT L.ab L.bT ⊗ ((faceObj c L.cT L.cb L.bT)ᘁ : C) ⟶
    faceObj c L.aT L.ac L.cT ⊗ ((faceObj c L.ab L.ac L.cb)ᘁ : C) :=
  saddle (tetraNegColour S hc L.ac L.ab L.aT L.cb L.cT L.bT L.tri_ac')
    (saddleBraidNeg S hc L.cT L.bT L.tri_ac') (η_ _ _) (leftEv _)

/-- The coupon of the third flip undone. -/
def n₂ : ((faceObj c L.aT L.ap L.pT)ᘁ : C) ⊗ faceObj c L.aT L.ac L.cT ⟶
    faceObj c L.ap L.ac L.cp ⊗ ((faceObj c L.cT L.cp L.pT)ᘁ : C) :=
  turnRight (tetraColour S hc L.ac L.ap L.aT L.cp L.cT L.pT L.tri_cp) (η_ _ _) (ε_ _ _)

/-- The coupon of the fourth flip undone. -/
def n₃ : ((faceObj c L.Be L.Bb L.be)ᘁ : C) ⊗ faceObj c L.Be L.Bq L.qe ⟶
    faceObj c L.Bb L.Bq L.qb ⊗ ((faceObj c L.qe L.qb L.be)ᘁ : C) :=
  turnRight (tetraColour S hc L.Bq L.Bb L.Be L.qb L.qe L.be L.tri_qb) (η_ _ _) (ε_ _ _)

/-- The coupon of the fifth flip undone. -/
def n₄ : faceObj c L.ce' L.cb L.be ⊗ ((faceObj c L.ab L.ac L.cb)ᘁ : C) ⟶
    ((faceObj c L.ae L.ac L.ce')ᘁ : C) ⊗ faceObj c L.ae L.ab L.be :=
  turnLeft (tetraColour S hc L.ac L.ab L.ae L.cb L.ce' L.be L.tri_ac')
    (@ExactPairing.coevaluation C _ _ _ _ (leftDualPairing _)) (leftEv _)

/-- The coupon of the sixth flip undone. -/
def n₅ : ((faceObj c L.qe L.qb L.be)ᘁ : C) ⊗ ((faceObj c L.qT L.qe L.eT)ᘁ : C) ⟶
    ((faceObj c L.bN L.be L.eT)ᘁ : C) ⊗ ((faceObj c L.qT L.qb L.bN)ᘁ : C) :=
  turnRight
    (turnRight (tetraColour S hc L.qb L.qe L.qT L.be L.bN L.eT L.tri_qb') (η_ _ _) (ε_ _ _))
    (η_ _ _) (ε_ _ _)

/-- The coupon of the seventh flip undone. -/
def n₆ : faceObj c L.ae L.ab L.be ⊗ ((faceObj c L.bN L.be L.eT)ᘁ : C) ⟶
    ((faceObj c L.aN L.ae L.eT)ᘁ : C) ⊗ faceObj c L.aN L.ab L.bN :=
  turnLeft (tetraNegColour S hc L.ab L.ae L.aN L.be L.bN L.eT L.tri_ae)
    (@ExactPairing.coevaluation C _ _ _ _ (leftDualPairing _)) (leftEv _)

/-- The coupon of the eighth flip undone. -/
def n₇ : faceObj c L.Bp L.Ba L.ap ⊗ faceObj c L.ap L.ac L.cp ⟶
    faceObj c L.Bp L.Bn L.cp ⊗ faceObj c L.Bn L.Ba L.ac :=
  tetraColour S hc L.Ba L.Bn L.Bp L.ac L.ap L.cp L.tri_Bn

/-- The coupon of the ninth flip undone. -/
def n₈ : faceObj c L.Bn L.Ba L.ac ⊗ ((faceObj c L.ae L.ac L.ce')ᘁ : C) ⟶
    ((faceObj c L.En L.Bn L.ce')ᘁ : C) ⊗ faceObj c L.En L.Ba L.ae :=
  turnLeft (tetraNegColour S hc L.Ba L.Bn L.En L.ac L.ae L.ce' L.tri_Bn)
    (@ExactPairing.coevaluation C _ _ _ _ (leftDualPairing _)) (leftEv _)

/-- The edge `bT` bent at the saddle. -/
abbrev bendStep : Step S 1 [c L.bT] ((faceObj c L.cT L.cb L.bT)ᘁ : C)
    [((c L.cb)ᘁ : C), c L.cT] :=
  .ofCell S.grading.unit_mem (bendEdge _ _ _)

/-- The edge `Bb` and the bent one shut. -/
abbrev shutStep : Step S 1 [c L.Bb, ((c L.cb)ᘁ : C)] (faceObj c L.Bb L.Bc L.cb) [c L.Bc] :=
  .ofCell S.grading.unit_mem (shutEdge (.ofCrossed S) _ _ _ (component_triangle hc L.tri₄).1)

/-- The edge `ac` opened. -/
abbrev openStep : Step S 1 [c L.ac] ((faceObj c L.ab L.ac L.cb)ᘁ : C)
    [c L.ab, ((c L.cb)ᘁ : C)] :=
  .ofCell S.grading.unit_mem (openEdge (.ofCrossed S) _ _ _ (component_triangle hc L.tri_ac').2)

/-- The bent edge and `ce'` closed. -/
abbrev closeStep : Step S 1 [((c L.cb)ᘁ : C), c L.ce'] (faceObj c L.ce' L.cb L.be) [c L.be] :=
  .ofCell S.grading.unit_mem (closeEdge _ _ _)

/-- The objects of a window in the order of the sweep, in front of further ones. -/
abbrev _root_.DefectTQFT.BookCells.windowObj (c : G → C) (L : WindowEdges G) (i j R : C) : C :=
  faceObj c L.Bp L.Ba L.ap ⊗ (((faceObj c L.aT L.ap L.pT)ᘁ : C) ⊗
    (faceObj c L.aT L.ab L.bT ⊗ (i ⊗ (((faceObj c L.Bb L.Ba L.ab')ᘁ : C) ⊗
      (faceObj c L.Bb L.Bc L.cb ⊗ (((faceObj c L.cT L.cb L.bT)ᘁ : C) ⊗
        (faceObj c L.cT L.ce L.eT ⊗ (j ⊗ (((faceObj c L.Be L.Bc L.ce')ᘁ : C) ⊗
          (faceObj c L.Be L.Bq L.qe ⊗ (((faceObj c L.qT L.qe L.eT)ᘁ : C) ⊗ R)))))))))))

variable {i : C} (hi : S.grading.component 1 i) (j R : C)

/-- **The programme of a crossing with colours**, from the objects after it to those before. -/
def forward : windowObj c L.next j i R ⟶ windowObj c L.toWindowEdges i j R :=
  flipProgramme (.ofCrossed S) (L.m₂ S hc) (L.m₃ S hc) (L.m₄ S hc) (L.m₅ S hc) (L.m₆ S hc)
      (L.m₇ S hc) (L.m₈ S hc) hi (component_triangle hc L.tri₂).2
      (component_triangle hc L.tri_qb).1
      (component_triangle hc L.tri_Bn).1 R ≫
    saddleProgramme (.ofCrossed S) (L.m₀ S hc) (L.m₁ S hc) hi (component_triangle hc L.tri₂).2
      (component_triangle hc L.tri₄).1 (component_triangle hc L.tri_ac').2 R

/-- **The programme of a crossing run backwards, with colours**. -/
def backward : windowObj c L.toWindowEdges i j R ⟶ windowObj c L.next j i R :=
  saddleProgrammeBack (.ofCrossed S) (L.n₀ S hc) (L.n₁ S hc) hi (component_triangle hc L.tri₂).2
      (component_triangle hc L.tri₄).1 (component_triangle hc L.tri_ac').2 R ≫
    flipProgrammeBack (.ofCrossed S) (L.n₂ S hc) (L.n₃ S hc) (L.n₄ S hc) (L.n₅ S hc) (L.n₆ S hc)
      (L.n₇ S hc) (L.n₈ S hc) hi (component_triangle hc L.tri₂).2
      (component_triangle hc L.tri_qb).1
      (component_triangle hc L.tri_Bn).1 R

end WindowLabels

end DefectTQFT.BookCells

end
