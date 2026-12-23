/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.Crossing
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.Page
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookBackProgramme
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookPicture
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookWindowCoupons
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookWindowFlips

/-!
# The flips of a crossing on the objects of a page

Each of the nine flips of a crossing is a coupon of a tetrahedron with the corners in increasing
order, upright or with legs turned round.  With their colours they make the programme that is
applied to the objects of the window in the order of the sweep: the forward one takes the objects
after a crossing to those before it, the backward one those before it to those after it.

## Main definitions

* `DefectTQFT.BookPage.windowObj`: the objects of a window.
* `DefectTQFT.BookPage.windowProgramme`, `windowProgrammeBack`: the two programmes.
* `DefectTQFT.BookPage.crossMap`, `crossMapBack`: the same in a row.
-/

open CategoryTheory MonoidalCategory TensorCat
open CategoryTheory.PivotalCategoryB (leftDualPairing)
open DefectTQFT.BookCells DefectTQFT.NeutralBraiding

noncomputable section

universe w w' v u

namespace DefectTQFT.BookPage

variable {k : Type w} [Field k] {G : Type w'} [Group G] {ι : Type}

/-- The first three corners of each tetrahedron make a triangle with product degrees. -/
theorem crossTetra_face {d : ι → G} {u ut : G} {a b : Block G ι} {g q qt : G}
    (h : IsWindow d u ut a b g q qt) (m : Fin 9) :
    (crossTetra d u ut a b g q qt m).g02 =
      (crossTetra d u ut a b g q qt m).g01 * (crossTetra d u ut a b g q qt m).g12 := by
  fin_cases m
  · exact h.middle_leg
  · exact h.crossGap_mul
  · exact (mul_inv_cancel_left _ _).symm
  · exact (mul_inv_cancel_left _ _).symm
  · exact h.crossGap_mul
  · exact h.crossNext_mul
  · exact eq_mul_inv_of_mul_eq h.crossGap_mul.symm
  · exact (mul_inv_cancel_left _ _).symm
  · exact (mul_inv_cancel_left _ _).symm

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)

/-! ### The coupons -/

section Coupons

variable (T : Tetra G) (h : T.g02 = T.g01 * T.g12)

/-- The colour of the triangle of the first three corners. -/
abbrev T012 : C := triangle ((col S c T.g02)ᘁ) (col S c T.g01) (col S c T.g12)
/-- The colour of the triangle without the corner `2`. -/
abbrev T013 : C := triangle ((col S c T.g03)ᘁ) (col S c T.g01) (col S c T.g13)
/-- The colour of the triangle without the corner `1`. -/
abbrev T023 : C := triangle ((col S c T.g03)ᘁ) (col S c T.g02) (col S c T.g23)
/-- The colour of the triangle of the last three corners. -/
abbrev T123 : C := triangle ((col S c T.g13)ᘁ) (col S c T.g12) (col S c T.g23)

/-- The coupon of a positive tetrahedron. -/
def positive : T013 S c T ⊗ T123 S c T ⟶ T023 S c T ⊗ T012 S c T :=
  tetraColour S (c := col S c) (fun g => (c g).property) T.g01 T.g02 T.g03 T.g12 T.g13 T.g23 h

/-- The coupon of a negative tetrahedron. -/
def negative : T023 S c T ⊗ T012 S c T ⟶ T013 S c T ⊗ T123 S c T :=
  tetraNegColour S (c := col S c) (fun g => (c g).property) T.g01 T.g02 T.g03 T.g12 T.g13 T.g23 h

/-- A positive coupon turned at the right. -/
def positiveRight : ((T023 S c T)ᘁ : C) ⊗ T013 S c T ⟶ T012 S c T ⊗ ((T123 S c T)ᘁ : C) :=
  BookPicture.turnRight (positive S c T h) (η_ (T123 S c T) _) (ε_ (T023 S c T) _)

/-- A positive coupon turned at the left. -/
def positiveLeft : T123 S c T ⊗ ((T012 S c T)ᘁ : C) ⟶ ((T013 S c T)ᘁ : C) ⊗ T023 S c T :=
  BookPicture.turnLeft (positive S c T h)
    (@ExactPairing.coevaluation C _ _ ((T013 S c T)ᘁ : C) _ (leftDualPairing (T013 S c T)))
    (leftEv (T012 S c T))

/-- A negative coupon turned at the right. -/
def negativeRight : ((T013 S c T)ᘁ : C) ⊗ T023 S c T ⟶ T123 S c T ⊗ ((T012 S c T)ᘁ : C) :=
  BookPicture.turnRight (negative S c T h) (η_ (T012 S c T) _) (ε_ (T013 S c T) _)

/-- A negative coupon turned at the left. -/
def negativeLeft : T012 S c T ⊗ ((T123 S c T)ᘁ : C) ⟶ ((T023 S c T)ᘁ : C) ⊗ T013 S c T :=
  BookPicture.turnLeft (negative S c T h)
    (@ExactPairing.coevaluation C _ _ ((T023 S c T)ᘁ : C) _ (leftDualPairing (T023 S c T)))
    (leftEv (T123 S c T))

/-- A positive coupon turned half round. -/
def positiveHalf :
    ((T012 S c T)ᘁ : C) ⊗ ((T023 S c T)ᘁ : C) ⟶ ((T123 S c T)ᘁ : C) ⊗ ((T013 S c T)ᘁ : C) :=
  BookPicture.turnRight (positiveRight S c T h) (η_ (T013 S c T) _) (ε_ (T012 S c T) _)

/-- A negative coupon turned half round. -/
def negativeHalf :
    ((T123 S c T)ᘁ : C) ⊗ ((T013 S c T)ᘁ : C) ⟶ ((T012 S c T)ᘁ : C) ⊗ ((T023 S c T)ᘁ : C) :=
  BookPicture.turnRight (negativeRight S c T h) (η_ (T023 S c T) _) (ε_ (T123 S c T) _)

/-- The saddle of a positive coupon. -/
def positiveSaddle : T013 S c T ⊗ ((T012 S c T)ᘁ : C) ⟶ T023 S c T ⊗ ((T123 S c T)ᘁ : C) :=
  BookPicture.saddle (positive S c T h)
    ((NeutralBraiding.ofCrossed S).β _ (faceDual_mem S c h) (T123 S c T)).hom
    (η_ (T123 S c T) _) (leftEv (T012 S c T))

/-- The saddle of a negative coupon. -/
def negativeSaddle : T023 S c T ⊗ ((T123 S c T)ᘁ : C) ⟶ T013 S c T ⊗ ((T012 S c T)ᘁ : C) :=
  BookPicture.saddle (negative S c T h)
    ((NeutralBraiding.ofCrossed S).β _ (face_mem S c h) ((T123 S c T)ᘁ : C)).inv
    (η_ (T012 S c T) _) (leftEv (T123 S c T))

/-- The saddle of a positive coupon turned half round. -/
def positiveSaddleTurned : T123 S c T ⊗ ((T023 S c T)ᘁ : C) ⟶ T012 S c T ⊗ ((T013 S c T)ᘁ : C) :=
  BookPicture.saddleTurned (positiveHalf S c T h)
    ((NeutralBraiding.ofCrossed S).β _ (faceDual_mem S c h) (T123 S c T)).hom
    (η_ (T012 S c T) _) (leftEv (T123 S c T))

/-- The saddle of a negative coupon turned half round. -/
def negativeSaddleTurned : T012 S c T ⊗ ((T013 S c T)ᘁ : C) ⟶ T123 S c T ⊗ ((T023 S c T)ᘁ : C) :=
  BookPicture.saddleTurned (negativeHalf S c T h)
    ((NeutralBraiding.ofCrossed S).β _ (face_mem S c h) ((T123 S c T)ᘁ : C)).inv
    (η_ (T123 S c T) _) (leftEv (T012 S c T))

end Coupons

/-! ### The programmes -/

variable (d : ι → G) (obj : ι → C) (hobj : ∀ a, S.grading.component 1 (obj a))

/-- The objects of a window in the order of the sweep, in front of `R`. -/
abbrev windowObj (u ut : G) (a b : Block G ι) (g q qt : G) (R : C) : C :=
  triangle ((col S c u)ᘁ) (col S c a.leg) (col S c a.gap) ⊗
    (((triangle ((col S c a.top)ᘁ) (col S c a.gap) (col S c ut))ᘁ : C) ⊗
      (triangle ((col S c a.top)ᘁ) (col S c (d a.lab)) (col S c a.behindTop) ⊗
        (obj a.lab ⊗
          (((triangle ((col S c a.leg)ᘁ) (col S c a.leg) (col S c 1))ᘁ : C) ⊗
            (triangle ((col S c a.leg)ᘁ) (col S c b.leg) (col S c b.gap) ⊗
              (((triangle ((col S c b.top)ᘁ) (col S c b.gap) (col S c a.behindTop))ᘁ : C) ⊗
                (triangle ((col S c b.top)ᘁ) (col S c (d b.lab)) (col S c b.behindTop) ⊗
                  (obj b.lab ⊗
                    (((triangle ((col S c b.leg)ᘁ) (col S c b.leg) (col S c 1))ᘁ : C) ⊗
                      (triangle ((col S c b.leg)ᘁ) (col S c q) (col S c g) ⊗
                        (((triangle ((col S c qt)ᘁ) (col S c g) (col S c b.behindTop))ᘁ : C) ⊗
                          R)))))))))))

variable {u ut : G} {a b : Block G ι} {g q qt : G}

/-- **The programme of a crossing**, from the objects after it to those before it. -/
def windowProgramme (h : IsWindow d u ut a b g q qt) (R : C) :
    windowObj S c d obj u ut (crossLeft d a b) (crossRight d a b) (crossNext a q) q qt R ⟶
      windowObj S c d obj u ut a b g q qt R :=
  let t := crossTetra d u ut a b g q qt
  let f := crossTetra_face h
  flipProgramme (NeutralBraiding.ofCrossed S) (negativeLeft S c (t 2) (f 2))
      (negativeLeft S c (t 3) (f 3)) (negativeRight S c (t 4) (f 4))
      (negativeHalf S c (t 5) (f 5)) (positiveRight S c (t 6) (f 6))
      (negative S c (t 7) (f 7)) (positiveRight S c (t 8) (f 8))
      (hobj a.lab) (faceDual_mem S c (mul_one a.leg).symm) (face_mem S c (f 3))
      (face_mem S c (f 7)) R ≫
    saddleProgramme (NeutralBraiding.ofCrossed S) (positiveSaddleTurned S c (t 0) (f 0))
      (positiveSaddle S c (t 1) (f 1))
      (hobj a.lab) (faceDual_mem S c (mul_one a.leg).symm) (face_mem S c (f 0))
      (faceDual_mem S c (f 1)) R

/-- **The programme of a crossing run backwards**, from the objects before it to those after
it. -/
def windowProgrammeBack (h : IsWindow d u ut a b g q qt) (R : C) :
    windowObj S c d obj u ut a b g q qt R ⟶
      windowObj S c d obj u ut (crossLeft d a b) (crossRight d a b) (crossNext a q) q qt R :=
  let t := crossTetra d u ut a b g q qt
  let f := crossTetra_face h
  saddleProgrammeBack (NeutralBraiding.ofCrossed S) (negativeSaddleTurned S c (t 0) (f 0))
      (negativeSaddle S c (t 1) (f 1))
      (hobj a.lab) (faceDual_mem S c (mul_one a.leg).symm) (face_mem S c (f 0))
      (faceDual_mem S c (f 1)) R ≫
    flipProgrammeBack (NeutralBraiding.ofCrossed S) (positiveRight S c (t 2) (f 2))
      (positiveRight S c (t 3) (f 3)) (positiveLeft S c (t 4) (f 4))
      (positiveHalf S c (t 5) (f 5)) (negativeLeft S c (t 6) (f 6))
      (positive S c (t 7) (f 7)) (negativeLeft S c (t 8) (f 8))
      (hobj a.lab) (faceDual_mem S c (mul_one a.leg).symm) (face_mem S c (f 3))
      (face_mem S c (f 7)) R

/-! ### In a row -/

variable (r : Rim G)

/-- The sweep of the remaining row from the path through a corner. -/
abbrev restRun {last : G} (u ut : G) (l : List (Block G ι))
    (h : IsRowFrom d r last u ut l) :
    Run [col S c u, col S c ut] [col S c r.bg, col S c r.gf, col S c r.ft] :=
  gapRun S c u (nextGap last l) (nextLeg r l) ut (nextTop r l) h.gap_eq
    (tailRun d r S c obj hobj u ut l h)

/-- **The crossing at `i`, `i + 1` in a row**, from the objects after it to those before it. -/
def crossMap (R : C) : ∀ (i : ℕ) (u ut last : G) (l : List (Block G ι))
    (h : IsRowFrom d r last u ut l),
    (restRun S c d obj hobj r u ut (crossBlocks d i l last r.bg).1 h.crossBlocks).obj R ⟶
      (restRun S c d obj hobj r u ut l h).obj R
  | 0, _, _, _, [_, _], h => windowProgramme S c d obj hobj h.isWindow _
  | 0, _, _, _, _ :: _ :: _ :: _, h => windowProgramme S c d obj hobj h.isWindow _
  | i + 1, _, _, _, s :: l, h =>
    _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ crossMap R i s.leg s.behindTop _ l h.2.2.2
  | 0, _, _, _, [], _ => 𝟙 _
  | 0, _, _, _, [_], _ => 𝟙 _
  | _ + 1, _, _, _, [], _ => 𝟙 _

/-- **The crossing at `i`, `i + 1` in a row run backwards**, from the objects before it to those
after it. -/
def crossMapBack (R : C) : ∀ (i : ℕ) (u ut last : G) (l : List (Block G ι))
    (h : IsRowFrom d r last u ut l),
    (restRun S c d obj hobj r u ut l h).obj R ⟶
      (restRun S c d obj hobj r u ut (crossBlocks d i l last r.bg).1 h.crossBlocks).obj R
  | 0, _, _, _, [_, _], h => windowProgrammeBack S c d obj hobj h.isWindow _
  | 0, _, _, _, _ :: _ :: _ :: _, h => windowProgrammeBack S c d obj hobj h.isWindow _
  | i + 1, _, _, _, s :: l, h =>
    _ ◁ _ ◁ _ ◁ _ ◁ _ ◁ crossMapBack R i s.leg s.behindTop _ l h.2.2.2
  | 0, _, _, _, [], _ => 𝟙 _
  | 0, _, _, _, [_], _ => 𝟙 _
  | _ + 1, _, _, _, [], _ => 𝟙 _

end DefectTQFT.BookPage

end
