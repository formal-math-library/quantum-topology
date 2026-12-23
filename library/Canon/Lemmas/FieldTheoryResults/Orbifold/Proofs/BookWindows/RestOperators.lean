/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookWindows.Operators
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.RestWindows

/-!
# The operator of the windows at rest with one colour of triangles

Above the letters an open book makes excursions at rest: a flip and back at each of the two
corners, with no slot also in the middle, with one slot six more, four of them through a corner.
With one colour of triangles each is two turned coupons on two neighbours of the row at rest,
and through a corner the crossings that carry its output to them.

## Main definitions

* `FieldTheoryResults.Orbifold.restLabel`: the letters of a page with one slot and of the outputs of a
  corner.
* `FieldTheoryResults.Orbifold.restOp`: the operator of all the windows at rest.
-/

open CategoryTheory MonoidalCategory Autonomous
open RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.BookPage (pictureStrands)
open TangleB.RibbonCat

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} (X : C) {n : ℕ}

/-! ### The row at its corners -/

variable {X}

/-- The letter of a triangle of the row at rest. -/
theorem pageFactor_number (sl : Fin n → C) (x : Index n) :
    pageFactor X sl (Sum.inl (number n x)) = (X, !rowClockwise x) := by
  simp [pageFactor, rowTable]

/-- **The row at rest at its left corner.** -/
theorem rowWord_left (sl : Fin n → C) :
    rowWord X sl =
      [(X, false), (X, true)] ++ ((pictureStrands n).drop 2).map (pageFactor X sl) := by
  have hf : fanList n false = (.inr (.inl (0, false)) : Index n) :: (fanList n false).tail := by
    rw [fanList, List.finRange_succ, List.flatMap_cons, List.cons_append, List.tail_cons]
  simp only [rowWord, pictureStrands, List.map_cons, List.cons_append]
  rw [hf]
  simp [pageFactor_number, rowClockwise]

/-- **The row at rest at its right corner.** -/
theorem rowWord_right (sl : Fin n → C) :
    rowWord X sl =
      (pictureStrands n).dropLast.dropLast.map (pageFactor X sl) ++ [(X, false), (X, true)] := by
  obtain ⟨t, hf⟩ : ∃ t, fanList n true = t ++ [(.inr (.inl (Fin.last n, true)) : Index n)] :=
    ⟨_, by rw [fanList, List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton,
      dif_neg (by simp)]⟩
  obtain ⟨Y, hY⟩ : ∃ Y, pictureStrands n = Y ++
      [Sum.inl (number n (.inr (.inl (Fin.last n, true)))),
        Sum.inl (number n (.inr (.inr true)))] :=
    ⟨((.inr (.inr false) : Index n) :: fanList n false).map (Sum.inl ∘ number n) ++
      ((List.finRange n).map Sum.inr ++ t.map (Sum.inl ∘ number n)),
      by simp [pictureStrands, hf]⟩
  simp [rowWord, hY, pageFactor_number, rowClockwise, List.dropLast_append_of_ne_nil]

/-- **The row at rest without slots.** -/
theorem rowWord_zero (sl : Fin 0 → C) :
    rowWord X sl = [(X, false), (X, true), (X, false), (X, true)] := by
  simp [rowWord, pictureStrands, fanList, List.finRange_succ]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact (pageFactor_number sl _).trans rfl

variable (X) in
/-- **The letters of a page with one slot** and, at `9` and `10`, of the two outputs of a
corner. -/
def restLabel (sl : Fin 1 → C) : Fin 11 → C × Bool :=
  ![(X, false), (X, true), (X, false), (X, true), (sl 0, false), (X, false), (X, true), (X, false),
    (X, true), (X, true), (X, false)]

/-- **The row at rest with one slot.** -/
theorem rowWord_one (sl : Fin 1 → C) :
    rowWord X sl = BookRest.restPicture.map (restLabel X sl) := by
  simp [rowWord, pictureStrands, fanList, List.finRange_succ, BookRest.restPicture, restLabel]
  refine ⟨?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩ <;> exact (pageFactor_number sl _).trans rfl

variable (X) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  (θ : 𝟭 C ≅ 𝟭 C)

/-! ### The excursions -/

/-- **The excursion at a corner**: back, a turn to the right, and out, a turn to the left. -/
def cornerTurns (t t' : X ⊗ X ⟶ X ⊗ X) :
    signedObj (X, false) ⊗ signedObj (X, true) ⟶ signedObj (X, false) ⊗ signedObj (X, true) :=
  rightTurn θ X t' ≫ leftTurn θ X t

/-- **The excursion at the left corner.** -/
def leftCornerOp (sl : Fin n → C) (t t' : X ⊗ X ⟶ X ⊗ X) :
    listObj signedObj (rowWord X sl) ⟶ listObj signedObj (rowWord X sl) :=
  (castIso signedObj ((rowWord_left sl).trans (flatMap'_pairE _ _ [] _).symm)).hom ≫
    pairAct signedObj (cornerTurns X θ t t')
      ([].map some ++ none :: (((pictureStrands n).drop 2).map (pageFactor X sl)).map some) ≫
    (castIso signedObj ((rowWord_left sl).trans (flatMap'_pairE _ _ [] _).symm)).inv

/-- **The excursion at the right corner.** -/
def rightCornerOp (sl : Fin n → C) (t t' : X ⊗ X ⟶ X ⊗ X) :
    listObj signedObj (rowWord X sl) ⟶ listObj signedObj (rowWord X sl) :=
  (castIso signedObj ((rowWord_right sl).trans (flatMap'_pairE _ _ _ []).symm)).hom ≫
    pairAct signedObj (cornerTurns X θ t t')
      (((pictureStrands n).dropLast.dropLast.map (pageFactor X sl)).map some ++
        none :: [].map some) ≫
    (castIso signedObj ((rowWord_right sl).trans (flatMap'_pairE _ _ _ []).symm)).inv

/-- **The excursion in the middle** of a row without slots. -/
def middleOp (sl : Fin 0 → C) (t t' : X ⊗ X ⟶ X ⊗ X) :
    listObj signedObj (rowWord X sl) ⟶ listObj signedObj (rowWord X sl) :=
  (castIso signedObj (rowWord_zero sl)).hom ≫
    pairAct signedObj (a := (X, true)) (b := (X, false)) (a' := (X, true)) (b' := (X, false))
      (leftTurn θ X t' ≫ rightTurn θ X t) [some (X, false), none, some (X, true)] ≫
    (castIso signedObj (rowWord_zero sl)).inv

variable (sl : Fin 1 → C) (f : ℕ → (X ⊗ X ⟶ X ⊗ X))

/-- **The excursions with one pair** on a page with one slot: below on the right and above on the
left. -/
def plainExcursions :
    listObj signedObj (BookRest.restPicture.map (restLabel X sl)) ⟶
      listObj signedObj (BookRest.restPicture.map (restLabel X sl)) :=
  let d := restLabel X sl
  pairAct signedObj (a := d 2) (b := d 3) (a' := d 2) (b' := d 3)
      (rightTurn θ X (f 7) ≫ leftTurn θ X (f 6))
      (([0, 1, 5, 6, 4].map d).map some ++ none :: ([7, 8].map d).map some) ≫
    pairAct signedObj (a := d 5) (b := d 6) (a' := d 5) (b' := d 6)
      (rightTurn θ X (f 5) ≫ leftTurn θ X (f 4))
      (([0, 1].map d).map some ++ none :: ([4, 2, 3, 7, 8].map d).map some)

/-- **The excursion at the left upper corner.** -/
def sideLeftExcursion :
    listObj signedObj (BookRest.restPicture.map (restLabel X sl)) ⟶
      listObj signedObj (BookRest.restPicture.map (restLabel X sl)) :=
  let d := restLabel X sl
  pairAct signedObj (a := d 0) (b := d 1) (a' := d 9) (b' := d 10) (rightTurn θ X (f 11))
      (none :: ([5, 6, 4, 2, 3, 7, 8].map d).map some) ≫
    braidTo signedObj [(0, false), (1, false), (2, false), (3, false)]
      (l := [9, 10, 5, 6, 4, 2, 3, 7, 8].map d) (m := [10, 5, 6, 4, 9, 2, 3, 7, 8].map d) rfl ≫
    pairAct signedObj (a := d 9) (b := d 2) (a' := d 9) (b' := d 2)
      (leftTurn θ X (f 10) ≫ rightTurn θ X (f 9))
      (([10, 5, 6, 4].map d).map some ++ none :: ([3, 7, 8].map d).map some) ≫
    braidTo signedObj [(3, true), (2, true), (1, true), (0, true)]
      (l := [10, 5, 6, 4, 9, 2, 3, 7, 8].map d) (m := [9, 10, 5, 6, 4, 2, 3, 7, 8].map d) rfl ≫
    pairAct signedObj (a := d 9) (b := d 10) (a' := d 0) (b' := d 1) (leftTurn θ X (f 8))
      (none :: ([5, 6, 4, 2, 3, 7, 8].map d).map some)

/-- **The excursion below on the left.** -/
def lowLeftExcursion :
    listObj signedObj (BookRest.restPicture.map (restLabel X sl)) ⟶
      listObj signedObj (BookRest.restPicture.map (restLabel X sl)) :=
  let d := restLabel X sl
  pairAct signedObj (a := d 0) (b := d 1) (a' := d 9) (b' := d 10) (rightTurn θ X (f 15))
      (none :: ([5, 6, 4, 2, 3, 7, 8].map d).map some) ≫
    braidTo signedObj [(0, false), (1, false), (2, false)]
      (l := [9, 10, 5, 6, 4, 2, 3, 7, 8].map d) (m := [10, 5, 6, 9, 4, 2, 3, 7, 8].map d) rfl ≫
    pairAct signedObj (a := d 10) (b := d 5) (a' := d 10) (b' := d 5)
      (halfTurn θ X (f 14) ≫ halfTurn θ X (f 13))
      (none :: ([6, 9, 4, 2, 3, 7, 8].map d).map some) ≫
    braidTo signedObj [(2, true), (1, true), (0, true)]
      (l := [10, 5, 6, 9, 4, 2, 3, 7, 8].map d) (m := [9, 10, 5, 6, 4, 2, 3, 7, 8].map d) rfl ≫
    pairAct signedObj (a := d 9) (b := d 10) (a' := d 0) (b' := d 1) (leftTurn θ X (f 12))
      (none :: ([5, 6, 4, 2, 3, 7, 8].map d).map some)

/-- **The excursion at the right lower corner.** -/
def sideRightExcursion :
    listObj signedObj (BookRest.restPicture.map (restLabel X sl)) ⟶
      listObj signedObj (BookRest.restPicture.map (restLabel X sl)) :=
  let d := restLabel X sl
  pairAct signedObj (a := d 7) (b := d 8) (a' := d 9) (b' := d 10) (rightTurn θ X (f 19))
      (([0, 1, 5, 6, 4, 2, 3].map d).map some ++ [none]) ≫
    braidTo signedObj [(7, false), (6, false), (5, false), (4, false)]
      (l := [0, 1, 5, 6, 4, 2, 3, 9, 10].map d) (m := [0, 1, 5, 6, 10, 4, 2, 3, 9].map d) rfl ≫
    pairAct signedObj (a := d 6) (b := d 10) (a' := d 6) (b' := d 10)
      (leftTurn θ X (f 18) ≫ rightTurn θ X (f 17))
      (([0, 1, 5].map d).map some ++ none :: ([4, 2, 3, 9].map d).map some) ≫
    braidTo signedObj [(4, true), (5, true), (6, true), (7, true)]
      (l := [0, 1, 5, 6, 10, 4, 2, 3, 9].map d) (m := [0, 1, 5, 6, 4, 2, 3, 9, 10].map d) rfl ≫
    pairAct signedObj (a := d 9) (b := d 10) (a' := d 7) (b' := d 8) (leftTurn θ X (f 16))
      (([0, 1, 5, 6, 4, 2, 3].map d).map some ++ [none])

/-- **The excursion above on the right.** -/
def highRightExcursion :
    listObj signedObj (BookRest.restPicture.map (restLabel X sl)) ⟶
      listObj signedObj (BookRest.restPicture.map (restLabel X sl)) :=
  let d := restLabel X sl
  pairAct signedObj (a := d 7) (b := d 8) (a' := d 9) (b' := d 10) (rightTurn θ X (f 23))
      (([0, 1, 5, 6, 4, 2, 3].map d).map some ++ [none]) ≫
    braidTo signedObj [(7, false), (6, false), (5, false)]
      (l := [0, 1, 5, 6, 4, 2, 3, 9, 10].map d) (m := [0, 1, 5, 6, 4, 10, 2, 3, 9].map d) rfl ≫
    pairAct signedObj (a := d 3) (b := d 9) (a' := d 3) (b' := d 9) (f 22 ≫ f 21)
      (([0, 1, 5, 6, 4, 10, 2].map d).map some ++ [none]) ≫
    braidTo signedObj [(5, true), (6, true), (7, true)]
      (l := [0, 1, 5, 6, 4, 10, 2, 3, 9].map d) (m := [0, 1, 5, 6, 4, 2, 3, 9, 10].map d) rfl ≫
    pairAct signedObj (a := d 9) (b := d 10) (a' := d 7) (b' := d 8) (leftTurn θ X (f 20))
      (([0, 1, 5, 6, 4, 2, 3].map d).map some ++ [none])

/-- **The operator of the windows at rest** on the row at rest with the objects `sl` at the slots,
the coupons by their numbers among the flips at rest. -/
def restOp : ∀ {n : ℕ} (sl : Fin n → C), (ℕ → (X ⊗ X ⟶ X ⊗ X)) →
    (listObj signedObj (rowWord X sl) ⟶ listObj signedObj (rowWord X sl))
  | 0, sl, f =>
    middleOp X θ sl (f 4) (f 5) ≫ rightCornerOp X θ sl (f 2) (f 3) ≫
      leftCornerOp X θ sl (f 0) (f 1)
  | 1, sl, f =>
    ((castIso signedObj (rowWord_one sl)).hom ≫
      (highRightExcursion X θ sl f ≫ sideRightExcursion X θ sl f ≫ lowLeftExcursion X θ sl f ≫
        sideLeftExcursion X θ sl f ≫ plainExcursions X θ sl f) ≫
      (castIso signedObj (rowWord_one sl)).inv) ≫
      rightCornerOp X θ sl (f 2) (f 3) ≫ leftCornerOp X θ sl (f 0) (f 1)
  | _ + 2, sl, f => rightCornerOp X θ sl (f 2) (f 3) ≫ leftCornerOp X θ sl (f 0) (f 1)

end FieldTheoryResults.Orbifold

end
