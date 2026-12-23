/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookWindows.Row

/-!
# The operator of a letter of an open book with one colour of triangles

The legs of a coupon of two upward strands on two are turned round by cups and caps as the plans
of the nine flips of a crossing ask.  With the crossings of the blocks between them they are the
picture of the crossing on the letters of its window, a morphism between the words of the rows at
rest after and before the letter.

## Main definitions

* `FieldTheoryResults.Orbifold.rightTurn`, `leftTurn`, `halfTurn`, `saddleTurn`, `saddleTurnBack`,
  `crossTurn`, `crossTurnBack`: the coupons turned.
* `FieldTheoryResults.Orbifold.letterPictureOf`, `letterPictureBackOf`: the two pictures.
* `FieldTheoryResults.Orbifold.letterOp`: the operator of a letter.
-/

open CategoryTheory MonoidalCategory Autonomous
open Braid.BraidGroup (adjSwap)
open RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.BookPicture (Strand startRow letterRow letterPicture letterPictureBack)
open TangleB.RibbonCat

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) (X : C)

/-! ### The turned coupons -/

/-- **One turn to the right.** -/
def rightTurn (t : X ⊗ X ⟶ X ⊗ X) :
    signedObj (X, false) ⊗ signedObj (X, true) ⟶ signedObj (X, true) ⊗ signedObj (X, false) :=
  BookPicture.turnRight (b' := signedObj (X, false)) (c' := signedObj (X, false)) t
    (cupPair θ X true) (capPair θ X true)

/-- **One turn to the left.** -/
def leftTurn (t : X ⊗ X ⟶ X ⊗ X) :
    signedObj (X, true) ⊗ signedObj (X, false) ⟶ signedObj (X, false) ⊗ signedObj (X, true) :=
  BookPicture.turnLeft (a' := signedObj (X, false)) (d' := signedObj (X, false)) t
    (cupPair θ X false) (capPair θ X false)

/-- **Half a turn.** -/
def halfTurn (t : X ⊗ X ⟶ X ⊗ X) :
    signedObj (X, false) ⊗ signedObj (X, false) ⟶ signedObj (X, false) ⊗ signedObj (X, false) :=
  BookPicture.turnRight (b' := signedObj (X, false)) (c' := signedObj (X, false)) (rightTurn θ X t)
    (cupPair θ X true) (capPair θ X true)

/-- **The saddle** with a crossing of the two legs on the right. -/
def saddleTurn (t : X ⊗ X ⟶ X ⊗ X) :
    signedObj (X, true) ⊗ signedObj (X, false) ⟶ signedObj (X, true) ⊗ signedObj (X, false) :=
  BookPicture.saddle (b := X) (d := X) (b' := signedObj (X, false)) (d' := signedObj (X, false)) t
    (crossMap true (signedObj (X, false)) X) (cupPair θ X true) (capPair θ X false)

/-- **The saddle with the other crossing.** -/
def saddleTurnBack (t : X ⊗ X ⟶ X ⊗ X) :
    signedObj (X, true) ⊗ signedObj (X, false) ⟶ signedObj (X, true) ⊗ signedObj (X, false) :=
  BookPicture.saddle (b := X) (d := X) (b' := signedObj (X, false)) (d' := signedObj (X, false)) t
    (crossMap false (signedObj (X, false)) X) (cupPair θ X true) (capPair θ X false)

/-- **Two turns to the left about a crossing.** -/
def crossTurn (t : X ⊗ X ⟶ X ⊗ X) :
    signedObj (X, true) ⊗ signedObj (X, false) ⟶ signedObj (X, true) ⊗ signedObj (X, false) :=
  BookPicture.turnLeft (a' := signedObj (X, true)) (d' := signedObj (X, false))
    (crossMap true (signedObj (X, false)) (signedObj (X, true)) ≫ leftTurn θ X t)
    (cupPair θ X true) (capPair θ X false)

/-- **Two turns to the right about a crossing.** -/
def crossTurnBack (t : X ⊗ X ⟶ X ⊗ X) :
    signedObj (X, true) ⊗ signedObj (X, false) ⟶ signedObj (X, true) ⊗ signedObj (X, false) :=
  BookPicture.turnRight (b' := signedObj (X, false)) (c' := signedObj (X, true))
    (rightTurn θ X t ≫ crossMap false (signedObj (X, true)) (signedObj (X, false)))
    (cupPair θ X true) (capPair θ X false)

/-! ### The pictures -/

variable {n : ℕ}

/-- **The picture of a letter with the left slit below**, with the coupons `f` by their places in
the crossing. -/
def letterPictureOf (a : Fin (n - 1) × Bool) (sl : Fin n → C)
    (f : Fin 9 → (X ⊗ X ⟶ X ⊗ X)) :
    listObj (blockObj (letterFactors X a sl)) (letterRow 8) ⟶
      listObj (blockObj (letterFactors X a sl)) startRow :=
  letterPicture (blockObj (letterFactors X a sl))
    (blockPair signedObj rfl rfl rfl rfl (crossTurn θ X (f 0)))
    (blockPair signedObj rfl rfl rfl rfl (saddleTurn θ X (f 1)))
    (blockPair signedObj rfl rfl rfl rfl (leftTurn θ X (f 2)))
    (blockPair signedObj rfl rfl rfl rfl (leftTurn θ X (f 3)))
    (blockPair signedObj rfl rfl rfl rfl (rightTurn θ X (f 4)))
    (blockPair signedObj rfl rfl rfl rfl (halfTurn θ X (f 5)))
    (blockPair signedObj rfl rfl rfl rfl (rightTurn θ X (f 6)))
    (blockPair signedObj (x := (X, true)) (y := (X, true)) rfl rfl rfl rfl (f 7))
    (blockPair signedObj rfl rfl rfl rfl (rightTurn θ X (f 8)))

/-- **The picture of a letter with the left slit above**, with the coupons `f` by their places in
the crossing. -/
def letterPictureBackOf (a : Fin (n - 1) × Bool) (sl : Fin n → C)
    (f : Fin 9 → (X ⊗ X ⟶ X ⊗ X)) :
    listObj (blockObj (letterFactors X a sl)) startRow ⟶
      listObj (blockObj (letterFactors X a sl)) (letterRow 8) :=
  letterPictureBack (blockObj (letterFactors X a sl))
    (blockPair signedObj rfl rfl rfl rfl (crossTurnBack θ X (f 0)))
    (blockPair signedObj rfl rfl rfl rfl (saddleTurnBack θ X (f 1)))
    (blockPair signedObj rfl rfl rfl rfl (rightTurn θ X (f 2)))
    (blockPair signedObj rfl rfl rfl rfl (rightTurn θ X (f 3)))
    (blockPair signedObj rfl rfl rfl rfl (leftTurn θ X (f 4)))
    (blockPair signedObj rfl rfl rfl rfl (halfTurn θ X (f 5)))
    (blockPair signedObj rfl rfl rfl rfl (leftTurn θ X (f 6)))
    (blockPair signedObj (x := (X, true)) (y := (X, true)) rfl rfl rfl rfl (f 7))
    (blockPair signedObj rfl rfl rfl rfl (leftTurn θ X (f 8)))

/-- **The operator of a letter**: from the row at rest after it to that before it, with the
objects `sl` at the slots before it and the coupons `f` by their places in the crossing. -/
def letterOp : ∀ (a : Fin (n - 1) × Bool) (sl : Fin n → C), (Fin 9 → (X ⊗ X ⟶ X ⊗ X)) →
    (listObj signedObj (rowWord X (sl ∘ adjSwap n a.1)) ⟶ listObj signedObj (rowWord X sl))
  | (i, false), sl, f =>
    (castIso signedObj (flatMap_letterFactors_end (X := X) (i, false) sl).symm).hom ≫
      factorMap signedObj (letterFactors X (i, false) sl) (letterPictureOf θ X (i, false) sl f) ≫
        (castIso signedObj (flatMap_letterFactors_start (X := X) (i, false) sl)).hom
  | (i, true), sl, f =>
    (castIso signedObj (flatMap_letterFactors_end (X := X) (i, true) sl).symm).hom ≫
      factorMap signedObj (letterFactors X (i, true) sl)
          (letterPictureBackOf θ X (i, true) sl f) ≫
        (castIso signedObj (flatMap_letterFactors_start (X := X) (i, true) sl)).hom

end FieldTheoryResults.Orbifold

end
