/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Autonomous.LayeredPairs
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The picture of the flips of a letter

In the front picture of an open book a row has three blocks: the triangles at the bottom of the
page, the middle with the link and the inner triangles, and the triangles at the top, each from
left to right.  The bottom block is in front and the top block at the back.  A triangle that
changes its block passes behind what lies to the right of it on its way out and in front of what
lies to the left of it.  A flip is a coupon, upright or with some of its legs turned round.

The ten triangles of the window of a crossing are `old n`, the two new ones of the flip `m` are
`new m`, at the places `lowFlip m` gives to `false` and `true`; the two slots are `slot`.  Each
rest of a block is one strand `rest`.

## Main definitions

* `DefectTQFT.BookPicture.turnRight`, `turnLeft`, `saddle`, `saddleTurned`: turned coupons.
* `DefectTQFT.BookPicture.Strand`, `strands`, `letterRow`: the rows of a window.
* `DefectTQFT.BookPicture.letterPicture`, `letterPictureBack`: the two letters.
-/

open CategoryTheory MonoidalCategory Autonomous

noncomputable section

universe v u

namespace DefectTQFT.BookPicture

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-! ### Turned coupons -/

section Turns

variable {a a' b b' c c' d d' : D}

/-- The top left leg turned down to the left and the bottom right leg up to the right. -/
def turnRight (t : a ⊗ b ⟶ c ⊗ d) (cv : 𝟙_ D ⟶ b ⊗ b') (ev : c' ⊗ c ⟶ 𝟙_ D) :
    c' ⊗ a ⟶ d ⊗ b' :=
  𝟙 _ ⊗≫ (c' ⊗ a) ◁ cv ⊗≫ c' ◁ t ▷ b' ⊗≫ ev ▷ (d ⊗ b') ⊗≫ 𝟙 _

/-- The bottom left leg turned up to the left and the top right leg down to the right. -/
def turnLeft (t : a ⊗ b ⟶ c ⊗ d) (cv : 𝟙_ D ⟶ a' ⊗ a) (ev : d ⊗ d' ⟶ 𝟙_ D) :
    b ⊗ d' ⟶ a' ⊗ c :=
  𝟙 _ ⊗≫ cv ▷ (b ⊗ d') ⊗≫ a' ◁ t ▷ d' ⊗≫ (a' ⊗ c) ◁ ev ⊗≫ 𝟙 _

/-- The two right legs exchange their levels, crossing by `σ`. -/
def saddle (t : a ⊗ b ⟶ c ⊗ d) (σ : d' ⊗ b ⟶ b ⊗ d') (cv : 𝟙_ D ⟶ b ⊗ b')
    (ev : d ⊗ d' ⟶ 𝟙_ D) : a ⊗ d' ⟶ c ⊗ b' :=
  𝟙 _ ⊗≫ (a ⊗ d') ◁ cv ⊗≫ a ◁ σ ▷ b' ⊗≫ t ▷ (d' ⊗ b') ⊗≫ c ◁ ev ▷ b' ⊗≫ 𝟙 _

/-- The saddle turned half round, from the coupon turned half round. -/
def saddleTurned (t : d' ⊗ c' ⟶ b' ⊗ a') (σ : d' ⊗ b ⟶ b ⊗ d') (cv : 𝟙_ D ⟶ d ⊗ d')
    (ev : b ⊗ b' ⟶ 𝟙_ D) : b ⊗ c' ⟶ d ⊗ a' :=
  𝟙 _ ⊗≫ cv ▷ (b ⊗ c') ⊗≫ d ◁ σ ▷ c' ⊗≫ (d ⊗ b) ◁ t ⊗≫ d ◁ ev ▷ a' ⊗≫ 𝟙 _

end Turns

/-! ### Rows -/

/-- What stands in a row of a window. -/
inductive Strand
  | rest (block : Fin 3) (right : Bool)
  | slot (b : Bool)
  | old (n : Fin 10)
  | new (m : Fin 9) (b : Bool)
  deriving DecidableEq

/-- A row from the parts of its three blocks in the window. -/
def strands (F M K : List Strand) : List Strand :=
  (.rest 0 false :: F) ++ .rest 0 true :: (.rest 1 false :: M) ++ .rest 1 true ::
    (.rest 2 false :: K) ++ [.rest 2 true]

/-- The row before the letter. -/
def startRow : List Strand :=
  strands [.old 0, .old 2, .old 4, .old 6, .old 8] [.slot false, .slot true]
    [.old 1, .old 3, .old 5, .old 7, .old 9]

/-- The row with the two new strands of the flip `m` side by side, below its coupon.  That of the
last flip is the row after the letter. -/
def letterRow : Fin 9 → List Strand
  | 0 =>
    strands [.old 0, .old 2, .new 0 false, .new 0 true, .old 8]
      [.slot false, .slot true]
      [.old 1, .old 3, .old 5, .old 7, .old 9]
  | 1 =>
    strands [.old 0, .old 2, .new 0 true, .old 8]
      [.slot false, .new 0 false, .slot true]
      [.old 1, .new 1 true, .new 1 false, .old 7, .old 9]
  | 2 =>
    strands [.old 0, .old 2, .new 0 true, .old 8]
      [.slot false, .new 1 false, .new 0 false, .slot true]
      [.new 2 true, .new 2 false, .old 7, .old 9]
  | 3 =>
    strands [.old 0, .old 2, .new 3 false, .new 3 true]
      [.new 2 true, .slot false, .new 1 false, .new 0 false, .slot true]
      [.new 2 false, .old 7, .old 9]
  | 4 =>
    strands [.old 0, .old 2, .new 3 false]
      [.new 2 true, .slot true, .new 4 true, .new 4 false, .slot false, .new 3 true]
      [.new 2 false, .old 7, .old 9]
  | 5 =>
    strands [.old 0, .old 2, .new 3 false]
      [.new 2 true, .slot true, .new 4 true, .new 4 false, .slot false]
      [.new 2 false, .old 7, .new 5 false, .new 5 true]
  | 6 =>
    strands [.old 0, .old 2, .new 3 false]
      [.new 2 true, .slot true, .new 4 true, .slot false]
      [.new 2 false, .old 7, .new 6 true, .new 6 false, .new 5 true]
  | 7 =>
    strands [.new 7 true, .new 7 false, .old 2, .new 3 false]
      [.slot true, .new 4 true, .slot false]
      [.new 2 false, .old 7, .new 6 true, .new 6 false, .new 5 true]
  | 8 =>
    strands [.new 7 true, .new 8 false, .new 8 true, .old 2, .new 3 false]
      [.slot true, .slot false]
      [.new 2 false, .old 7, .new 6 true, .new 6 false, .new 5 true]

/-- A row with the two factors at `i` and `i + 1` read as one. -/
def pairAt (i : ℕ) (l : List Strand) : List (Option Strand) :=
  (l.take i).map some ++ none :: (l.drop (i + 2)).map some

/-- A row with the two factors at `i` and `i + 1` replaced by `a` and `b`. -/
abbrev replaced (a b : Strand) (i : ℕ) (l : List Strand) : List Strand :=
  flatMap' (pairE a b) (pairAt i l)

/-! ### Letters -/

variable [BraidedCategory D] (o : Strand → D)

/-- **The picture of a letter with the left slot in front**, read upwards from the row after it
to the row before it: the coupons of its nine flips, the last one lowest, and between them the
changes of block and the turn in the middle, where of four strands each passes in front of those
that start to the left of it. -/
def letterPicture
    (f₀ : o (.new 0 false) ⊗ o (.new 0 true) ⟶ o (.old 4) ⊗ o (.old 6))
    (f₁ : o (.new 1 true) ⊗ o (.new 1 false) ⟶ o (.old 3) ⊗ o (.old 5))
    (f₂ : o (.new 2 true) ⊗ o (.new 2 false) ⟶ o (.old 1) ⊗ o (.new 1 true))
    (f₃ : o (.new 3 false) ⊗ o (.new 3 true) ⟶ o (.new 0 true) ⊗ o (.old 8))
    (f₄ : o (.new 4 true) ⊗ o (.new 4 false) ⟶ o (.new 0 false) ⊗ o (.new 1 false))
    (f₅ : o (.new 5 false) ⊗ o (.new 5 true) ⟶ o (.new 3 true) ⊗ o (.old 9))
    (f₆ : o (.new 6 true) ⊗ o (.new 6 false) ⟶ o (.new 4 false) ⊗ o (.new 5 false))
    (f₇ : o (.new 7 true) ⊗ o (.new 7 false) ⟶ o (.old 0) ⊗ o (.new 2 true))
    (f₈ : o (.new 8 false) ⊗ o (.new 8 true) ⟶ o (.new 7 false) ⊗ o (.new 4 true)) :
    listObj o (letterRow 8) ⟶ listObj o startRow :=
  pairAct o f₈ (pairAt 2 (letterRow 8)) ≫
    braidTo o [(3, false), (4, false), (5, false), (6, true), (7, true)]
      (m := letterRow 7) rfl ≫
  pairAct o f₇ (pairAt 1 (letterRow 7)) ≫
    braidTo o [(2, false), (3, false), (4, false), (5, true)]
      (m := letterRow 6) rfl ≫
  pairAct o f₆ (pairAt 14 (letterRow 6)) ≫
    braidTo o [(13, false), (12, false), (11, false), (10, true), (9, true)]
      (m := letterRow 5) rfl ≫
  pairAct o f₅ (pairAt 15 (letterRow 5)) ≫
    braidTo o [(14, false), (13, false), (12, false), (11, true)]
      (m := letterRow 4) rfl ≫
  pairAct o f₄ (pairAt 8 (letterRow 4)) ≫
    braidTo o [(7, false), (8, false), (9, false), (7, false), (8, false), (7, false), (10,
      false), (9, false),
      (8, false), (7, false), (6, false), (5, false), (4, true)]
      (m := letterRow 3) rfl ≫
  pairAct o f₃ (pairAt 3 (letterRow 3)) ≫
    braidTo o [(7, false), (8, false), (9, false), (10, false), (11, false), (12, true)]
      (m := letterRow 2) rfl ≫
  pairAct o f₂ (pairAt 13 (letterRow 2)) ≫
    braidTo o [(8, false), (9, false), (10, false), (11, true), (12, true), (13, true)]
      (m := letterRow 1) rfl ≫
  pairAct o f₁ (pairAt 13 (letterRow 1)) ≫
    braidTo o [(7, false), (6, false), (5, true), (4, true), (3, true)]
      (m := letterRow 0) rfl ≫
  pairAct o f₀ (pairAt 3 (letterRow 0))

/-- **The picture of a letter run backwards**: that of the other letter, with the names of the
two slots exchanged. -/
def letterPictureBack
    (g₀ : o (.old 4) ⊗ o (.old 6) ⟶ o (.new 0 false) ⊗ o (.new 0 true))
    (g₁ : o (.old 3) ⊗ o (.old 5) ⟶ o (.new 1 true) ⊗ o (.new 1 false))
    (g₂ : o (.old 1) ⊗ o (.new 1 true) ⟶ o (.new 2 true) ⊗ o (.new 2 false))
    (g₃ : o (.new 0 true) ⊗ o (.old 8) ⟶ o (.new 3 false) ⊗ o (.new 3 true))
    (g₄ : o (.new 0 false) ⊗ o (.new 1 false) ⟶ o (.new 4 true) ⊗ o (.new 4 false))
    (g₅ : o (.new 3 true) ⊗ o (.old 9) ⟶ o (.new 5 false) ⊗ o (.new 5 true))
    (g₆ : o (.new 4 false) ⊗ o (.new 5 false) ⟶ o (.new 6 true) ⊗ o (.new 6 false))
    (g₇ : o (.old 0) ⊗ o (.new 2 true) ⟶ o (.new 7 true) ⊗ o (.new 7 false))
    (g₈ : o (.new 7 false) ⊗ o (.new 4 true) ⟶ o (.new 8 false) ⊗ o (.new 8 true)) :
    listObj o startRow ⟶ listObj o (letterRow 8) :=
  pairAct o g₀ (pairAt 3 (letterRow 0)) ≫
    braidTo o [(3, false), (4, false), (5, false), (6, true), (7, true)]
      (m := replaced (.old 3) (.old 5) 13 (letterRow 1)) rfl ≫
  pairAct o g₁ (pairAt 13 (letterRow 1)) ≫
    braidTo o [(13, false), (12, false), (11, false), (10, true), (9, true), (8, true)]
      (m := replaced (.old 1) (.new 1 true) 13 (letterRow 2)) rfl ≫
  pairAct o g₂ (pairAt 13 (letterRow 2)) ≫
    braidTo o [(12, false), (11, true), (10, true), (9, true), (8, true), (7, true)]
      (m := replaced (.new 0 true) (.old 8) 3 (letterRow 3)) rfl ≫
  pairAct o g₃ (pairAt 3 (letterRow 3)) ≫
    braidTo o [(4, false), (5, true), (6, true), (7, true), (8, true), (9, true), (10, true), (7,
      true),
      (8, true), (7, true), (9, true), (8, true), (7, true)]
      (m := replaced (.new 0 false) (.new 1 false) 8 (letterRow 4)) rfl ≫
  pairAct o g₄ (pairAt 8 (letterRow 4)) ≫
    braidTo o [(11, false), (12, true), (13, true), (14, true)]
      (m := replaced (.new 3 true) (.old 9) 15 (letterRow 5)) rfl ≫
  pairAct o g₅ (pairAt 15 (letterRow 5)) ≫
    braidTo o [(9, false), (10, false), (11, true), (12, true), (13, true)]
      (m := replaced (.new 4 false) (.new 5 false) 14 (letterRow 6)) rfl ≫
  pairAct o g₆ (pairAt 14 (letterRow 6)) ≫
    braidTo o [(5, false), (4, true), (3, true), (2, true)]
      (m := replaced (.old 0) (.new 2 true) 1 (letterRow 7)) rfl ≫
  pairAct o g₇ (pairAt 1 (letterRow 7)) ≫
    braidTo o [(7, false), (6, false), (5, true), (4, true), (3, true)]
      (m := replaced (.new 7 false) (.new 4 true) 2 (letterRow 8)) rfl ≫
  pairAct o g₈ (pairAt 2 (letterRow 8))

end DefectTQFT.BookPicture

end
