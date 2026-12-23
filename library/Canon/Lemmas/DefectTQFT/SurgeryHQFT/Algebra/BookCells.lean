/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.Conjugation
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.NeutralBraiding
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Cells of the page of an open book

A path on the page is the product of the colours of its edges, read from the bottom to the top.
A triangle carries an object `A` of degree one and pushes a path across it: it is a morphism
`U ⊗ A ⟶ V`.  Beside another piece of path to its left such a cell is whiskered; beside one to
its right the object `A` first passes that piece.  A hole leaves an object `Z` behind, which
passes, moved by the action, all pieces to its left.

Two cells at separate places of a path may be taken in either order, up to the braiding of their
objects, and two holes up to the crossing of what they leave behind.

## Main definitions

* `DefectTQFT.BookCells.rightCell`, `leftCell`: a cell beside a piece of path.
* `DefectTQFT.BookCells.holeRight`, `carryCell`: the same for a cell with a hole.
* `DefectTQFT.BookCells.pairCell`: one cell after another.
* `DefectTQFT.BookCells.holeCrossing`: what is left by a hole passes that of another one.

## Main results

* `DefectTQFT.BookCells.interchange`, `interchange_holeRight`, `interchange_carryCell`,
  `interchange_holes`: cells at separate places commute.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe w w' v u

namespace DefectTQFT.BookCells

/-! ### Cells without holes -/

section Plain

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (N : NeutralBraiding C)
  {A B U U' U'' V V' W Z : C}

/-- A cell beside a piece of path to its right, which its object passes first. -/
def rightCell (φ : U ⊗ A ⟶ V) (hA : N.mem A) (Q : C) : (U ⊗ Q) ⊗ A ⟶ V ⊗ Q :=
  (α_ U Q A).hom ≫ U ◁ (N.β A hA Q).inv ≫ (α_ U A Q).inv ≫ φ ▷ Q

/-- A cell beside a piece of path to its left. -/
def leftCell (φ : U ⊗ A ⟶ V) (P : C) : (P ⊗ U) ⊗ A ⟶ P ⊗ V :=
  (α_ P U A).hom ≫ P ◁ φ

/-- One cell after another, with their objects in this order. -/
def pairCell (φ : U ⊗ A ⟶ V) (ψ : V ⊗ B ⟶ W) : U ⊗ (A ⊗ B) ⟶ W :=
  (α_ U A B).inv ≫ φ ▷ B ≫ ψ

/-- A cell with a hole beside a piece of path to its right. -/
def holeRight (φ : U ⊗ A ⟶ Z ⊗ V) (hA : N.mem A) (Q : C) : (U ⊗ Q) ⊗ A ⟶ Z ⊗ (V ⊗ Q) :=
  rightCell N φ hA Q ≫ (α_ Z V Q).hom

/-- An object that has passed a cell to its right may pass its source instead. -/
theorem whiskerRight_β_inv (ψ : U' ⊗ B ⟶ V') (hA : N.mem A) :
    ψ ▷ A ≫ (N.β A hA V').inv =
      (α_ U' B A).hom ≫ U' ◁ (N.β A hA B).inv ≫ (α_ U' A B).inv ≫ (N.β A hA U').inv ▷ B ≫
        (α_ A U' B).hom ≫ A ◁ ψ := by
  have h := N.natural_right A hA ψ
  rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, h, N.β_tensor_right]
  simp

/-- An object passes two pieces of path one after the other. -/
theorem β_inv_tensor_right (hA : N.mem A) (Y Y' : C) :
    (N.β A hA (Y ⊗ Y')).inv =
      (α_ Y Y' A).hom ≫ Y ◁ (N.β A hA Y').inv ≫ (α_ Y A Y').inv ≫ (N.β A hA Y).inv ▷ Y' ≫
        (α_ A Y Y').hom := by
  rw [← cancel_epi (N.β A hA (Y ⊗ Y')).hom, Iso.hom_inv_id, N.β_tensor_right]
  simp

/-- **Cells at separate places commute**, up to the braiding of their objects. -/
theorem interchange (φ : U ⊗ A ⟶ V) (ψ : U' ⊗ B ⟶ V') (hA : N.mem A) :
    pairCell (rightCell N φ hA U') (leftCell ψ V) =
      (U ⊗ U') ◁ (N.β A hA B).hom ≫ pairCell (leftCell ψ U) (rightCell N φ hA V') := by
  symm
  calc (U ⊗ U') ◁ (N.β A hA B).hom ≫ pairCell (leftCell ψ U) (rightCell N φ hA V')
      = 𝟙 _ ⊗≫ (U ⊗ U') ◁ (N.β A hA B).hom ⊗≫ U ◁ (ψ ▷ A ≫ (N.β A hA V').inv) ⊗≫ φ ▷ V' ⊗≫
          𝟙 _ := by simp only [pairCell, leftCell, rightCell]; monoidal
    _ = 𝟙 _ ⊗≫ U ◁ U' ◁ ((N.β A hA B).hom ≫ (N.β A hA B).inv) ⊗≫
          U ◁ (N.β A hA U').inv ▷ B ⊗≫ ((U ⊗ A) ◁ ψ ≫ φ ▷ V') ⊗≫ 𝟙 _ := by
        rw [whiskerRight_β_inv]; monoidal
    _ = 𝟙 _ ⊗≫ U ◁ (N.β A hA U').inv ▷ B ⊗≫ (φ ▷ (U' ⊗ B) ≫ V ◁ ψ) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, whisker_exchange]; monoidal
    _ = pairCell (rightCell N φ hA U') (leftCell ψ V) := by
        simp only [pairCell, leftCell, rightCell]; monoidal

/-- A cell with a hole commutes with a cell to its right. -/
theorem interchange_holeRight (φ : U ⊗ A ⟶ Z ⊗ V) (ψ : U' ⊗ B ⟶ V') (hA : N.mem A) :
    pairCell (holeRight N φ hA U') (leftCell (leftCell ψ V) Z) =
      (U ⊗ U') ◁ (N.β A hA B).hom ≫ pairCell (leftCell ψ U) (holeRight N φ hA V') := by
  have h := congrArg (· ≫ (α_ Z V V').hom) (interchange N φ ψ hA)
  simp only [Category.assoc] at h
  calc pairCell (holeRight N φ hA U') (leftCell (leftCell ψ V) Z)
      = pairCell (rightCell N φ hA U') (leftCell ψ (Z ⊗ V)) ≫ (α_ Z V V').hom := by
        simp only [pairCell, leftCell, holeRight]; monoidal
    _ = _ := by rw [h]; simp only [pairCell, holeRight, Category.assoc]

/-- Whiskering at the left respects one cell after another. -/
theorem leftCell_pairCell (φ : U ⊗ A ⟶ V) (ψ : V ⊗ B ⟶ W) (P : C) :
    leftCell (pairCell φ ψ) P = pairCell (leftCell φ P) (leftCell ψ P) := by
  simp only [pairCell, leftCell]; monoidal

/-- Whiskering at the right respects one cell after another. -/
theorem rightCell_pairCell (φ : U ⊗ A ⟶ V) (ψ : V ⊗ B ⟶ W) (hA : N.mem A) (hB : N.mem B)
    (Q : C) :
    rightCell N (pairCell φ ψ) (N.tensor_mem hA hB) Q =
      pairCell (rightCell N φ hA Q) (rightCell N ψ hB Q) := by
  have h : (N.β (A ⊗ B) (N.tensor_mem hA hB) Q).inv =
      (α_ Q A B).inv ≫ (N.β A hA Q).inv ▷ B ≫ (α_ A Q B).hom ≫ A ◁ (N.β B hB Q).inv ≫
        (α_ A B Q).inv := by
    rw [← cancel_epi (N.β (A ⊗ B) (N.tensor_mem hA hB) Q).hom, Iso.hom_inv_id,
      N.β_tensor_left A B hA hB]
    simp
  calc rightCell N (pairCell φ ψ) (N.tensor_mem hA hB) Q
      = 𝟙 _ ⊗≫ U ◁ (N.β A hA Q).inv ▷ B ⊗≫ ((U ⊗ A) ◁ (N.β B hB Q).inv ≫
          φ ▷ (B ⊗ Q)) ⊗≫ ψ ▷ Q ⊗≫ 𝟙 _ := by
        simp only [rightCell, pairCell, h]; monoidal
    _ = _ := by
        rw [whisker_exchange]
        simp only [rightCell, pairCell]; monoidal

end Plain

/-! ### Cells with holes -/

section Holes

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)
  {g h : G} {A B U U' V V' W Z P : C}

/-- A cell with a hole beside a piece of path `P` to its left, which what is left by the hole
passes. -/
def carryCell (φ : U ⊗ A ⟶ Z ⊗ V) (hP : S.grading.component g P) :
    (P ⊗ U) ⊗ A ⟶ (S.action.F g).obj Z ⊗ (P ⊗ V) :=
  (α_ P U A).hom ≫ P ◁ φ ≫ (α_ P Z V).inv ≫ (S.braiding g P hP Z).hom ▷ V ≫ (α_ _ P V).hom

/-- What is left by one hole passes what is left by another one, moved by the rest of the path. -/
def holeCrossing (hZ : S.grading.component g Z) (W : C) (h : G) :
    Z ⊗ (S.action.F h).obj W ⟶ (S.action.F (g * h)).obj W ⊗ Z :=
  (S.braiding g Z hZ ((S.action.F h).obj W)).hom ≫ (S.action.γ g h).hom.app W ▷ Z

/-- A piece of path followed by an object of degree one passes like the piece and the object. -/
theorem braiding_tensor_neutral (hP : S.grading.component g P)
    (hA : S.grading.component 1 A) (hPA : S.grading.component g (P ⊗ A)) (Z : C) :
    (S.braiding g (P ⊗ A) hPA Z).hom =
      (α_ P A Z).hom ≫ P ◁ (S.trivialBraiding A hA Z).hom ≫ (α_ P Z A).inv ≫
        (S.braiding g P hP Z).hom ▷ A ≫ (α_ _ P A).hom := by
  have hr := S.hexagon_reverse g 1 P A hP hA Z
  have hn := S.braiding_naturality_right g P hP (S.action.unitIso.hom.app Z)
  have key : eqToHom (congrArg (fun m => (S.action.F m).obj Z) (mul_one g)) =
      (S.action.γ g 1).inv.app Z ≫ (S.action.F g).map (S.action.unitIso.hom.app Z) := by
    rw [← cancel_epi ((S.action.γ g 1).hom.app Z), Iso.hom_inv_id_app_assoc,
      S.action.γ_app_one, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  dsimp only [Functor.id_obj, Functor.comp_obj] at hn hr key
  rw [← S.braiding_comp_eqToHom (mul_one g) (P ⊗ A) (S.grading.tensor_mem hP hA) hPA Z, key,
    S.trivialBraiding_hom]
  simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  have a1 := associator_inv_naturality_middle P (S.action.unitIso.hom.app Z) A
  dsimp only [Functor.id_obj] at a1
  rw [reassoc_of% a1, ← comp_whiskerRight_assoc, hn, comp_whiskerRight, Category.assoc,
    ← reassoc_of% hr]
  simp

/-- A hole passes a piece of path before or after that piece is pushed across a cell. -/
theorem braiding_cell (φ : U ⊗ A ⟶ V) (hA : S.grading.component 1 A)
    (hU : S.grading.component g U) (hV : S.grading.component g V) (Z : C) :
    φ ▷ Z ≫ (S.braiding g V hV Z).hom =
      (α_ U A Z).hom ≫ U ◁ (S.trivialBraiding A hA Z).hom ≫ (α_ U Z A).inv ≫
        (S.braiding g U hU Z).hom ▷ A ≫ (α_ _ U A).hom ≫ (S.action.F g).obj Z ◁ φ := by
  have hUA : S.grading.component g (U ⊗ A) := by
    simpa using S.grading.tensor_mem hU hA
  rw [S.braiding_naturality_left g hUA hV, braiding_tensor_neutral S hU hA hUA]
  simp

variable (φ : U ⊗ A ⟶ V) (hA : S.grading.component 1 A)

/-- A cell commutes with a cell with a hole to its right, which carries the piece it changes. -/
theorem interchange_carryCell (ψ : U' ⊗ B ⟶ Z ⊗ V') (hU : S.grading.component g U)
    (hV : S.grading.component g V) :
    pairCell (rightCell (.ofCrossed S) φ hA U') (carryCell S ψ hV) =
      (U ⊗ U') ◁ (S.trivialBraiding A hA B).hom ≫ pairCell (carryCell S ψ hU)
        (leftCell (rightCell (.ofCrossed S) φ hA V') ((S.action.F g).obj Z)) := by
  let N := NeutralBraiding.ofCrossed S
  have hi := interchange N φ ψ hA
  have h := β_inv_tensor_right N hA Z V'
  calc pairCell (rightCell N φ hA U') (carryCell S ψ hV)
      = pairCell (rightCell N φ hA U') (leftCell ψ V) ⊗≫ (S.braiding g V hV Z).hom ▷ V' ⊗≫
          𝟙 _ := by simp only [pairCell, leftCell, carryCell]; monoidal
    _ = ((U ⊗ U') ◁ (N.β A hA B).hom ≫ pairCell (leftCell ψ U) (rightCell N φ hA (Z ⊗ V'))) ⊗≫
          (S.braiding g V hV Z).hom ▷ V' ⊗≫ 𝟙 _ := by rw [hi]
    _ = 𝟙 _ ⊗≫ (U ⊗ U') ◁ (N.β A hA B).hom ⊗≫ U ◁ ψ ▷ A ⊗≫ (U ⊗ Z) ◁ (N.β A hA V').inv ⊗≫
          U ◁ (N.β A hA Z).inv ▷ V' ⊗≫ (φ ▷ Z ≫ (S.braiding g V hV Z).hom) ▷ V' ⊗≫ 𝟙 _ := by
        simp only [pairCell, leftCell, rightCell, h]; monoidal
    _ = 𝟙 _ ⊗≫ (U ⊗ U') ◁ (N.β A hA B).hom ⊗≫ U ◁ ψ ▷ A ⊗≫ (U ⊗ Z) ◁ (N.β A hA V').inv ⊗≫
          U ◁ ((N.β A hA Z).inv ≫ (S.trivialBraiding A hA Z).hom) ▷ V' ⊗≫
          (S.braiding g U hU Z).hom ▷ (A ⊗ V') ⊗≫
          (S.action.F g).obj Z ◁ φ ▷ V' ⊗≫ 𝟙 _ := by
        rw [braiding_cell S φ hA hU hV]; monoidal
    _ = 𝟙 _ ⊗≫ (U ⊗ U') ◁ (N.β A hA B).hom ⊗≫ U ◁ ψ ▷ A ⊗≫
          ((U ⊗ Z) ◁ (N.β A hA V').inv ≫ (S.braiding g U hU Z).hom ▷ (A ⊗ V')) ⊗≫
          (S.action.F g).obj Z ◁ φ ▷ V' ⊗≫ 𝟙 _ := by
        rw [show (N.β A hA Z).inv ≫ (S.trivialBraiding A hA Z).hom = 𝟙 _ from
          (N.β A hA Z).inv_hom_id]
        monoidal
    _ = _ := by
        rw [whisker_exchange]
        simp only [pairCell, leftCell, rightCell, carryCell]
        monoidal

/-- **Two holes commute**, up to the crossing of what they leave behind. -/
theorem interchange_holes (φ : U ⊗ A ⟶ Z ⊗ V) (ψ : U' ⊗ B ⟶ W ⊗ V')
    (hU : S.grading.component (g * h) U) (hZ : S.grading.component g Z)
    (hV : S.grading.component h V) :
    pairCell (holeRight (.ofCrossed S) φ hA U') (leftCell (carryCell S ψ hV) Z) ≫
        (α_ Z _ _).inv ≫ holeCrossing S hZ W h ▷ (V ⊗ V') =
      (U ⊗ U') ◁ (S.trivialBraiding A hA B).hom ≫ pairCell (carryCell S ψ hU)
        (leftCell (holeRight (.ofCrossed S) φ hA V') ((S.action.F (g * h)).obj W)) ≫
        (α_ _ Z _).inv := by
  let N := NeutralBraiding.ofCrossed S
  have hc := interchange_carryCell S φ hA ψ hU (S.grading.tensor_mem hZ hV)
  calc pairCell (holeRight N φ hA U') (leftCell (carryCell S ψ hV) Z) ≫
        (α_ Z _ _).inv ≫ holeCrossing S hZ W h ▷ (V ⊗ V')
      = pairCell (rightCell N φ hA U')
          (carryCell S ψ (S.grading.tensor_mem hZ hV)) ⊗≫ 𝟙 _ := by
        simp only [carryCell, braiding_tensor_hom S hZ hV, holeCrossing, pairCell, leftCell,
          holeRight]
        monoidal
    _ = _ := by
        rw [hc]
        simp only [pairCell, leftCell, holeRight]
        monoidal

end Holes

end DefectTQFT.BookCells
