/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.TurnedPentagons
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.SlotFlip

/-!
# The pentagons at the two ends of a window

At each end of the window of a letter three flips and a passage are one flip beside a pair of
turned flips on the outer lines.  Both identities come from the pentagon of three vertices back,
turned to the right.

## Main results

* `FieldTheoryResults.Orbifold.turned_rightEnd`, `turned_leftEnd`: the two identities, `hR` and `hL` of the
  reduction of a letter.
-/

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.BookCells (couponFront)
open DefectTQFT.SurgeryHQFT (cupPair capPair)
open TangleB.RibbonCat

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

section Turn

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A braiding turned to the right is an inverse braiding. -/
theorem turnRight_braiding {a b b' : C} (cv : 𝟙_ C ⟶ b ⊗ b') (ev : b' ⊗ b ⟶ 𝟙_ C)
    (z : b' ◁ cv ≫ (α_ b' b b').inv ≫ ev ▷ b' = (ρ_ b').hom ≫ (λ_ b').inv) :
    BookPicture.turnRight (β_ a b).hom cv ev = (β_ a b').inv := by
  have h : a ◁ cv ≫ (α_ a b b').inv ≫ (β_ a b).hom ▷ b' =
      (ρ_ a).hom ≫ (λ_ a).inv ≫ cv ▷ a ≫ (α_ b b' a).hom ≫ b ◁ (β_ a b').inv ≫
        (α_ b a b').inv := by
    have e := BraidedCategory.braiding_naturality_right a cv
    rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at e
    rw [← cancel_mono ((α_ b a b').hom ≫ b ◁ (β_ a b').hom ≫ (α_ b b' a).inv)]
    simpa using e
  calc
    _ = 𝟙 _ ⊗≫ b' ◁ (a ◁ cv ≫ (α_ a b b').inv ≫ (β_ a b).hom ▷ b') ⊗≫ ev ▷ (a ⊗ b') ⊗≫
        𝟙 _ := by
      simp only [BookPicture.turnRight]; monoidal
    _ = 𝟙 _ ⊗≫ b' ◁ cv ▷ a ⊗≫ ((b' ⊗ b) ◁ (β_ a b').inv ≫ ev ▷ (a ⊗ b')) ⊗≫ 𝟙 _ := by
      rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ (b' ◁ cv ≫ (α_ b' b b').inv ≫ ev ▷ b') ▷ a ⊗≫ (β_ a b').inv ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [z]; monoidal

/-- An inverse braiding before a passage leaves a pair of coupons on the right. -/
theorem couponFront_passage_right {A B E E' G G' H K M N Q : C} (k : K ⊗ Q ⟶ A ⊗ B)
    (n : H ⊗ A ⟶ E ⊗ E') (g : E' ⊗ B ⟶ G ⊗ G') (f : H ⊗ K ⟶ G ⊗ M) (x : M ⊗ Q ⟶ E ⊗ G')
    (l : E ⊗ G' ⟶ N ⊗ Q) {R : C}
    (h : couponFront f (Q ⊗ R) ≫ G ◁ couponFront x R ≫ couponFront (β_ E G).inv (G' ⊗ R) =
      H ◁ couponFront k R ≫ couponFront n (B ⊗ R) ≫ E ◁ couponFront g R) :
    H ◁ couponFront k R ≫ couponFront n (B ⊗ R) ≫ E ◁ couponFront g R ≫
        passFront E G (G' ⊗ R) ≫ G ◁ couponFront l R =
      couponFront f (Q ⊗ R) ≫ G ◁ couponFront (x ≫ l) R := by
  rw [← reassoc_of% h, passFront_eq, ← Category.assoc (couponFront (β_ E G).inv _),
    couponFront_comp, Iso.inv_hom_id, ← couponFront_comp x l]
  simp [couponFront]

/-- An inverse braiding before a passage leaves a pair of coupons on the left. -/
theorem couponFront_passage_left {A B D' E G I J K L M P : C} (k : P ⊗ K ⟶ A ⊗ B)
    (n : B ⊗ L ⟶ D' ⊗ E) (g : A ⊗ D' ⟶ I ⊗ J) (f : K ⊗ L ⟶ M ⊗ J) (x : P ⊗ M ⟶ I ⊗ E)
    (l : I ⊗ E ⟶ P ⊗ G) {R : C}
    (h : couponFront k (L ⊗ R) ≫ A ◁ couponFront n R ≫ couponFront g (E ⊗ R) =
      P ◁ couponFront f R ≫ couponFront x (J ⊗ R) ≫ I ◁ couponFront (β_ J E).inv R) :
    couponFront k (L ⊗ R) ≫ A ◁ couponFront n R ≫ couponFront g (E ⊗ R) ≫
        I ◁ passFront J E R ≫ couponFront l (J ⊗ R) =
      P ◁ couponFront f R ≫ couponFront (x ≫ l) (J ⊗ R) := by
  rw [reassoc_of% h, passFront_eq, ← MonoidalCategory.whiskerLeft_comp_assoc, couponFront_comp,
    Iso.inv_hom_id, ← couponFront_comp x l]
  simp [couponFront]

end Turn

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

omit [Preadditive C] in
/-- A cup and a cap at the right end straighten on the strand. -/
theorem cupPair_zigzag_right (X : C) :
    cupPair θ X true ▷ X ≫ (α_ X (Xᘁ : C) X).hom ≫ X ◁ capPair θ X true =
      (λ_ X).hom ≫ (ρ_ X).inv :=
  ExactPairing.evaluation_coevaluation X (Xᘁ : C)

omit [Preadditive C] in
/-- A cup and a cap at the right end straighten on the dual. -/
theorem cupPair_zigzag_right_dual (X : C) :
    (Xᘁ : C) ◁ cupPair θ X true ≫ (α_ (Xᘁ : C) X (Xᘁ : C)).inv ≫
        capPair θ X true ▷ (Xᘁ : C) = (ρ_ (Xᘁ : C)).hom ≫ (λ_ (Xᘁ : C)).inv :=
  ExactPairing.coevaluation_evaluation X (Xᘁ : C)

/-- The pentagon with the first flips turned, before the turns. -/
theorem side_rightEnd :
    sideVertexBar D ▷ D.T ≫ onLast (β_ D.T D.T).hom ≫ D.vertexBar ▷ D.T =
      onLast D.vertexBar ≫ sideVertexBar D ▷ D.T ≫ onLast (sideVertexBar D) := by
  let z := (turnWeight D).hom
  let zi := (turnWeight D).inv
  calc
    _ = 𝟙 _ ⊗≫ (z ▷ D.T ≫ D.vertexBar) ▷ D.T ⊗≫
        D.T ◁ (zi ▷ D.T ≫ (β_ D.T D.T).hom) ⊗≫ D.vertexBar ▷ D.T ⊗≫ 𝟙 _ := by
      simp only [sideVertexBar, onLast, z, zi]; monoidal
    _ = 𝟙 _ ⊗≫ (z ▷ D.T ≫ D.vertexBar) ▷ D.T ⊗≫ D.T ◁ (β_ D.T D.T).hom ⊗≫
        ((D.T ⊗ D.T) ◁ zi ≫ D.vertexBar ▷ D.T) ⊗≫ 𝟙 _ := by
      rw [braiding_naturality_left]; monoidal
    _ = 𝟙 _ ⊗≫ z ▷ (D.T ⊗ D.T) ⊗≫
        (D.vertexBar ▷ D.T ≫ onLast (β_ D.T D.T).hom ≫ D.vertexBar ▷ D.T) ⊗≫
        (D.T ⊗ D.T) ◁ zi ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; simp only [onLast]; monoidal
    _ = 𝟙 _ ⊗≫ (z ▷ (D.T ⊗ D.T) ≫ D.T ◁ D.vertexBar) ⊗≫ D.vertexBar ▷ D.T ⊗≫
        D.T ◁ ((zi ≫ z) ▷ D.T ≫ D.vertexBar ≫ D.T ◁ zi) ⊗≫ 𝟙 _ := by
      rw [vertexBar_pentagon_back D]; simp only [z, zi, Iso.inv_hom_id, onLast]; monoidal
    _ = _ := by
      rw [← whisker_exchange]; simp only [sideVertexBar, onLast, z, zi]; monoidal

/-- Inverse turned weights on both lines below `ᾱ` are one above it. -/
theorem turnWeightInv_pair_vertexBar :
    D.T ◁ (turnWeight D).inv ≫ (turnWeight D).inv ▷ D.T ≫ D.vertexBar =
      D.vertexBar ≫ (turnWeight D).inv ▷ D.T := by
  rw [← cancel_mono ((turnWeight D).hom ▷ D.T), Category.assoc, Category.assoc, Category.assoc,
    ← turnWeight_pair_vertexBar D]
  simp [← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← comp_whiskerRight]

/-- The pentagon with the last flips turned, before the turns. -/
theorem side_leftEnd :
    D.vertexBar ▷ D.T ≫ onLast (β_ D.T D.T).hom ≫ sideVertexBar D ▷ D.T =
      onLast (sideVertexBar D) ≫ sideVertexBar D ▷ D.T ≫ onLast D.vertexBar := by
  let z := (turnWeight D).hom
  let zi := (turnWeight D).inv
  have hD : z ▷ D.T ≫ D.T ◁ z ≫ D.vertexBar = D.vertexBar ≫ z ▷ D.T :=
    turnWeight_pair_vertexBar D
  have hI : D.T ◁ zi ≫ zi ▷ D.T ≫ D.vertexBar = D.vertexBar ≫ zi ▷ D.T :=
    turnWeightInv_pair_vertexBar D
  calc
    _ = 𝟙 _ ⊗≫ D.vertexBar ▷ D.T ⊗≫ (D.T ◁ (β_ D.T D.T).hom ≫ z ▷ (D.T ⊗ D.T)) ⊗≫
        D.vertexBar ▷ D.T ⊗≫ (D.T ◁ zi) ▷ D.T ⊗≫ 𝟙 _ := by
      simp only [sideVertexBar, onLast, z, zi]; monoidal
    _ = 𝟙 _ ⊗≫ (D.vertexBar ≫ z ▷ D.T) ▷ D.T ⊗≫ D.T ◁ (β_ D.T D.T).hom ⊗≫
        D.vertexBar ▷ D.T ⊗≫ (D.T ◁ zi) ▷ D.T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (z ▷ D.T ≫ D.T ◁ z) ▷ D.T ⊗≫
        (D.vertexBar ▷ D.T ≫ onLast (β_ D.T D.T).hom ≫ D.vertexBar ▷ D.T) ⊗≫
        (D.T ◁ zi) ▷ D.T ⊗≫ 𝟙 _ := by
      rw [← hD]; simp only [onLast]; monoidal
    _ = 𝟙 _ ⊗≫ z ▷ (D.T ⊗ D.T) ⊗≫ D.T ◁ (z ▷ D.T ≫ D.vertexBar) ⊗≫
        D.vertexBar ▷ D.T ⊗≫ D.T ◁ (D.vertexBar ≫ zi ▷ D.T) ⊗≫ 𝟙 _ := by
      rw [vertexBar_pentagon_back D]; simp only [onLast]; monoidal
    _ = 𝟙 _ ⊗≫ z ▷ (D.T ⊗ D.T) ⊗≫ D.T ◁ (z ▷ D.T ≫ D.vertexBar) ⊗≫
        (D.vertexBar ▷ D.T ≫ (D.T ⊗ D.T) ◁ zi) ⊗≫ D.T ◁ (zi ▷ D.T ≫ D.vertexBar) ⊗≫ 𝟙 _ := by
      rw [← hI]; monoidal
    _ = 𝟙 _ ⊗≫ (z ▷ (D.T ⊗ D.T) ≫ D.T ◁ (z ▷ D.T ≫ D.vertexBar ≫ D.T ◁ zi)) ⊗≫
        D.vertexBar ▷ D.T ⊗≫ D.T ◁ (zi ▷ D.T ≫ D.vertexBar) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [← whisker_exchange]; simp only [sideVertexBar, onLast, z, zi]; monoidal

/-- **The identity at the right end of a window**: three flips and a passage are a flip and two on
the lines beside it. -/
theorem turned_rightEnd (R : C) :
    (D.Tᘁ : C) ◁ couponFront (rightTurn θ D.T (sideVertexBar D)) R ≫
        couponFront (rightTurn θ D.T (sideVertexBar D)) ((D.Tᘁ : C) ⊗ R) ≫
          D.T ◁ couponFront (halfTurn θ D.T D.vertexBar) R ≫
            passFront D.T (D.Tᘁ : C) ((D.Tᘁ : C) ⊗ R) ≫
              (D.Tᘁ : C) ◁ couponFront (leftTurn θ D.T (sideVertex D)) R =
      couponFront (halfTurn θ D.T D.vertexBar) (D.T ⊗ R) ≫ (D.Tᘁ : C) ◁
        couponFront (rightTurn θ D.T (sideVertexBar D) ≫ leftTurn θ D.T (sideVertex D)) R := by
  have z := cupPair_zigzag_right (θ := θ) D.T
  let cv := cupPair θ D.T true
  let ev := capPair θ D.T true
  have h₁ := triple_turnRight (sideVertexBar D) (β_ D.T D.T).hom D.vertexBar D.vertexBar
    (sideVertexBar D) (sideVertexBar D) cv ev cv ev cv ev z z fun S => by
      rw [triple_low, triple_high, side_rightEnd]
  have h₂ := triple_turnRight _ _ _ _ _ _ cv ev cv ev cv ev z z h₁ R
  have hb : BookPicture.turnRight (β_ D.T D.T).hom cv ev = (β_ D.T (D.Tᘁ : C)).inv :=
    turnRight_braiding cv ev (cupPair_zigzag_right_dual D.T)
  erw [hb] at h₂
  exact couponFront_passage_right (C := C) _ _ _ _ _ _ h₂

/-- **The identity at the left end of a window**: three flips and a passage are a flip and two on
the lines beside it. -/
theorem turned_leftEnd (R : C) :
    couponFront (rightTurn θ D.T (sideVertexBar D)) (D.T ⊗ R) ≫
        D.T ◁ couponFront (rightTurn θ D.T (sideVertexBar D)) R ≫
          couponFront D.vertexBar ((D.Tᘁ : C) ⊗ R) ≫
            D.T ◁ passFront D.T (D.Tᘁ : C) R ≫
              couponFront (leftTurn θ D.T (sideVertex D)) (D.T ⊗ R) =
      (D.Tᘁ : C) ◁ couponFront D.vertexBar R ≫
        couponFront (rightTurn θ D.T (sideVertexBar D) ≫ leftTurn θ D.T (sideVertex D))
          (D.T ⊗ R) := by
  have z := cupPair_zigzag_right (θ := θ) D.T
  let cv := cupPair θ D.T true
  let ev := capPair θ D.T true
  have h₁ := triple_turnRight D.vertexBar (β_ D.T D.T).hom (sideVertexBar D) (sideVertexBar D)
    (sideVertexBar D) D.vertexBar cv ev cv ev cv ev z z (fun S => by
      rw [triple_low, triple_high, side_leftEnd]) R
  have hb : BookPicture.turnRight (β_ D.T D.T).hom cv ev = (β_ D.T (D.Tᘁ : C)).inv :=
    turnRight_braiding cv ev (cupPair_zigzag_right_dual D.T)
  erw [hb] at h₁
  exact couponFront_passage_left (C := C) _ _ _ _ _ _ h₁

end FieldTheoryResults.Orbifold

end
