/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.FlipCoupon
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Rotation
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Turns
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookWindows.Operators

/-!
# The pentagons of turned flips

Two of the identities that the flips of a letter satisfy are pentagons of the weighted vertices
turned twice to the left.  The weights of the turned flips cancel between neighbours.

## Main results

* `FieldTheoryResults.Orbifold.turned_mixed`: the identity at the end of the crossing line, `hA` of the
  reduction of a letter.
* `FieldTheoryResults.Orbifold.turned_pair_last`: the identity beside it, `hB`.
-/

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.BookCells (couponFront)
open DefectTQFT.SurgeryHQFT (cupPair capPair)
open TangleB.RibbonCat

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

section Rows

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {T : C}

/-- Two coupons against one between them, in a row. -/
theorem triple_low (x₁ x₂ x₃ : T ⊗ T ⟶ T ⊗ T) (R : C) :
    couponFront x₁ (T ⊗ R) ≫ T ◁ couponFront x₂ R ≫ couponFront x₃ (T ⊗ R) =
      (α_ T T (T ⊗ R)).inv ≫ (α_ (T ⊗ T) T R).inv ≫ (x₁ ▷ T ≫ onLast x₂ ≫ x₃ ▷ T) ▷ R ≫
        (α_ (T ⊗ T) T R).hom ≫ (α_ T T (T ⊗ R)).hom := by
  simp only [couponFront, onLast]; monoidal

/-- One coupon against two about it, in a row. -/
theorem triple_high (y₁ y₂ y₃ : T ⊗ T ⟶ T ⊗ T) (R : C) :
    T ◁ couponFront y₁ R ≫ couponFront y₂ (T ⊗ R) ≫ T ◁ couponFront y₃ R =
      (α_ T T (T ⊗ R)).inv ≫ (α_ (T ⊗ T) T R).inv ≫ (onLast y₁ ≫ y₂ ▷ T ≫ onLast y₃) ▷ R ≫
        (α_ (T ⊗ T) T R).hom ≫ (α_ T T (T ⊗ R)).hom := by
  simp only [couponFront, onLast]; monoidal

end Rows

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

omit [Preadditive C] in
/-- A cup and a cap at the left end straighten on the strand. -/
theorem cupPair_zigzag (X : C) :
    X ◁ cupPair θ X false ≫ (α_ X (Xᘁ : C) X).inv ≫ capPair θ X false ▷ X =
      (ρ_ X).hom ≫ (λ_ X).inv :=
  @ExactPairing.coevaluation_evaluation C _ _ (Xᘁ : C) X (TensorCat.twistedPairing θ X)

omit [Preadditive C] in
/-- A cup and a cap at the left end straighten on the dual. -/
theorem cupPair_zigzag_dual (X : C) :
    cupPair θ X false ▷ (Xᘁ : C) ≫ (α_ (Xᘁ : C) X (Xᘁ : C)).hom ≫
        (Xᘁ : C) ◁ capPair θ X false = (λ_ (Xᘁ : C)).hom ≫ (ρ_ (Xᘁ : C)).inv :=
  @ExactPairing.evaluation_coevaluation C _ _ (Xᘁ : C) X (TensorCat.twistedPairing θ X)

/-- Two turned flips between plain ones, before the turns. -/
theorem side_mixed :
    D.vertexBar ▷ D.T ≫ onLast (sideVertex D) ≫ sideVertex D ▷ D.T =
      onLast (β_ D.T D.T).inv ≫ sideVertex D ▷ D.T ≫ onLast D.vertexBar := by
  let z := (turnWeight D).hom
  let zi := (turnWeight D).inv
  have hb : (β_ D.T D.T).inv ≫ zi ▷ D.T = D.T ◁ zi ≫ (β_ D.T D.T).inv :=
    (braiding_inv_naturality_right D.T zi).symm
  calc
    _ = 𝟙 _ ⊗≫ (D.vertexBar ▷ D.T ≫ (D.T ⊗ D.T) ◁ zi) ⊗≫ D.T ◁ D.vertex ⊗≫
        D.T ◁ (z ≫ zi) ▷ D.T ⊗≫ D.vertex ▷ D.T ⊗≫ z ▷ (D.T ⊗ D.T) ⊗≫ 𝟙 _ := by
      simp only [sideVertex, onLast, z, zi]; monoidal
    _ = 𝟙 _ ⊗≫ (D.T ⊗ D.T) ◁ zi ⊗≫
        (D.vertexBar ▷ D.T ≫ onLast D.vertex ≫ D.vertex ▷ D.T) ⊗≫ z ▷ (D.T ⊗ D.T) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; simp only [z, zi, Iso.hom_inv_id, onLast]; monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ (D.T ◁ zi ≫ (β_ D.T D.T).inv) ⊗≫ D.vertex ▷ D.T ⊗≫
        (D.T ◁ D.vertexBar ≫ z ▷ (D.T ⊗ D.T)) ⊗≫ 𝟙 _ := by
      rw [vertexBar_mixed D]; simp only [onLast]; monoidal
    _ = _ := by
      rw [← hb, whisker_exchange]; simp only [sideVertex, onLast, z, zi]; monoidal

/-- **The identity at the end of the crossing line**: three turned flips are two and a passage. -/
theorem turned_mixed (R : C) :
    couponFront (leftTurn θ D.T (sideVertex D)) ((D.Tᘁ : C) ⊗ R) ≫
        (D.Tᘁ : C) ◁ couponFront (leftTurn θ D.T (sideVertex D)) R ≫
          couponFront (halfTurn θ D.T D.vertexBar) (D.T ⊗ R) =
      D.T ◁ couponFront (halfTurn θ D.T D.vertexBar) R ≫
        passFront D.T (D.Tᘁ : C) ((D.Tᘁ : C) ⊗ R) ≫
          (D.Tᘁ : C) ◁ couponFront (leftTurn θ D.T (sideVertex D)) R := by
  have hθ : TensorCat.IsTwist θ := D.isRibbon.1
  have z := cupPair_zigzag (θ := θ) D.T
  let cv := cupPair θ D.T false
  let ev := capPair θ D.T false
  have h₁ := triple_turnLeft D.vertexBar (sideVertex D) (sideVertex D) (β_ D.T D.T).inv
    (sideVertex D) D.vertexBar cv ev cv ev cv ev z z fun S => by
      rw [triple_low, triple_high, side_mixed]
  have h₂ := triple_turnLeft _ _ _ _ _ _ cv ev cv ev cv ev z z h₁ R
  have hh : halfTurn θ D.T D.vertexBar =
      BookPicture.turnLeft (BookPicture.turnLeft D.vertexBar cv ev) cv ev :=
    turnRight_turnRight hθ D.vertexBar
  have hb : BookPicture.turnLeft (β_ D.T D.T).inv cv ev = (β_ D.T (D.Tᘁ : C)).hom :=
    turnLeft_braiding_inv cv ev (cupPair_zigzag_dual D.T)
  erw [hb] at h₂
  rw [hh, passFront_eq]
  exact h₂


/-- A turned weight on the second line below `α`. -/
theorem turnWeightInv_vertex :
    D.T ◁ (turnWeight D).inv ≫ D.vertex =
      (D.sheetWeight 1).inv ▷ D.T ≫ D.vertex ≫ D.T ◁ (D.sheetWeight 1).hom := by
  have e : D.T ◁ D.leftWeight.inv ≫ D.vertex = (D.sheetWeight 1).inv ▷ D.T ≫ D.vertex := by
    rw [← cancel_epi ((D.sheetWeight 1).hom ▷ D.T), ← comp_whiskerRight_assoc, Iso.hom_inv_id,
      id_whiskerRight, Category.id_comp, ← whisker_exchange_assoc, sheetSecond_vertex,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  simp only [turnWeight, Iso.trans_inv, Iso.symm_inv, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [e, whisker_exchange_assoc, sheetFirst_vertex]

/-- A turned weight on the second line above `ᾱ`. -/
theorem vertexBar_turnWeight :
    D.vertexBar ≫ D.T ◁ (turnWeight D).hom =
      D.T ◁ (D.sheetWeight 1).inv ≫ D.vertexBar ≫ (D.sheetWeight 1).hom ▷ D.T := by
  have e : D.vertexBar ≫ D.T ◁ (D.sheetWeight 0).inv =
      D.T ◁ (D.sheetWeight 1).inv ≫ D.vertexBar := by
    rw [← cancel_epi (D.T ◁ (D.sheetWeight 1).hom), reassoc_of% sheetSecond_vertexBar D]
    simp [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp_assoc]
  simp only [turnWeight, Iso.trans_hom, Iso.symm_hom, MonoidalCategory.whiskerLeft_comp]
  rw [reassoc_of% vertexBar_sheetSecond D, ← whisker_exchange, reassoc_of% e]

/-- Turned weights on both lines below `ᾱ` are one above it. -/
theorem turnWeight_pair_vertexBar :
    (turnWeight D).hom ▷ D.T ≫ D.T ◁ (turnWeight D).hom ≫ D.vertexBar =
      D.vertexBar ≫ (turnWeight D).hom ▷ D.T := by
  have e : D.T ◁ (D.sheetWeight 0).inv ≫ D.vertexBar =
      D.vertexBar ≫ (D.sheetWeight 0).inv ▷ D.T := by
    rw [← cancel_epi (D.T ◁ (D.sheetWeight 0).hom), reassoc_of% sheetFirst_vertexBar D]
    simp [← comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp_assoc]
  have e' : D.T ◁ (turnWeight D).hom ≫ D.vertexBar =
      (D.sheetWeight 0).hom ▷ D.T ≫ D.vertexBar ≫ (D.sheetWeight 0).inv ▷ D.T := by
    simp only [turnWeight, Iso.trans_hom, Iso.symm_hom, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    rw [e, ← reassoc_of% sheetFirst_vertexBar_below D]
  rw [e', ← comp_whiskerRight_assoc]
  simp only [turnWeight, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rw [reassoc_of% leftWeight_vertexBar D, comp_whiskerRight]

/-- A turned flip of each sign beside a plain one, before the turns. -/
theorem side_pair_last :
    D.vertexBar ▷ D.T ≫ onLast (sideVertexBar D) ≫ sideVertex D ▷ D.T =
      onLast (sideVertex D) ≫ sideVertexBar D ▷ D.T ≫ onLast (β_ D.T D.T).hom := by
  let z := (turnWeight D).hom
  let zi := (turnWeight D).inv
  let s := (D.sheetWeight 1).hom
  let si := (D.sheetWeight 1).inv
  have hA : D.T ◁ zi ≫ D.vertex = si ▷ D.T ≫ D.vertex ≫ D.T ◁ s := turnWeightInv_vertex D
  have hB : D.vertexBar ≫ D.T ◁ z = D.T ◁ si ≫ D.vertexBar ≫ s ▷ D.T := vertexBar_turnWeight D
  have hC : s ▷ D.T ≫ D.T ◁ zi ≫ D.vertex = D.vertex ≫ D.T ◁ s := by
    rw [hA, ← comp_whiskerRight_assoc]; simp [s, si]
  have hD : z ▷ D.T ≫ D.T ◁ z ≫ D.vertexBar = D.vertexBar ≫ z ▷ D.T :=
    turnWeight_pair_vertexBar D
  calc
    _ = 𝟙 _ ⊗≫ (D.vertexBar ≫ D.T ◁ z) ▷ D.T ⊗≫
        D.T ◁ D.vertexBar ⊗≫ ((D.T ⊗ D.T) ◁ zi ≫ (D.T ◁ zi) ▷ D.T) ⊗≫ D.vertex ▷ D.T ⊗≫
          z ▷ (D.T ⊗ D.T) ⊗≫ 𝟙 _ := by
      simp only [sideVertex, sideVertexBar, onLast, z, zi]; monoidal
    _ = 𝟙 _ ⊗≫ (D.T ◁ si) ▷ D.T ⊗≫ D.vertexBar ▷ D.T ⊗≫
        (s ▷ (D.T ⊗ D.T) ≫ D.T ◁ D.vertexBar) ⊗≫
        ((D.T ◁ zi) ▷ D.T ≫ (D.T ⊗ D.T) ◁ zi) ⊗≫ D.vertex ▷ D.T ⊗≫
          z ▷ (D.T ⊗ D.T) ⊗≫ 𝟙 _ := by
      rw [hB, whisker_exchange (f := D.T ◁ zi)]; monoidal
    _ = 𝟙 _ ⊗≫ (D.T ◁ si) ▷ D.T ⊗≫ D.vertexBar ▷ D.T ⊗≫ D.T ◁ D.vertexBar ⊗≫
        (s ▷ D.T ≫ D.T ◁ zi) ▷ D.T ⊗≫ ((D.T ⊗ D.T) ◁ zi ≫ D.vertex ▷ D.T) ⊗≫
          z ▷ (D.T ⊗ D.T) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (D.T ◁ si) ▷ D.T ⊗≫ D.vertexBar ▷ D.T ⊗≫ D.T ◁ D.vertexBar ⊗≫
        (s ▷ D.T ≫ D.T ◁ zi ≫ D.vertex) ▷ D.T ⊗≫
        (D.T ⊗ D.T) ◁ zi ⊗≫ z ▷ (D.T ⊗ D.T) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (D.T ◁ si) ▷ D.T ⊗≫
        (D.vertexBar ▷ D.T ≫ onLast D.vertexBar ≫ D.vertex ▷ D.T) ⊗≫ (D.T ◁ s) ▷ D.T ⊗≫
        (D.T ⊗ D.T) ◁ zi ⊗≫ z ▷ (D.T ⊗ D.T) ⊗≫ 𝟙 _ := by
      rw [hC]; simp only [onLast]; monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ (si ▷ D.T ≫ D.vertex) ⊗≫ D.vertexBar ▷ D.T ⊗≫
        D.T ◁ ((β_ D.T D.T).hom ≫ s ▷ D.T) ⊗≫
        (D.T ⊗ D.T) ◁ zi ⊗≫ z ▷ (D.T ⊗ D.T) ⊗≫ 𝟙 _ := by
      rw [vertexBar_pair_last D]; simp only [onLast]; monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ (si ▷ D.T ≫ D.vertex) ⊗≫
        (D.vertexBar ▷ D.T ≫ (D.T ⊗ D.T) ◁ s) ⊗≫ D.T ◁ (β_ D.T D.T).hom ⊗≫
        (D.T ⊗ D.T) ◁ zi ⊗≫ z ▷ (D.T ⊗ D.T) ⊗≫ 𝟙 _ := by
      rw [← braiding_naturality_right]; monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ (si ▷ D.T ≫ D.vertex ≫ D.T ◁ s) ⊗≫
        D.vertexBar ▷ D.T ⊗≫ D.T ◁ ((β_ D.T D.T).hom ≫ D.T ◁ zi) ⊗≫
          z ▷ (D.T ⊗ D.T) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ (D.T ◁ zi ≫ D.vertex) ⊗≫ D.vertexBar ▷ D.T ⊗≫
        D.T ◁ (zi ▷ D.T) ⊗≫ (D.T ◁ (β_ D.T D.T).hom ≫ z ▷ (D.T ⊗ D.T)) ⊗≫ 𝟙 _ := by
      rw [← hA, ← braiding_naturality_left]; monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ (D.T ◁ zi ≫ D.vertex) ⊗≫
        (D.vertexBar ≫ (D.T ◁ zi ≫ z ▷ D.T)) ▷ D.T ⊗≫ D.T ◁ (β_ D.T D.T).hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ (D.T ◁ zi ≫ D.vertex) ⊗≫ (z ▷ D.T ≫ D.T ◁ z) ▷ D.T ⊗≫
        (D.vertexBar ≫ D.T ◁ zi) ▷ D.T ⊗≫ D.T ◁ (β_ D.T D.T).hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange (f := z), ← reassoc_of% hD]; monoidal
    _ = _ := by
      rw [← whisker_exchange (f := z)]
      simp only [sideVertex, sideVertexBar, onLast, z, zi]; monoidal

/-- **The identity beside it**: three turned flips are a passage and two. -/
theorem turned_pair_last (R : C) :
    couponFront (leftTurn θ D.T (sideVertexBar D)) ((D.Tᘁ : C) ⊗ R) ≫
        (D.Tᘁ : C) ◁ couponFront (leftTurn θ D.T (sideVertex D)) R ≫
          couponFront (halfTurn θ D.T D.vertexBar) (D.T ⊗ R) =
      D.T ◁ passFront (D.Tᘁ : C) (D.Tᘁ : C) R ≫
        couponFront (leftTurn θ D.T (sideVertex D)) ((D.Tᘁ : C) ⊗ R) ≫
          (D.Tᘁ : C) ◁ couponFront (leftTurn θ D.T (sideVertexBar D)) R := by
  have z := cupPair_zigzag (θ := θ) D.T
  let cv := cupPair θ D.T false
  let ev := capPair θ D.T false
  have h₁ := triple_turnLeft D.vertexBar (sideVertexBar D) (sideVertex D) (sideVertex D)
    (sideVertexBar D) (β_ D.T D.T).hom cv ev cv ev cv ev z z fun S => by
      rw [triple_low, triple_high, side_pair_last]
  have h₂ := triple_turnLeft _ _ _ _ _ _ cv ev cv ev cv ev z z h₁ R
  have hh : halfTurn θ D.T D.vertexBar =
      BookPicture.turnLeft (BookPicture.turnLeft D.vertexBar cv ev) cv ev :=
    turnRight_turnRight D.isRibbon.1 D.vertexBar
  have hb : BookPicture.turnLeft (β_ D.T D.T).hom cv ev = (β_ (D.Tᘁ : C) D.T).inv :=
    turnLeft_braiding cv ev (cupPair_zigzag_dual D.T)
  have hb' : BookPicture.turnLeft (β_ (D.Tᘁ : C) D.T).inv cv ev =
      (β_ (D.Tᘁ : C) (D.Tᘁ : C)).hom :=
    turnLeft_braiding_inv cv ev (cupPair_zigzag_dual D.T)
  erw [hb, hb'] at h₂
  rw [hh, passFront_eq]
  exact h₂

end FieldTheoryResults.Orbifold

end
