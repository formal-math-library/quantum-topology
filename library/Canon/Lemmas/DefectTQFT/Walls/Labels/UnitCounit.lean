/-
The counits of the two algebras undo the projector of a product with the unit.
-/
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.Product
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.Unit
import Canon.Lemmas.DefectTQFT.Walls.Labels.CounitLaws

/-!
# The counit of the unit bimodule

* `DefectTQFT.Walls.pairUnitCounit`: `ε ⊗ ε` on `A ⊗ B`.
* `DefectTQFT.Walls.pairUnitElement_projector_counit`,
  `DefectTQFT.Walls.projector_pairUnitElement_counit`: inserting the product of the units,
  projecting and applying it is the identity.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

namespace DefectTQFT.Walls

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E] {A B : E}
  [FrobeniusObj A] [FrobeniusObj B]

variable (A B) in
/-- The product of the two counits. -/
def pairUnitCounit : A ⊗ B ⟶ 𝟙_ E :=
  (ε[A] ⊗ₘ ε[B]) ≫ (λ_ (𝟙_ E)).hom

omit [BraidedCategory E] in
/-- The counit on the first leg of the copairing gives the unit. -/
theorem copairing_counit_left : (η[A] ≫ Δ[A]) ≫ ε[A] ▷ A ≫ (λ_ A).hom = η[A] := by
  rw [Category.assoc, ComonObj.counit_comul_assoc, Iso.inv_hom_id, Category.comp_id]

omit [BraidedCategory E] in
/-- The counit on the second leg of the copairing gives the unit. -/
theorem copairing_counit_right : (η[A] ≫ Δ[A]) ≫ A ◁ ε[A] ≫ (ρ_ A).hom = η[A] := by
  rw [Category.assoc, ComonObj.comul_counit_assoc, Iso.inv_hom_id, Category.comp_id]

variable (X : Bimod (Mon.mk A) (Mon.mk B))

/-- Inserting the units on the left respects the action of `A` moved to the second factor. -/
theorem pairUnitElement_left_actLeft :
    A ◁ ((λ_ X.X).inv ≫ pairUnitElement A B ▷ X.X) ≫ pairLeftSnd (pairUnit A B) X =
      X.actLeft ≫ (λ_ X.X).inv ≫ pairUnitElement A B ▷ X.X := by
  change A ◁ ((λ_ X.X).inv ≫ pairUnitElement A B ▷ X.X) ≫ (α_ A (A ⊗ B) X.X).inv ≫
    (β_ A (A ⊗ B)).hom ▷ X.X ≫ (α_ (A ⊗ B) A X.X).hom ≫ (A ⊗ B) ◁ X.actLeft = _
  rw [whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc (A ◁ pairUnitElement A B), braiding_naturality_right,
    comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange,
    braiding_tensorUnit_right, leftUnitor_inv_naturality_assoc]
  monoidal

/-- Inserting the units on the left turns the moved action of `B` into moving `B` past. -/
theorem pairUnitElement_left_actRightFst :
    ((λ_ X.X).inv ≫ pairUnitElement A B ▷ X.X) ▷ B ≫ pairRightFst (pairUnit A B) X =
      (β_ X.X B).hom ≫ ((λ_ B).inv ≫ η[A] ▷ B) ▷ X.X := by
  have hk : (λ_ B).inv ≫ pairUnitElement A B ▷ B ≫ (α_ A B B).hom ≫ A ◁ μ[B] =
      (λ_ B).inv ≫ η[A] ▷ B := by
    simp only [pairUnitElement, tensorHom_def, comp_whiskerRight, Category.assoc]
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, MonObj.one_mul]
    monoidal
  rw [← Iso.inv_comp_eq]
  change (β_ X.X B).inv ≫ ((λ_ X.X).inv ≫ pairUnitElement A B ▷ X.X) ▷ B ≫
    (α_ (A ⊗ B) X.X B).hom ≫ (A ⊗ B) ◁ (β_ X.X B).hom ≫ (α_ (A ⊗ B) B X.X).inv ≫
      ((α_ A B B).hom ≫ A ◁ μ[B]) ▷ X.X = _
  rw [point_actRight X (A ⊗ B), hk]

/-- Inserting the units on the right turns the moved action of `A` into moving `A` past. -/
theorem pairUnitElement_right_actLeftSnd :
    A ◁ ((ρ_ X.X).inv ≫ X.X ◁ pairUnitElement A B) ≫ pairLeftSnd X (pairUnit A B) =
      (β_ A X.X).hom ≫ X.X ◁ ((ρ_ A).inv ≫ A ◁ η[B]) := by
  have hk : (ρ_ A).inv ≫ A ◁ pairUnitElement A B ≫ (α_ A A B).inv ≫ μ[A] ▷ B =
      (ρ_ A).inv ≫ A ◁ η[B] := by
    simp only [pairUnitElement, tensorHom_def', MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, MonObj.mul_one]
    monoidal
  rw [← Iso.inv_comp_eq]
  change (β_ A X.X).inv ≫ A ◁ ((ρ_ X.X).inv ≫ X.X ◁ pairUnitElement A B) ≫
    (α_ A X.X (A ⊗ B)).inv ≫ (β_ A X.X).hom ▷ (A ⊗ B) ≫ (α_ X.X A (A ⊗ B)).hom ≫
      X.X ◁ ((α_ A A B).inv ≫ μ[A] ▷ B) = _
  rw [point_actLeft X (A ⊗ B), hk]

/-- Inserting the units on the left, projecting and applying the counits is the identity. -/
theorem pairUnitElement_projector_counit :
    ((λ_ X.X).inv ≫ pairUnitElement A B ▷ X.X) ≫ pairProjector (pairUnit A B) X ≫
      pairUnitCounit A B ▷ X.X ≫ (λ_ X.X).hom = 𝟙 X.X := by
  let U := pairUnit A B
  let p := (λ_ X.X).inv ≫ pairUnitElement A B ▷ X.X
  let s := (ρ_ X.X).inv ≫ X.X ◁ (η[B] ≫ Δ[B]) ≫ (α_ X.X B B).inv ≫ (β_ X.X B).hom ▷ B ≫
    (α_ B X.X B).hom ≫ B ◁ X.actRight
  have hl : p ≫ averageLeft (pairLeftFst U X) (pairLeftSnd U X) =
      (λ_ X.X).inv ≫ (η[A] ≫ Δ[A]) ▷ X.X ≫ (α_ A A X.X).hom ≫ A ◁ X.actLeft ≫ A ◁ p ≫
        pairLeftFst U X := by
    rw [← whiskerLeft_comp_assoc A X.actLeft]
    rw [← pairUnitElement_left_actLeft X]
    calc _ = 𝟙 _ ⊗≫ (𝟙_ E ◁ p ≫ (η[A] ≫ Δ[A]) ▷ (U.X ⊗ X.X)) ⊗≫ A ◁ pairLeftSnd U X ≫
          pairLeftFst U X := by unfold averageLeft; monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  have hr : p ≫ averageRight (pairRightFst U X) (pairRightSnd U X) =
      s ≫ ((λ_ B).inv ≫ η[A] ▷ B) ▷ X.X := by
    calc _ = 𝟙 _ ⊗≫ (p ▷ 𝟙_ E ≫ (U.X ⊗ X.X) ◁ (η[B] ≫ Δ[B])) ⊗≫
          pairRightFst U X ▷ B ⊗≫ pairRightSnd U X := by unfold averageRight; monoidal
      _ = 𝟙 _ ⊗≫ X.X ◁ (η[B] ≫ Δ[B]) ⊗≫ (p ▷ B ≫ pairRightFst U X) ▷ B ⊗≫
          pairRightSnd U X := by rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ X.X ◁ (η[B] ≫ Δ[B]) ⊗≫ (β_ X.X B).hom ▷ B ⊗≫
          (((λ_ B).inv ≫ η[A] ▷ B) ▷ (X.X ⊗ B) ≫ (A ⊗ B) ◁ X.actRight) := by
        rw [pairUnitElement_left_actRightFst]; unfold pairRightSnd; monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  have hs : s ≫ ε[B] ▷ X.X ≫ (λ_ X.X).hom = 𝟙 X.X := by
    calc _ = 𝟙 _ ⊗≫ X.X ◁ (η[B] ≫ Δ[B]) ⊗≫ (β_ X.X B).hom ▷ B ⊗≫
          (B ◁ X.actRight ≫ ε[B] ▷ X.X) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ X.X ◁ (η[B] ≫ Δ[B]) ⊗≫ ((β_ X.X B).hom ≫ ε[B] ▷ X.X) ▷ B ⊗≫
          X.actRight ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
      _ = (ρ_ X.X).inv ≫ X.X ◁ ((η[B] ≫ Δ[B]) ≫ ε[B] ▷ B ≫ (λ_ B).hom) ≫ X.actRight := by
        rw [← braiding_naturality_right, braiding_tensorUnit_right]; monoidal
      _ = _ := by rw [copairing_counit_left, bimod_actRight_one, Iso.inv_hom_id]
  have hone : A ◁ ((λ_ B).inv ≫ η[A] ▷ B) ≫ (α_ A A B).inv ≫ μ[A] ▷ B = 𝟙 (A ⊗ B) := by
    calc _ = ((ρ_ A).inv ≫ A ◁ η[A] ≫ μ[A]) ▷ B := by monoidal
      _ = _ := by rw [MonObj.mul_one, Iso.inv_hom_id, id_whiskerRight]
  calc _ = (p ≫ averageLeft (pairLeftFst U X) (pairLeftSnd U X)) ≫
        averageRight (pairRightFst U X) (pairRightSnd U X) ≫
          pairUnitCounit A B ▷ X.X ≫ (λ_ X.X).hom := by
        unfold pairProjector; simp only [p, U, Category.assoc]
    _ = (λ_ X.X).inv ≫ (η[A] ≫ Δ[A]) ▷ X.X ≫ (α_ A A X.X).hom ≫ A ◁ X.actLeft ≫
        A ◁ (p ≫ averageRight (pairRightFst U X) (pairRightSnd U X)) ≫ pairLeftFst U X ≫
          pairUnitCounit A B ▷ X.X ≫ (λ_ X.X).hom := by
      rw [hl]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [reassoc_of% (act_averageRight (pairLeftFst_pairRightFst U X)
        (pairLeftFst_pairRightSnd U X))]
    _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ▷ X.X ⊗≫ A ◁ X.actLeft ⊗≫ A ◁ s ⊗≫
        (A ◁ ((λ_ B).inv ≫ η[A] ▷ B) ≫ (α_ A A B).inv ≫ μ[A] ▷ B) ▷ X.X ⊗≫
          (ε[A] ⊗ₘ ε[B]) ▷ X.X ⊗≫ 𝟙 _ := by
      rw [hr]; unfold pairLeftFst pairUnitCounit; monoidal
    _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ▷ X.X ⊗≫ A ◁ X.actLeft ⊗≫
          A ◁ (s ≫ ε[B] ▷ X.X ≫ (λ_ X.X).hom) ⊗≫ ε[A] ▷ X.X ⊗≫ 𝟙 _ := by
      rw [hone, MonoidalCategory.tensorHom_def']; monoidal
    _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ▷ X.X ⊗≫ (A ◁ X.actLeft ≫ ε[A] ▷ X.X) ⊗≫ 𝟙 _ := by
      rw [hs]; monoidal
    _ = (λ_ X.X).inv ≫ ((η[A] ≫ Δ[A]) ≫ ε[A] ▷ A ≫ (λ_ A).hom) ▷ X.X ≫ X.actLeft := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [copairing_counit_left, bimod_one_actLeft, Iso.inv_hom_id]

/-- Inserting the units on the right, projecting and applying the counits is the identity. -/
theorem projector_pairUnitElement_counit :
    ((ρ_ X.X).inv ≫ X.X ◁ pairUnitElement A B) ≫ pairProjector X (pairUnit A B) ≫
      X.X ◁ pairUnitCounit A B ≫ (ρ_ X.X).hom = 𝟙 X.X := by
  let U := pairUnit A B
  let p := (ρ_ X.X).inv ≫ X.X ◁ pairUnitElement A B
  let j := (ρ_ A).inv ≫ A ◁ η[B]
  let s := (λ_ X.X).inv ≫ (η[A] ≫ Δ[A]) ▷ X.X ≫ (α_ A A X.X).hom ≫ A ◁ (β_ A X.X).hom ≫
    (α_ A X.X A).inv ≫ X.actLeft ▷ A
  have hl : p ≫ averageLeft (pairLeftFst X U) (pairLeftSnd X U) = s ≫ X.X ◁ j := by
    calc _ = 𝟙 _ ⊗≫ (𝟙_ E ◁ p ≫ (η[A] ≫ Δ[A]) ▷ (X.X ⊗ U.X)) ⊗≫
          A ◁ pairLeftSnd X U ⊗≫ pairLeftFst X U := by unfold averageLeft; monoidal
      _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ▷ X.X ⊗≫ A ◁ (A ◁ p ≫ pairLeftSnd X U) ⊗≫
          pairLeftFst X U := by rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ▷ X.X ⊗≫ A ◁ (β_ A X.X).hom ⊗≫
          ((A ⊗ X.X) ◁ j ≫ X.actLeft ▷ (A ⊗ B)) := by
        rw [pairUnitElement_right_actLeftSnd]; unfold pairLeftFst; monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  have hone : j ▷ B ≫ (α_ A B B).hom ≫ A ◁ μ[B] = 𝟙 (A ⊗ B) := by
    calc _ = A ◁ ((λ_ B).inv ≫ η[B] ▷ B ≫ μ[B]) := by monoidal
      _ = _ := by rw [MonObj.one_mul, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id]
  have hr : X.X ◁ j ≫ averageRight (pairRightFst X U) (pairRightSnd X U) ≫
      X.X ◁ pairUnitCounit A B ≫ (ρ_ X.X).hom = X.X ◁ ε[A] ≫ (ρ_ X.X).hom := by
    calc _ = 𝟙 _ ⊗≫ ((X.X ◁ j) ▷ 𝟙_ E ≫ (X.X ⊗ U.X) ◁ (η[B] ≫ Δ[B])) ⊗≫
          pairRightFst X U ▷ B ⊗≫ pairRightSnd X U ⊗≫
            X.X ◁ pairUnitCounit A B ⊗≫ 𝟙 _ := by unfold averageRight; monoidal
      _ = 𝟙 _ ⊗≫ (X.X ⊗ A) ◁ (η[B] ≫ Δ[B]) ⊗≫
          (X.X ◁ (j ▷ B ≫ (β_ U.X B).hom)) ▷ B ⊗≫ X.actRight ▷ U.X ▷ B ⊗≫
            pairRightSnd X U ⊗≫ X.X ◁ pairUnitCounit A B ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; unfold pairRightFst; monoidal
      _ = 𝟙 _ ⊗≫ (X.X ⊗ A) ◁ (η[B] ≫ Δ[B]) ⊗≫ (X.X ◁ (β_ A B).hom) ▷ B ⊗≫
          ((X.X ⊗ B) ◁ j ≫ X.actRight ▷ U.X) ▷ B ⊗≫
            pairRightSnd X U ⊗≫ X.X ◁ pairUnitCounit A B ⊗≫ 𝟙 _ := by
        rw [braiding_naturality_left]; monoidal
      _ = 𝟙 _ ⊗≫ (X.X ⊗ A) ◁ (η[B] ≫ Δ[B]) ⊗≫ (X.X ◁ (β_ A B).hom) ▷ B ⊗≫
          X.actRight ▷ A ▷ B ⊗≫ X.X ◁ (j ▷ B ≫ (α_ A B B).hom ≫ A ◁ μ[B]) ⊗≫
            X.X ◁ pairUnitCounit A B ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; unfold pairRightSnd; monoidal
      _ = 𝟙 _ ⊗≫ (X.X ⊗ A) ◁ (η[B] ≫ Δ[B]) ⊗≫ (X.X ◁ (β_ A B).hom) ▷ B ⊗≫
          (X.actRight ▷ (A ⊗ B) ≫ X.X ◁ (A ◁ ε[B])) ⊗≫ X.X ◁ ε[A] ⊗≫ 𝟙 _ := by
        rw [hone]; unfold pairUnitCounit; rw [MonoidalCategory.tensorHom_def']; monoidal
      _ = 𝟙 _ ⊗≫ (X.X ⊗ A) ◁ (η[B] ≫ Δ[B]) ⊗≫
          ((X.X ◁ (β_ A B).hom) ▷ B ≫ (X.X ⊗ (B ⊗ A)) ◁ ε[B]) ⊗≫
            (X.actRight ▷ A ≫ X.X ◁ ε[A]) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (X.X ⊗ A) ◁ ((η[B] ≫ Δ[B]) ≫ B ◁ ε[B] ≫ (ρ_ B).hom) ⊗≫
          X.X ◁ ((β_ A B).hom ≫ B ◁ ε[A]) ⊗≫ X.actRight ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, ← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ X.X ◁ (A ◁ η[B] ≫ ε[A] ▷ B) ⊗≫ X.actRight ⊗≫ 𝟙 _ := by
        rw [copairing_counit_right, ← braiding_naturality_left, braiding_tensorUnit_left]
        monoidal
      _ = 𝟙 _ ⊗≫ X.X ◁ ε[A] ⊗≫ (X.X ◁ η[B] ≫ X.actRight) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = _ := by rw [bimod_actRight_one]; monoidal
  calc _ = (p ≫ averageLeft (pairLeftFst X U) (pairLeftSnd X U)) ≫
        averageRight (pairRightFst X U) (pairRightSnd X U) ≫
          X.X ◁ pairUnitCounit A B ≫ (ρ_ X.X).hom := by
        unfold pairProjector; simp only [p, U, Category.assoc]
    _ = s ≫ X.X ◁ ε[A] ≫ (ρ_ X.X).hom := by rw [hl, Category.assoc, hr]
    _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ▷ X.X ⊗≫ A ◁ (β_ A X.X).hom ⊗≫
          (X.actLeft ▷ A ≫ X.X ◁ ε[A]) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ▷ X.X ⊗≫ A ◁ ((β_ A X.X).hom ≫ X.X ◁ ε[A]) ⊗≫
          X.actLeft ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = (λ_ X.X).inv ≫ ((η[A] ≫ Δ[A]) ≫ A ◁ ε[A] ≫ (ρ_ A).hom) ▷ X.X ≫ X.actLeft := by
      rw [← braiding_naturality_left, braiding_tensorUnit_left]; monoidal
    _ = _ := by rw [copairing_counit_right, bimod_one_actLeft, Iso.inv_hom_id]

end DefectTQFT.Walls
