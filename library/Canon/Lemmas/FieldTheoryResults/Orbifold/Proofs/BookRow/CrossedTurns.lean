/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.TurnedEnds
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DoubleDual
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.BendSlides
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Moves.ZeroOneOpposite
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Transpose

/-!
# Crossed turns in a ribbon category

A coupon turned about a crossing is a transpose between two braidings, and so are the crossed
cap and a turn to the left.

## Main results

* `FieldTheoryResults.Orbifold.crossTurnBack_eq_transpose`, `crossedCap_eq_transpose`,
  `leftTurn_eq_transpose`: the three forms.
* `FieldTheoryResults.Orbifold.saddleTurnBack_eq_crossedCap`: the saddle is the crossed cap.
* `FieldTheoryResults.Orbifold.crossedCap_flat`: a crossed turn is a crossed cap.
-/

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT
open DefectTQFT.SurgeryHQFT (cupPair capPair)
open TangleB.RibbonCat

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {T : C}

omit [RightRigidCategory C] in
/-- A cap slides under a strand beside it. -/
theorem evaluation_slide_back {A B U : C} (e : A ⊗ B ⟶ 𝟙_ C) :
    e ▷ U ≫ (λ_ U).hom = (α_ A B U).hom ≫ A ◁ (β_ B U).hom ≫ (α_ A U B).inv ≫
      (β_ A U).hom ▷ B ≫ (α_ U A B).hom ≫ U ◁ e ≫ (ρ_ U).hom := by
  have h := BraidedCategory.braiding_naturality_left_assoc e U (ρ_ U).hom
  rw [braiding_tensorUnit_left, braiding_tensor_left_hom] at h
  simpa using h

omit [RightRigidCategory C] in
/-- A cap slides over a strand beside it. -/
theorem evaluation_slide_over {A B U : C} (e : A ⊗ B ⟶ 𝟙_ C) :
    U ◁ e ≫ (ρ_ U).hom = (α_ U A B).inv ≫ (β_ U A).hom ▷ B ≫ (α_ A U B).hom ≫
      A ◁ (β_ U B).hom ≫ (α_ A B U).inv ≫ e ▷ U ≫ (λ_ U).hom := by
  have h := BraidedCategory.braiding_naturality_right_assoc U e (λ_ U).hom
  rw [braiding_tensorUnit_right, braiding_tensor_right_hom] at h
  simpa using h

omit [BraidedCategory C] in
/-- A turn to the right by the duality is the transpose. -/
theorem turnRight_eq_transpose {Q Q' : C} (f : Q ⊗ T ⟶ T ⊗ Q') :
    BookPicture.turnRight f (η_ T (Tᘁ : C)) (ε_ T (Tᘁ : C)) = transpose T (Tᘁ : C) f := by
  simp only [BookPicture.turnRight, transpose]
  monoidal

/-- One turn to the right is the transpose. -/
theorem rightTurn_eq_transpose (f : T ⊗ T ⟶ T ⊗ T) :
    rightTurn θ T f = transpose T (Tᘁ : C) f :=
  turnRight_eq_transpose f

/-- Half a turn is the transpose twice. -/
theorem halfTurn_eq_transpose (f : T ⊗ T ⟶ T ⊗ T) :
    halfTurn θ T f = transpose T (Tᘁ : C) (transpose T (Tᘁ : C) f) := by
  rw [halfTurn, rightTurn_eq_transpose]
  exact turnRight_eq_transpose (transpose T (Tᘁ : C) f)

/-- One turn to the left in the twisted duality. -/
theorem leftTurn_eq (hθ : TensorCat.IsRibbon θ) (f : T ⊗ T ⟶ T ⊗ T) :
    leftTurn θ T f = BookPicture.turnLeft f (TensorCat.coevaluationTwisted θ T)
      (evaluationTwisted θ T) := by
  rw [← twistedPairing_coevaluation hθ, ← twistedPairing_evaluation]
  rfl

/-- Half a turn is two turns to the left. -/
theorem transpose_transpose_eq_turnLeft (hθ : TensorCat.IsRibbon θ) (f : T ⊗ T ⟶ T ⊗ T) :
    transpose T (Tᘁ : C) (transpose T (Tᘁ : C) f) =
      BookPicture.turnLeft (BookPicture.turnLeft f (TensorCat.coevaluationTwisted θ T)
        (evaluationTwisted θ T)) (TensorCat.coevaluationTwisted θ T) (evaluationTwisted θ T) := by
  rw [← twistedPairing_coevaluation hθ, ← twistedPairing_evaluation]
  exact (halfTurn_eq_transpose (θ := θ) f).symm.trans (turnRight_turnRight hθ.1 f)

/-- A turn to the left in the twisted duality is bent at the bottom left. -/
theorem turnLeft_eq_bentLeftBottom (f : T ⊗ T ⟶ T ⊗ T) :
    BookPicture.turnLeft f (TensorCat.coevaluationTwisted θ T) (evaluationTwisted θ T) =
      bentLeftBottom θ f := by
  simp only [BookPicture.turnLeft, bentLeftBottom]
  monoidal

/-- A coupon turned twice to the right about a crossing, as one turn of a transpose. -/
theorem crossTurnBack_eq_turnRight (t : T ⊗ T ⟶ T ⊗ T) :
    crossTurnBack θ T t = BookPicture.turnRight
      (transpose T (Tᘁ : C) t ≫ (β_ (Tᘁ : C) T).inv) (η_ T (Tᘁ : C))
        (evaluationTwisted θ T) := by
  change BookPicture.turnRight (rightTurn θ T t ≫ (β_ (Tᘁ : C) T).inv) (η_ T (Tᘁ : C))
    (@ExactPairing.evaluation C _ _ (Tᘁ : C) T (TensorCat.twistedPairing θ T)) = _
  rw [rightTurn_eq_transpose, twistedPairing_evaluation]
  rfl

/-- The saddle with the negative crossing is the crossed cap. -/
theorem saddleTurnBack_eq_crossedCap (f : T ⊗ T ⟶ T ⊗ T) :
    saddleTurnBack θ T f = crossedCap θ f := by
  rw [← turnBefore_crossedCap f]
  rw [← twistedPairing_evaluation]
  change BookPicture.saddle f (β_ T (Tᘁ : C)).inv (η_ T (Tᘁ : C))
    (@ExactPairing.evaluation C _ _ (Tᘁ : C) T (TensorCat.twistedPairing θ T)) = _
  simp only [BookPicture.saddle]

/-- **A coupon turned twice to the right about a crossing** is a transpose between braidings. -/
theorem crossTurnBack_eq_transpose (t : T ⊗ T ⟶ T ⊗ T) :
    crossTurnBack θ T t = (β_ T (Tᘁ : C)).hom ≫
      transpose T (Tᘁ : C) ((β_ T T).hom ≫ T ◁ θ.hom.app T ≫ t) := by
  let T' : C := (Tᘁ : C)
  let e := ε_ T T'
  let f := transpose T T' t
  let th : T ⟶ T := θ.hom.app T
  have hct : crossTurnBack θ T t = BookPicture.turnRight (f ≫ (β_ T' T).inv) (η_ T T')
      (evaluationTwisted θ T) :=
    crossTurnBack_eq_turnRight t
  have hs : T ◁ (β_ T' T).inv ≫ (α_ T T' T).inv ≫ evaluationTwisted θ T ▷ T ≫ (λ_ T).hom =
      (α_ T T T').inv ≫ (β_ T T).hom ▷ T' ≫ (α_ T T T').hom ≫ T ◁ evaluationTwisted θ T ≫
        (ρ_ T).hom := by
    rw [evaluation_slide_back]; simp [T']
  rw [hct]
  refine transpose_hom_ext (X := T) (S := (Tᘁ : C)) ?_
  rw [comp_whiskerRight, Category.assoc, transpose_evaluation]
  calc
    _ = 𝟙 ((T ⊗ T') ⊗ T) ⊗≫ (T ⊗ T') ◁ η_ T T' ▷ T ⊗≫ T ◁ (f ≫ (β_ T' T).inv) ▷ (T' ⊗ T) ⊗≫
        (evaluationTwisted θ T ▷ (T ⊗ (T' ⊗ T)) ≫ 𝟙_ C ◁ (T ◁ e)) ⊗≫ 𝟙 _ := by
      simp only [BookPicture.turnRight, T', e]; monoidal
    _ = 𝟙 ((T ⊗ T') ⊗ T) ⊗≫ (T ⊗ T') ◁ η_ T T' ▷ T ⊗≫
        T ◁ ((f ≫ (β_ T' T).inv) ▷ (T' ⊗ T) ≫ (T' ⊗ T) ◁ e) ⊗≫
          evaluationTwisted θ T ▷ T ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 ((T ⊗ T') ⊗ T) ⊗≫ (T ⊗ T') ◁ (η_ T T' ▷ T ≫ (α_ T T' T).hom ≫ T ◁ e) ⊗≫
        T ◁ f ⊗≫ (T ◁ (β_ T' T).inv ≫ (α_ T T' T).inv ≫ evaluationTwisted θ T ▷ T ≫
          (λ_ T).hom) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 ((T ⊗ T') ⊗ T) ⊗≫ T ◁ f ⊗≫ (β_ T T).hom ▷ T' ⊗≫
        T ◁ evaluationTwisted θ T ⊗≫ 𝟙 _ := by
      rw [ExactPairing.evaluation_coevaluation, hs]
      monoidal
    _ = 𝟙 ((T ⊗ T') ⊗ T) ⊗≫ T ◁ f ⊗≫ ((β_ T T).hom ≫ T ◁ th) ▷ T' ⊗≫
        T ◁ ((β_ T T').hom ≫ e) ⊗≫ 𝟙 _ := by
      rw [show evaluationTwisted θ T = th ▷ T' ≫ (β_ T T').hom ≫ e from rfl]; monoidal
    _ = 𝟙 ((T ⊗ T') ⊗ T) ⊗≫ (T ◁ f ≫ th ▷ (T ⊗ T')) ⊗≫ (β_ T T).hom ▷ T' ⊗≫
        T ◁ (β_ T T').hom ⊗≫ T ◁ e ⊗≫ 𝟙 _ := by
      rw [← braiding_naturality_left]; monoidal
    _ = 𝟙 ((T ⊗ T') ⊗ T) ⊗≫ th ▷ (T' ⊗ T) ⊗≫ (T ◁ f ≫ (β_ T (T ⊗ T')).hom) ⊗≫
        T ◁ e ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, braiding_tensor_right_hom]; monoidal
    _ = 𝟙 ((T ⊗ T') ⊗ T) ⊗≫ th ▷ (T' ⊗ T) ⊗≫ (β_ T (T' ⊗ T)).hom ⊗≫
        (f ▷ T ≫ (α_ T T' T).hom ≫ T ◁ e) ⊗≫ 𝟙 _ := by
      rw [braiding_naturality_right]; monoidal
    _ = 𝟙 ((T ⊗ T') ⊗ T) ⊗≫ (th ▷ T' ≫ (β_ T T').hom) ▷ T ⊗≫ T' ◁ (β_ T T).hom ⊗≫
        T' ◁ t ⊗≫ e ▷ T ⊗≫ 𝟙 _ := by
      rw [transpose_evaluation, braiding_tensor_right_hom]; monoidal
    _ = 𝟙 ((T ⊗ T') ⊗ T) ⊗≫ (β_ T T').hom ▷ T ⊗≫ T' ◁ (th ▷ T ≫ (β_ T T).hom) ⊗≫
        T' ◁ t ⊗≫ e ▷ T ⊗≫ 𝟙 _ := by
      rw [braiding_naturality_left]; monoidal
    _ = _ := by rw [braiding_naturality_left]; simp only [th, e, T']; monoidal

/-- A pairing after a passage is one before it. -/
theorem braiding_pair_evaluation (g : T ⊗ T ⟶ T ⊗ T) :
    (β_ T (Tᘁ : C)).hom ▷ T ≫ (α_ (Tᘁ : C) T T).hom ≫ (Tᘁ : C) ◁ (g ≫ (β_ T T).hom) ≫
        (α_ (Tᘁ : C) T T).inv ≫ ε_ T (Tᘁ : C) ▷ T ≫ (λ_ T).hom =
      (α_ T (Tᘁ : C) T).hom ≫ T ◁ (β_ T (Tᘁ : C)).inv ≫ (α_ T T (Tᘁ : C)).inv ≫
        g ▷ (Tᘁ : C) ≫ (α_ T T (Tᘁ : C)).hom ≫
          T ◁ ((β_ T (Tᘁ : C)).hom ≫ ε_ T (Tᘁ : C)) ≫ (ρ_ T).hom := by
  let T' : C := (Tᘁ : C)
  let e := ε_ T T'
  have h₁ : T' ◁ (β_ T T).hom ≫ (α_ T' T T).inv ≫ e ▷ T ≫ (λ_ T).hom =
      (α_ T' T T).inv ≫ (β_ T T').inv ▷ T ≫ (α_ T T' T).hom ≫ T ◁ e ≫ (ρ_ T).hom := by
    rw [evaluation_slide_over e]; simp
  have h₂ : T' ◁ g ≫ (α_ T' T T).inv ≫ (β_ T T').inv ▷ T ≫ (α_ T T' T).hom =
      (α_ T' T T).inv ≫ (β_ T T').inv ▷ T ≫ (α_ T T' T).hom ≫ T ◁ (β_ T T').inv ≫
        (α_ T T T').inv ≫ g ▷ T' ≫ (α_ T T T').hom ≫ T ◁ (β_ T T').hom := by
    have h := BraidedCategory.braiding_inv_naturality_right T' g
    rw [braiding_tensor_left_inv] at h
    rw [← cancel_mono (T ◁ (β_ T T').inv ≫ (α_ T T T').inv)]
    simpa using h
  calc
    _ = 𝟙 _ ⊗≫ (β_ T T').hom ▷ T ⊗≫ T' ◁ g ⊗≫ (T' ◁ (β_ T T).hom ≫ (α_ T' T T).inv ≫ e ▷ T ≫
        (λ_ T).hom) ⊗≫ 𝟙 _ := by simp only [T', e]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ T T').hom ▷ T ⊗≫ (T' ◁ g ≫ (α_ T' T T).inv ≫ (β_ T T').inv ▷ T ≫
        (α_ T T' T).hom) ⊗≫ T ◁ e ⊗≫ 𝟙 _ := by
      rw [h₁]; monoidal
    _ = 𝟙 _ ⊗≫ ((β_ T T').hom ≫ (β_ T T').inv) ▷ T ⊗≫ T ◁ (β_ T T').inv ⊗≫ g ▷ T' ⊗≫
        T ◁ ((β_ T T').hom ≫ e) ⊗≫ 𝟙 _ := by
      rw [h₂]; monoidal
    _ = _ := by simp only [Iso.hom_inv_id, T', e]; monoidal

/-- **A crossed cap** is a transpose after a braiding. -/
theorem crossedCap_eq_transpose (f : T ⊗ T ⟶ T ⊗ T) :
    crossedCap θ f = (β_ T (Tᘁ : C)).hom ≫
      transpose T (Tᘁ : C) (f ≫ T ◁ θ.hom.app T ≫ (β_ T T).hom) := by
  let th : T ⟶ T := θ.hom.app T
  refine transpose_hom_ext (X := T) ?_
  rw [comp_whiskerRight, Category.assoc, transpose_evaluation]
  calc
    _ = (𝟙 ((T ⊗ (Tᘁ : C)) ⊗ T) ⊗≫ crossedCap θ f ▷ T ⊗≫ T ◁ ε_ T (Tᘁ : C) ⊗≫ 𝟙 T) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((α_ T (Tᘁ : C) T).hom ≫ T ◁ (β_ T (Tᘁ : C)).inv ≫ (α_ T T (Tᘁ : C)).inv ≫
        (f ≫ T ◁ th) ▷ (Tᘁ : C) ≫ (α_ T T (Tᘁ : C)).hom ≫
          T ◁ ((β_ T (Tᘁ : C)).hom ≫ ε_ T (Tᘁ : C)) ≫ (ρ_ T).hom) ⊗≫ 𝟙 _ := by
      rw [crossedCap_evaluation,
        show evaluationTwisted θ T = th ▷ (Tᘁ : C) ≫ (β_ T (Tᘁ : C)).hom ≫ ε_ T (Tᘁ : C) from rfl]
      monoidal
    _ = _ := by
      rw [← braiding_pair_evaluation (f ≫ T ◁ th)]; simp only [th, Category.assoc]; monoidal

/-- The twisted cup, an inverse crossing and the evaluation undo a twist. -/
theorem coevaluationTwisted_curl (hθ : TensorCat.IsRibbon θ) :
    (𝟙 T ⊗≫ TensorCat.coevaluationTwisted θ T ▷ T ⊗≫ (Tᘁ : C) ◁ (β_ T T).inv ⊗≫
      ε_ T (Tᘁ : C) ▷ T ⊗≫ 𝟙 T) = θ.inv.app T := by
  let T' : C := (Tᘁ : C)
  let e := ε_ T T'
  let th : T ⟶ T := θ.hom.app T
  let ti : T ⟶ T := θ.inv.app T
  have hth : ti ≫ th = 𝟙 T := θ.inv_hom_id_app T
  have hth' : th ≫ ti = 𝟙 T := θ.hom_inv_id_app T
  have hmate : η_ T T' ≫ T ◁ θ.hom.app T' = η_ T T' ≫ th ▷ T' := by
    have h := coevaluation_comp_rightAdjointMate (θ.hom.app T)
    rw [hθ.2 T] at h
    exact h
  have hsq : η_ T T' ≫ Pivotal.monodromy T T' ≫ (th ≫ th) ▷ T' = η_ T T' :=
    Pivotal.coevaluation_comp_monodromy_comp_sq T T' th (θ.hom.app T')
      (ModifiedTrace.coevaluation_comp_monodromy_comp_twist hθ.1 T) hmate
  have hk : TensorCat.coevaluationTwisted θ T ≫ (β_ T' T).hom = η_ T T' ≫ ti ▷ T' := by
    have e₁ : (η_ T T' ≫ ti ▷ T') ≫ th ▷ T' = η_ T T' := by
      rw [Category.assoc, ← comp_whiskerRight, hth]; simp [T']
    have e₂ : (TensorCat.coevaluationTwisted θ T ≫ (β_ T' T).hom) ≫ th ▷ T' = η_ T T' := by
      refine Eq.trans ?_ hsq
      simp only [TensorCat.coevaluationTwisted, Pivotal.monodromy, Category.assoc]
      rw [braiding_naturality_right_assoc, comp_whiskerRight]
    rw [← cancel_mono (θ.hom.app T ▷ T')]
    exact e₂.trans e₁.symm
  have h₁ : T' ◁ (β_ T T).inv ≫ (α_ T' T T).inv ≫ e ▷ T ≫ (λ_ T).hom =
      (α_ T' T T).inv ≫ (β_ T' T).hom ▷ T ≫ (α_ T T' T).hom ≫ T ◁ e ≫ (ρ_ T).hom := by
    rw [evaluation_slide_back e]; simp
  calc
    _ = 𝟙 _ ⊗≫ TensorCat.coevaluationTwisted θ T ▷ T ⊗≫
        (T' ◁ (β_ T T).inv ≫ (α_ T' T T).inv ≫ e ▷ T ≫ (λ_ T).hom) ⊗≫ 𝟙 _ := by
      simp only [T', e]; monoidal
    _ = 𝟙 _ ⊗≫ (TensorCat.coevaluationTwisted θ T ≫ (β_ T' T).hom) ▷ T ⊗≫ T ◁ e ⊗≫ 𝟙 _ := by
      rw [h₁]; monoidal
    _ = 𝟙 _ ⊗≫ η_ T T' ▷ T ⊗≫ (ti ▷ (T' ⊗ T) ≫ T ◁ e) ⊗≫ 𝟙 _ := by
      rw [hk]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ T T' ▷ T ≫ (α_ T T' T).hom ≫ T ◁ e) ⊗≫ ti ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation]; simp only [ti]; monoidal

/-- **A turn to the left** is a transpose between braidings, of the coupon carried round. -/
theorem leftTurn_eq_transpose (hθ : TensorCat.IsRibbon θ) (g : T ⊗ T ⟶ T ⊗ T) :
    leftTurn θ T g = (β_ T (Tᘁ : C)).hom ≫
      transpose T (Tᘁ : C)
        ((β_ T T).inv ≫ θ.inv.app T ▷ T ≫ g ≫ T ◁ θ.hom.app T ≫ (β_ T T).hom) ≫
      (β_ (Tᘁ : C) T).inv := by
  let T' : C := (Tᘁ : C)
  let e := ε_ T T'
  let cv := TensorCat.coevaluationTwisted θ T
  let ev := evaluationTwisted θ T
  let th : T ⟶ T := θ.hom.app T
  let ti : T ⟶ T := θ.inv.app T
  suffices h : BookPicture.turnLeft g cv ev ≫ (β_ T' T).hom = (β_ T T').hom ≫
      transpose T T' ((β_ T T).inv ≫ ti ▷ T ≫ g ≫ T ◁ th ≫ (β_ T T).hom) by
    rw [leftTurn_eq hθ]
    exact ((Iso.eq_comp_inv _).2 h).trans (Category.assoc _ _ _)
  refine transpose_hom_ext (X := T) ?_
  rw [comp_whiskerRight, Category.assoc, comp_whiskerRight, Category.assoc, transpose_evaluation]
  let G : T ⊗ (T ⊗ T') ⟶ T :=
    (α_ T T T').inv ≫ g ▷ T' ≫ (α_ T T T').hom ≫ T ◁ ev ≫ (ρ_ T).hom
  have h₁ : (β_ T' T).hom ▷ T ≫ (α_ T T' T).hom ≫ T ◁ e ≫ (ρ_ T).hom =
      (α_ T' T T).hom ≫ T' ◁ (β_ T T).inv ≫ (α_ T' T T).inv ≫ e ▷ T ≫ (λ_ T).hom := by
    rw [evaluation_slide_back e]; simp
  have hG : G ▷ T ≫ (β_ T T).inv = (β_ T (T ⊗ (T ⊗ T'))).inv ≫ T ◁ G :=
    BraidedCategory.braiding_inv_naturality_left G T
  calc
    _ = 𝟙 _ ⊗≫ BookPicture.turnLeft g cv ev ▷ T ⊗≫
        ((β_ T' T).hom ▷ T ≫ (α_ T T' T).hom ≫ T ◁ e ≫ (ρ_ T).hom) ⊗≫ 𝟙 _ := by
      simp only [cv, ev, T', e]; monoidal
    _ = 𝟙 _ ⊗≫ cv ▷ ((T ⊗ T') ⊗ T) ⊗≫ T' ◁ (G ▷ T ≫ (β_ T T).inv) ⊗≫ e ▷ T ⊗≫ 𝟙 _ := by
      rw [h₁]; simp only [BookPicture.turnLeft, G]; monoidal
    _ = 𝟙 _ ⊗≫ (cv ▷ ((T ⊗ T') ⊗ T) ≫ (T' ⊗ T) ◁ (β_ T (T ⊗ T')).inv) ⊗≫
        T' ◁ (β_ T T).inv ▷ (T ⊗ T') ⊗≫ ((T' ⊗ T) ◁ G ≫ e ▷ T) ⊗≫ 𝟙 _ := by
      rw [hG, BraidedCategory.braiding_tensor_right_inv]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ T (T ⊗ T')).inv ⊗≫
        (𝟙 T ⊗≫ cv ▷ T ⊗≫ T' ◁ (β_ T T).inv ⊗≫ e ▷ T ⊗≫ 𝟙 T) ▷ (T ⊗ T') ⊗≫ G ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, whisker_exchange (f := e)]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (β_ T T').inv ⊗≫ ((β_ T T).inv ≫ ti ▷ T ≫ g ≫ T ◁ th) ▷ T' ⊗≫
        T ◁ ((β_ T T').hom ≫ e) ⊗≫ 𝟙 _ := by
      rw [coevaluationTwisted_curl hθ, BraidedCategory.braiding_tensor_right_inv]
      simp only [G, show ev = th ▷ T' ≫ (β_ T T').hom ≫ e from rfl, ti]
      monoidal
    _ = 𝟙 _ ⊗≫ ((α_ T T' T).hom ≫ T ◁ (β_ T T').inv ≫ (α_ T T T').inv ≫
        ((β_ T T).inv ≫ ti ▷ T ≫ g ≫ T ◁ th) ▷ T' ≫ (α_ T T T').hom ≫
          T ◁ ((β_ T T').hom ≫ e) ≫ (ρ_ T).hom) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [← braiding_pair_evaluation]; simp only [th, ti, T', Category.assoc]; monoidal

omit [RightRigidCategory C] in
/-- A coupon carried round either way is the same. -/
theorem flat_eq (hθ : TensorCat.IsTwist θ) (g : T ⊗ T ⟶ T ⊗ T) :
    (β_ T T).inv ≫ θ.inv.app T ▷ T ≫ g ≫ T ◁ θ.hom.app T ≫ (β_ T T).hom =
      (β_ T T).hom ≫ T ◁ θ.hom.app T ≫ g ≫ θ.inv.app T ▷ T ≫ (β_ T T).inv := by
  let th : T ⟶ T := θ.hom.app T
  let ti : T ⟶ T := θ.inv.app T
  let b := (β_ T T).hom
  have hn : (b ≫ b ≫ (th ⊗ₘ th)) ≫ g = g ≫ b ≫ b ≫ (th ⊗ₘ th) := by
    have h : g ≫ θ.hom.app (T ⊗ T) = θ.hom.app (T ⊗ T) ≫ g := θ.hom.naturality g
    rw [hθ T T] at h
    exact h.symm
  have hr : T ◁ th ≫ b ≫ b = b ≫ b ≫ T ◁ th := by
    rw [braiding_naturality_right_assoc, braiding_naturality_left]
  have hl : th ▷ T ≫ b ≫ b = b ≫ b ≫ th ▷ T := by
    rw [braiding_naturality_left_assoc, braiding_naturality_right]
  have hmid : g ≫ T ◁ th ≫ b ≫ b ≫ th ▷ T = th ▷ T ≫ b ≫ b ≫ T ◁ th ≫ g := by
    rw [reassoc_of% hr, reassoc_of% hl, whisker_exchange, ← MonoidalCategory.tensorHom_def,
      ← MonoidalCategory.tensorHom_def_assoc]
    simpa using hn.symm
  have hti : ti ≫ th = 𝟙 T := θ.inv_hom_id_app T
  have hth : th ≫ ti = 𝟙 T := θ.hom_inv_id_app T
  calc
    _ = (β_ T T).inv ≫ ti ▷ T ≫ (g ≫ T ◁ th ≫ b ≫ b ≫ th ▷ T) ≫ ti ▷ T ≫ (β_ T T).inv := by
      simp only [Category.assoc, ← comp_whiskerRight_assoc, hth]; simp [th, ti, b]
    _ = _ := by
      rw [hmid]
      simp only [Category.assoc, ← comp_whiskerRight_assoc, hti]; simp [th, ti, b]

/-- **A coupon turned about a crossing is the crossed cap of the coupon carried round.** -/
theorem crossedCap_flat (hθ : TensorCat.IsRibbon θ) (g : T ⊗ T ⟶ T ⊗ T) :
    crossedCap θ ((β_ T T).inv ≫ θ.inv.app T ▷ T ≫ g ≫ T ◁ θ.hom.app T ≫ (β_ T T).hom) =
      crossTurnBack θ T g := by
  rw [flat_eq hθ.1, crossedCap_eq_transpose, crossTurnBack_eq_transpose]
  have h : θ.inv.app T ▷ T ≫ (β_ T T).inv ≫ T ◁ θ.hom.app T ≫ (β_ T T).hom = 𝟙 (T ⊗ T) := by
    rw [show T ◁ θ.hom.app T ≫ (β_ T T).hom = (β_ T T).hom ≫ θ.hom.app T ▷ T from
      braiding_naturality_right T _]
    simp
  simp only [Category.assoc]
  erw [h]
  simp

/-- A transpose and a crossing, turned to the left, are a crossed cap. -/
theorem turnLeft_transpose_crossing (f : T ⊗ T ⟶ T ⊗ T) :
    BookPicture.turnLeft (transpose T (Tᘁ : C) f ≫ (β_ (Tᘁ : C) T).inv) (η_ T (Tᘁ : C))
      (evaluationTwisted θ T) = crossedCap θ f := by
  let T' : C := (Tᘁ : C)
  let e := ε_ T T'
  let ev := evaluationTwisted θ T
  calc
    _ = 𝟙 _ ⊗≫ (η_ T T' ▷ (T ⊗ (𝟙_ C ⊗ T')) ≫ (T ⊗ T') ◁ (T ◁ η_ T T' ▷ T')) ⊗≫
        (T ⊗ T') ◁ f ▷ (T' ⊗ T') ⊗≫ T ◁ e ▷ ((T ⊗ T') ⊗ T') ⊗≫
        T ◁ (β_ T' T).inv ▷ T' ⊗≫ (T ⊗ T') ◁ ev ⊗≫ 𝟙 _ := by
      simp only [BookPicture.turnLeft, transpose, T', e, ev]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ▷ T' ⊗≫
        (η_ T T' ▷ ((T ⊗ T) ⊗ (T' ⊗ T')) ≫ (T ⊗ T') ◁ f ▷ (T' ⊗ T')) ⊗≫
        T ◁ e ▷ ((T ⊗ T') ⊗ T') ⊗≫ T ◁ (β_ T' T).inv ▷ T' ⊗≫ (T ⊗ T') ◁ ev ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ▷ T' ⊗≫ f ▷ (T' ⊗ T') ⊗≫
        (η_ T T' ▷ T ≫ (α_ T T' T).hom ≫ T ◁ e) ▷ (T ⊗ (T' ⊗ T')) ⊗≫
        T ◁ (β_ T' T).inv ▷ T' ⊗≫ (T ⊗ T') ◁ ev ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation]; simp only [crossedCap, T', ev]; monoidal

/-- A crossed cup turned to the right is a transpose and a braiding. -/
theorem turnRight_crossedCup (hθ : TensorCat.IsRibbon θ) (f : T ⊗ T ⟶ T ⊗ T) :
    BookPicture.turnRight (crossedCup θ f) (TensorCat.coevaluationTwisted θ T)
      (ε_ T (Tᘁ : C)) = transpose T (Tᘁ : C) f ≫ (β_ T (Tᘁ : C)).hom := by
  let T' : C := (Tᘁ : C)
  let e := ε_ T T'
  calc
    _ = 𝟙 _ ⊗≫ T' ◁ ((ρ_ T).inv ≫ T ◁ TensorCat.coevaluationTwisted θ T ≫ (α_ T T' T).inv ≫
        crossedCup θ f ▷ T ≫ (α_ T T' T).hom) ⊗≫ e ▷ (T' ⊗ T) ⊗≫ 𝟙 _ := by
      simp only [BookPicture.turnRight, T', e]; monoidal
    _ = 𝟙 _ ⊗≫ T' ◁ T ◁ η_ T T' ⊗≫ T' ◁ f ▷ T' ⊗≫
        ((T' ⊗ T) ◁ (β_ T T').hom ≫ e ▷ (T' ⊗ T)) ⊗≫ 𝟙 _ := by
      rw [coevaluation_crossedCup hθ]; monoidal
    _ = _ := by rw [whisker_exchange]; simp only [transpose, T', e]; monoidal

omit [BraidedCategory C] [RightRigidCategory C] in
/-- A turn to the left undoes a turn to the right. -/
theorem turnLeft_turnRight {a b b' c c' d : C} (t : a ⊗ b ⟶ c ⊗ d) (cv : 𝟙_ C ⟶ b ⊗ b')
    (ev : c' ⊗ c ⟶ 𝟙_ C) (cv₁ : 𝟙_ C ⟶ c ⊗ c') (ev₁ : b' ⊗ b ⟶ 𝟙_ C)
    (hc : cv₁ ▷ c ≫ (α_ c c' c).hom ≫ c ◁ ev = (λ_ c).hom ≫ (ρ_ c).inv)
    (hb : cv ▷ b ≫ (α_ b b' b).hom ≫ b ◁ ev₁ = (λ_ b).hom ≫ (ρ_ b).inv) :
    BookPicture.turnLeft (BookPicture.turnRight t cv ev) cv₁ ev₁ = t := by
  calc
    _ = 𝟙 _ ⊗≫ (cv₁ ▷ (a ⊗ (𝟙_ C ⊗ b)) ≫ (c ⊗ c') ◁ (a ◁ cv ▷ b)) ⊗≫ (c ⊗ c') ◁ t ▷ (b' ⊗ b) ⊗≫
        c ◁ (ev ▷ (d ⊗ (b' ⊗ b)) ≫ 𝟙_ C ◁ (d ◁ ev₁)) ⊗≫ 𝟙 _ := by
      simp only [BookPicture.turnLeft, BookPicture.turnRight]; monoidal
    _ = 𝟙 _ ⊗≫ a ◁ cv ▷ b ⊗≫ (cv₁ ▷ ((a ⊗ b) ⊗ (b' ⊗ b)) ≫ (c ⊗ c') ◁ t ▷ (b' ⊗ b)) ⊗≫
        (c ⊗ c' ⊗ c ⊗ d) ◁ ev₁ ⊗≫ c ◁ ev ▷ d ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, ← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ a ◁ cv ▷ b ⊗≫ t ▷ (b' ⊗ b) ⊗≫
        (cv₁ ▷ ((c ⊗ d) ⊗ (b' ⊗ b)) ≫ (c ⊗ c') ◁ ((c ⊗ d) ◁ ev₁)) ⊗≫ c ◁ ev ▷ d ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ a ◁ cv ▷ b ⊗≫ (t ▷ (b' ⊗ b) ≫ (c ⊗ d) ◁ ev₁) ⊗≫
        (cv₁ ▷ c ≫ (α_ c c' c).hom ≫ c ◁ ev) ▷ d ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ a ◁ (cv ▷ b ≫ (α_ b b' b).hom ≫ b ◁ ev₁) ⊗≫ t ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, hc]; monoidal
    _ = _ := by rw [hb]; monoidal

omit [BraidedCategory C] [RightRigidCategory C] in
/-- A turn to the right undoes a turn to the left. -/
theorem turnRight_turnLeft {a a' b c d d' : C} (t : a ⊗ b ⟶ c ⊗ d) (cv : 𝟙_ C ⟶ a' ⊗ a)
    (ev : d ⊗ d' ⟶ 𝟙_ C) (cv₁ : 𝟙_ C ⟶ d' ⊗ d) (ev₁ : a ⊗ a' ⟶ 𝟙_ C)
    (ha : a ◁ cv ≫ (α_ a a' a).inv ≫ ev₁ ▷ a = (ρ_ a).hom ≫ (λ_ a).inv)
    (hd : d ◁ cv₁ ≫ (α_ d d' d).inv ≫ ev ▷ d = (ρ_ d).hom ≫ (λ_ d).inv) :
    BookPicture.turnRight (BookPicture.turnLeft t cv ev) cv₁ ev₁ = t := by
  calc
    _ = 𝟙 _ ⊗≫ ((a ⊗ (𝟙_ C ⊗ b)) ◁ cv₁ ≫ (a ◁ cv ▷ b) ▷ (d' ⊗ d)) ⊗≫
        (a ⊗ a') ◁ (t ▷ (d' ⊗ d)) ⊗≫
        ((a ⊗ a') ◁ (c ◁ ev ▷ d) ≫ ev₁ ▷ (c ⊗ (𝟙_ C ⊗ d))) ⊗≫ 𝟙 _ := by
      simp only [BookPicture.turnLeft, BookPicture.turnRight]; monoidal
    _ = 𝟙 _ ⊗≫ (a ◁ cv ▷ b) ⊗≫ (a ⊗ a' ⊗ a ⊗ b) ◁ cv₁ ⊗≫
        ((a ⊗ a') ◁ (t ▷ (d' ⊗ d)) ≫ ev₁ ▷ ((c ⊗ d) ⊗ (d' ⊗ d))) ⊗≫ c ◁ ev ▷ d ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, whisker_exchange (f := ev₁)]; monoidal
    _ = 𝟙 _ ⊗≫ (a ◁ cv ▷ b) ⊗≫ ((a ⊗ a') ◁ ((a ⊗ b) ◁ cv₁) ≫ ev₁ ▷ ((a ⊗ b) ⊗ (d' ⊗ d))) ⊗≫
        t ▷ (d' ⊗ d) ⊗≫ c ◁ ev ▷ d ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (a ◁ cv ≫ (α_ a a' a).inv ≫ ev₁ ▷ a) ▷ b ⊗≫
        ((a ⊗ b) ◁ cv₁ ≫ t ▷ (d' ⊗ d)) ⊗≫ c ◁ ev ▷ d ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ t ⊗≫ c ◁ (d ◁ cv₁ ≫ (α_ d d' d).inv ≫ ev ▷ d) ⊗≫ 𝟙 _ := by
      rw [ha, whisker_exchange]; monoidal
    _ = _ := by rw [hd]; monoidal

end FieldTheoryResults.Orbifold

end
