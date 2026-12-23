/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.CrossedAbsorption
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.GapFlip

/-!
# Each flip of a negative letter undone by the flip of the positive one

The flips in the picture of a letter with the left slit below are turned as those of the other
letter, with the opposite signs.  A flip of the first before the one of the second at its place is
the contraction of the two lines at the new diagonal, with no weight.

## Main results

* `FieldTheoryResults.Orbifold.crossTurn_crossTurnBack`, `saddleTurn_saddleTurnBack`: the crossed flips.
* `FieldTheoryResults.Orbifold.rightTurn_sideVertex_comp`, `halfTurn_vertex_comp`: two kinds of turned
  flips; for the other kinds see `gapFlip_comp`, `gapFlipBar_comp` and `vertex_vertexBar`.
-/

open CategoryTheory MonoidalCategory BraidedCategory MonObj ComonObj
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum Pivotal
open TangleB.RibbonCat

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

section Saddles

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A saddle turned to the left is the coupon turned to the left after the crossing. -/
theorem turnLeft_saddle {a a' b b' c d d' : C} (t : a ⊗ b ⟶ c ⊗ d) (σ : d' ⊗ b ⟶ b ⊗ d')
    (cv : 𝟙_ C ⟶ b ⊗ b') (ev : d ⊗ d' ⟶ 𝟙_ C) (cv₁ : 𝟙_ C ⟶ a' ⊗ a) (ev₁ : b' ⊗ b ⟶ 𝟙_ C)
    (z : cv ▷ b ≫ (α_ b b' b).hom ≫ b ◁ ev₁ = (λ_ b).hom ≫ (ρ_ b).inv) :
    BookPicture.turnLeft (BookPicture.saddle t σ cv ev) cv₁ ev₁ =
      σ ≫ BookPicture.turnLeft t cv₁ ev := by
  calc
    _ = 𝟙 _ ⊗≫ cv₁ ▷ (d' ⊗ b) ⊗≫ (a' ⊗ a ⊗ d') ◁ cv ▷ b ⊗≫ a' ◁ a ◁ σ ▷ (b' ⊗ b) ⊗≫
        (a' ◁ t ▷ d') ▷ (b' ⊗ b) ⊗≫
        (((a' ⊗ c) ◁ ev) ▷ (b' ⊗ b) ≫ ((a' ⊗ c) ⊗ 𝟙_ C) ◁ ev₁) ⊗≫ 𝟙 _ := by
      simp only [BookPicture.turnLeft, BookPicture.saddle]; monoidal
    _ = 𝟙 _ ⊗≫ cv₁ ▷ (d' ⊗ b) ⊗≫ (a' ⊗ a ⊗ d') ◁ cv ▷ b ⊗≫ a' ◁ a ◁ σ ▷ (b' ⊗ b) ⊗≫
        ((a' ◁ t ▷ d') ▷ (b' ⊗ b) ≫ (a' ⊗ (c ⊗ d) ⊗ d') ◁ ev₁) ⊗≫ (a' ⊗ c) ◁ ev ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ cv₁ ▷ (d' ⊗ b) ⊗≫ (a' ⊗ a ⊗ d') ◁ cv ▷ b ⊗≫
        ((a' ◁ a ◁ σ) ▷ (b' ⊗ b) ≫ (a' ⊗ a ⊗ b ⊗ d') ◁ ev₁) ⊗≫ a' ◁ t ▷ d' ⊗≫
        (a' ⊗ c) ◁ ev ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ cv₁ ▷ (d' ⊗ b) ⊗≫
        (a' ⊗ a ⊗ d') ◁ (cv ▷ b ≫ (α_ b b' b).hom ≫ b ◁ ev₁) ⊗≫ a' ◁ a ◁ σ ⊗≫
        a' ◁ t ▷ d' ⊗≫ (a' ⊗ c) ◁ ev ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (cv₁ ▷ (d' ⊗ b) ≫ (a' ⊗ a) ◁ σ) ⊗≫ a' ◁ t ▷ d' ⊗≫ (a' ⊗ c) ◁ ev ⊗≫ 𝟙 _ := by
      rw [z]; monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [BookPicture.turnLeft]; monoidal

end Saddles

section Turns

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {T : C}

/-- The saddle with the positive crossing is the crossed cup. -/
theorem saddleTurn_eq_crossedCup (f : T ⊗ T ⟶ T ⊗ T) :
    saddleTurn θ T f = crossedCup θ f := by
  rw [← turnBefore_crossedCup f]
  rw [← twistedPairing_evaluation]
  change BookPicture.saddle f (β_ (Tᘁ : C) T).hom (η_ T (Tᘁ : C))
    (@ExactPairing.evaluation C _ _ (Tᘁ : C) T (TensorCat.twistedPairing θ T)) = _
  simp only [BookPicture.saddle]

variable (θ) in
/-- Two turns to the left of a coupon of a line and its dual. -/
def mixedHalfTurn (f : T ⊗ (Tᘁ : C) ⟶ T ⊗ (Tᘁ : C)) : T ⊗ (Tᘁ : C) ⟶ T ⊗ (Tᘁ : C) :=
  BookPicture.turnLeft
    (BookPicture.turnLeft f (TensorCat.coevaluationTwisted θ T) (ε_ T (Tᘁ : C)))
    (η_ T (Tᘁ : C)) (evaluationTwisted θ T)

/-- **Two turns to the left about a crossing** turn the saddle with that crossing half round. -/
theorem crossTurn_eq_mixedHalfTurn (hθ : TensorCat.IsRibbon θ) (t : T ⊗ T ⟶ T ⊗ T) :
    crossTurn θ T t = mixedHalfTurn θ (crossedCup θ t) := by
  rw [mixedHalfTurn, ← saddleTurn_eq_crossedCup]
  change BookPicture.turnLeft ((β_ (Tᘁ : C) T).hom ≫ leftTurn θ T t) (η_ T (Tᘁ : C))
    (@ExactPairing.evaluation C _ _ (Tᘁ : C) T (TensorCat.twistedPairing θ T)) = _
  rw [twistedPairing_evaluation, leftTurn_eq hθ]
  congr 1
  rw [← twistedPairing_evaluation]
  exact (turnLeft_saddle t _ _ _ _ _ (ExactPairing.evaluation_coevaluation _ _)).symm

/-- **Two turns to the right about a crossing** turn the saddle with that crossing half round. -/
theorem crossTurnBack_eq_mixedHalfTurn (hθ : TensorCat.IsRibbon θ) (t : T ⊗ T ⟶ T ⊗ T) :
    crossTurnBack θ T t = mixedHalfTurn θ (crossedCap θ t) := by
  rw [← crossedCap_flat hθ, ← turnLeft_transpose_crossing, mixedHalfTurn,
    ← saddleTurnBack_eq_crossedCap]
  congr 1
  refine Eq.trans ?_ (turnLeft_saddle t _ _ _ _ _
    (ExactPairing.evaluation_coevaluation _ _)).symm
  change _ = (β_ T (Tᘁ : C)).inv ≫ BookPicture.turnLeft t (TensorCat.coevaluationTwisted θ T)
    (@ExactPairing.evaluation C _ _ (Tᘁ : C) T (TensorCat.twistedPairing θ T))
  rw [twistedPairing_evaluation, ← leftTurn_eq hθ, leftTurn_eq_transpose hθ,
    Iso.inv_hom_id_assoc]

/-- Two turns to the right of a coupon of a line and its dual are its mate. -/
theorem turnRight_turnRight_eq_rightMate (hθ : TensorCat.IsRibbon θ)
    (f : T ⊗ (Tᘁ : C) ⟶ T ⊗ (Tᘁ : C)) :
    letI := TensorCat.twistedPairing θ T
    BookPicture.turnRight
        (BookPicture.turnRight f (TensorCat.coevaluationTwisted θ T) (ε_ T (Tᘁ : C)))
        (η_ T (Tᘁ : C)) (evaluationTwisted θ T) =
      rightMate (T ⊗ (Tᘁ : C)) (T ⊗ (Tᘁ : C)) (T ⊗ (Tᘁ : C)) (T ⊗ (Tᘁ : C)) f := by
  let := TensorCat.twistedPairing θ T
  rw [← twistedPairing_coevaluation hθ, ← twistedPairing_evaluation]
  simp only [BookPicture.turnRight, rightMate, ExactPairing.tensor_coevaluation,
    ExactPairing.tensor_evaluation]
  monoidal

/-- Two turns to the right undo two turns to the left. -/
theorem rightMate_mixedHalfTurn (hθ : TensorCat.IsRibbon θ)
    (f : T ⊗ (Tᘁ : C) ⟶ T ⊗ (Tᘁ : C)) :
    letI := TensorCat.twistedPairing θ T
    rightMate (T ⊗ (Tᘁ : C)) (T ⊗ (Tᘁ : C)) (T ⊗ (Tᘁ : C)) (T ⊗ (Tᘁ : C))
      (mixedHalfTurn θ f) = f := by
  rw [← turnRight_turnRight_eq_rightMate hθ, mixedHalfTurn,
    turnRight_turnLeft _ _ _ _ _ (ExactPairing.coevaluation_evaluation _ _) (twisted_zigzag hθ T)]
  exact turnRight_turnLeft _ _ _ _ _ (twisted_zigzag hθ T)
    (ExactPairing.coevaluation_evaluation _ _)

/-- Two turns to the left undo two turns to the right. -/
theorem mixedHalfTurn_rightMate (hθ : TensorCat.IsRibbon θ)
    (f : T ⊗ (Tᘁ : C) ⟶ T ⊗ (Tᘁ : C)) :
    letI := TensorCat.twistedPairing θ T
    mixedHalfTurn θ
      (rightMate (T ⊗ (Tᘁ : C)) (T ⊗ (Tᘁ : C)) (T ⊗ (Tᘁ : C)) (T ⊗ (Tᘁ : C)) f) = f := by
  rw [← turnRight_turnRight_eq_rightMate hθ, mixedHalfTurn,
    turnLeft_turnRight _ _ _ _ _ (twisted_zigzag' hθ T) (ExactPairing.evaluation_coevaluation _ _)]
  exact turnLeft_turnRight _ _ _ _ _ (ExactPairing.evaluation_coevaluation _ _)
    (twisted_zigzag' hθ T)

/-- Half turns of a line and its dual compose in the other order. -/
theorem mixedHalfTurn_comp (hθ : TensorCat.IsRibbon θ)
    (f g : T ⊗ (Tᘁ : C) ⟶ T ⊗ (Tᘁ : C)) :
    mixedHalfTurn θ (f ≫ g) = mixedHalfTurn θ g ≫ mixedHalfTurn θ f := by
  let := TensorCat.twistedPairing θ T
  conv_rhs => rw [← mixedHalfTurn_rightMate hθ (mixedHalfTurn θ g ≫ mixedHalfTurn θ f)]
  rw [CenterInduction.rightMate_comp (X := T ⊗ (Tᘁ : C)) (X' := T ⊗ (Tᘁ : C))
    (Y := T ⊗ (Tᘁ : C)) (Y' := T ⊗ (Tᘁ : C)) (Z := T ⊗ (Tᘁ : C)) (Z' := T ⊗ (Tᘁ : C)),
    rightMate_mixedHalfTurn hθ, rightMate_mixedHalfTurn hθ]

end Turns

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The crossed coupons and their inverses, saddle after saddle, leave the contraction. -/
theorem crossedCap_crossedCup :
    crossedCap θ (crossVertex D) ≫ crossedCup θ (crossVertexBar D) =
      contraction (D.actAt 0) (dualActRight θ (D.actAt 0)) := by
  let s₀ := (D.sheetWeight 0).hom
  let si₀ := (D.sheetWeight 0).inv
  let s₁ := (D.sheetWeight 1).hom
  let K := contraction (D.actAt 0) (dualActRight θ (D.actAt 0))
  have law : crossedCap θ D.alpha ≫ (s₁ ≫ s₁) ▷ (D.Tᘁ : C) ≫ crossedCup θ D.alphaBar =
      (si₀ ≫ si₀) ▷ (D.Tᘁ : C) ≫ K := D.crossed_alpha_alphaBar
  have hK : s₀ ▷ (D.Tᘁ : C) ≫ K = K ≫ s₀ ▷ (D.Tᘁ : C) :=
    whiskerRight_comp_contraction D (D.actAt_sheetWeight 0 0)
  calc
    _ = s₀ ▷ (D.Tᘁ : C) ≫ (crossedCap θ D.alpha ≫ (s₁ ≫ s₁) ▷ (D.Tᘁ : C) ≫
        crossedCup θ D.alphaBar) ≫ s₀ ▷ (D.Tᘁ : C) := by
      simp only [crossVertex, crossVertexBar, crossedCap_pre_fst, crossedCap_post_fst,
        crossedCup_pre_fst, crossedCup_post_fst, comp_whiskerRight, Category.assoc, s₀, s₁]
    _ = (s₀ ≫ (si₀ ≫ si₀) ≫ s₀) ▷ (D.Tᘁ : C) ≫ K := by
      rw [law, Category.assoc, ← hK]
      simp only [comp_whiskerRight, Category.assoc]
    _ = K := by simp [s₀, si₀]

/-- **The saddle of a letter undone.** -/
theorem saddleTurn_saddleTurnBack :
    saddleTurn θ D.T (crossVertexBar D) ≫ saddleTurnBack θ D.T (crossVertex D) =
      contraction (D.actAt 1) (dualActRight θ (D.actAt 1)) := by
  let s₁ := (D.sheetWeight 1).hom
  let si₁ := (D.sheetWeight 1).inv
  let s₀ := (D.sheetWeight 0).hom
  let K := contraction (D.actAt 1) (dualActRight θ (D.actAt 1))
  have law : crossedCup θ D.alphaBar ≫ (s₀ ≫ s₀) ▷ (D.Tᘁ : C) ≫ crossedCap θ D.alpha =
      (si₁ ≫ si₁) ▷ (D.Tᘁ : C) ≫ K := D.crossed_alphaBar_alpha
  have hK : s₁ ▷ (D.Tᘁ : C) ≫ K = K ≫ s₁ ▷ (D.Tᘁ : C) :=
    whiskerRight_comp_contraction D (D.actAt_sheetWeight 1 1)
  refine (congrArg₂ (· ≫ ·) (saddleTurn_eq_crossedCup _) (saddleTurnBack_eq_crossedCap _)).trans ?_
  change crossedCup θ (crossVertexBar D) ≫ crossedCap θ (crossVertex D) = K
  calc
    _ = s₁ ▷ (D.Tᘁ : C) ≫ (crossedCup θ D.alphaBar ≫ (s₀ ≫ s₀) ▷ (D.Tᘁ : C) ≫
        crossedCap θ D.alpha) ≫ s₁ ▷ (D.Tᘁ : C) := by
      simp only [crossVertex, crossVertexBar, crossedCap_pre_fst, crossedCap_post_fst,
        crossedCup_pre_fst, crossedCup_post_fst, comp_whiskerRight, Category.assoc, s₀, s₁]
    _ = (s₁ ≫ (si₁ ≫ si₁) ≫ s₁) ▷ (D.Tᘁ : C) ≫ K := by
      rw [law, Category.assoc, ← hK]
      simp only [comp_whiskerRight, Category.assoc]
    _ = K := by simp [s₁, si₁]

attribute [local instance] linePairing

/-- A contraction of a line and its dual turned half round is itself. -/
theorem rightMate_contraction_line (j : Fin 2) :
    rightMate (D.T ⊗ (D.Tᘁ : C)) (D.T ⊗ (D.Tᘁ : C)) (D.T ⊗ (D.Tᘁ : C)) (D.T ⊗ (D.Tᘁ : C))
        (contraction (D.actAt j) (dualActRight θ (D.actAt j))) =
      contraction (D.actAt j) (dualActRight θ (D.actAt j)) := by
  refine rightMate_contraction (D.actAt j) ?_ ?_
  · rw [linePairing_evaluation, dualActRight_evaluationTwisted D.isRibbon]
    simp
  · rw [← bendOutput_coRight D.isRibbon D.symmetric, bendOutput_evaluation]

/-- **The crossed flip of a letter undone.** -/
theorem crossTurn_crossTurnBack :
    crossTurn θ D.T (crossVertexBar D) ≫ crossTurnBack θ D.T (crossVertex D) =
      contraction (D.actAt 0) (dualActRight θ (D.actAt 0)) := by
  refine (congrArg₂ (· ≫ ·) (crossTurn_eq_mixedHalfTurn D.isRibbon _)
    (crossTurnBack_eq_mixedHalfTurn D.isRibbon _)).trans ?_
  refine (mixedHalfTurn_comp D.isRibbon _ _).symm.trans ?_
  rw [crossedCap_crossedCup]
  conv_lhs => rw [← rightMate_contraction_line D 0]
  exact mixedHalfTurn_rightMate D.isRibbon _

/-- **A negative flip turned to the right undone.** -/
theorem rightTurn_sideVertex_comp :
    rightTurn θ D.T (sideVertex D) ≫ leftTurn θ D.T (sideVertexBar D) =
      contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft := by
  refine Eq.trans ?_ (bent_sideVertex_sideVertexBar D)
  exact congrArg₂ (· ≫ ·) (rightTurn_eq_transpose _)
    ((leftTurn_eq D.isRibbon _).trans (turnLeft_eq_bentLeftBottom _))

/-- **A flip turned half round undone.** -/
theorem halfTurn_vertex_comp :
    halfTurn θ D.T D.vertex ≫ halfTurn θ D.T D.vertexBar =
      contraction (dualActLeft D.bimodule.actLeft) (dualActRight θ (D.actAt 0)) := by
  refine (congrArg₂ (· ≫ ·) (halfTurn_eq_transpose _) (halfTurn_eq_transpose _)).trans ?_
  refine (transpose_transpose_comp _ _).symm.trans ?_
  rw [D.vertexBar_vertex, transpose_transpose_contraction D.isRibbon D.symmetric]

end FieldTheoryResults.Orbifold

end
