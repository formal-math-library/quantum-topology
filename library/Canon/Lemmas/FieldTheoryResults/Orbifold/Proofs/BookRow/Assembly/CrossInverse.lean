/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.CrossVertex
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.CrossedTurns
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.DualMates
import Canon.Lemmas.Center.Mate

/-!
# The flip round a slot is inverse to another on the contraction

A turn to the right and a turn to the left of one coupon are each other's mates for the pairing of
a line and a dual line with themselves.  Mates reverse composites and fix the contraction of the
two lines, so the axiom that crossed bent vertices are inverse gives the flip round a slot a
left inverse up to that contraction.

## Main results

* `FieldTheoryResults.Orbifold.turnRight_eq_rightMate`: the two turns.
* `FieldTheoryResults.Orbifold.exists_crossTurnBack_inverse`: the inverse.
-/

open CategoryTheory MonoidalCategory BraidedCategory Pivotal DefectTQFT
open DefectTQFT.SpecialOrbifoldDatum

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

section Mates

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {T S : C}

/-- **A turn to the right is the mate of the turn to the left** of the same coupon. -/
theorem turnRight_eq_rightMate [ExactPairing T S] [ExactPairing S T] (f : S ⊗ T ⟶ S ⊗ T) :
    BookPicture.turnRight f (η_ T S) (ε_ S T) =
      rightMate (T ⊗ S) (T ⊗ S) (T ⊗ S) (T ⊗ S)
        (BookPicture.turnLeft f (η_ T S) (ε_ S T)) := by
  refine CenterInduction.eq_rightMate_of_evaluation _ _ _ _ _ _ ?_
  rw [ExactPairing.tensor_evaluation]
  trans (𝟙 ((T ⊗ S) ⊗ (T ⊗ S)) ⊗≫ T ◁ f ▷ S ⊗≫ (T ⊗ S) ◁ ε_ S T ⊗≫ ε_ S T ⊗≫
    𝟙 (𝟙_ C))
  · calc
      _ = 𝟙 _ ⊗≫ (T ⊗ S) ◁ η_ T S ▷ (T ⊗ S) ⊗≫ T ◁ f ▷ (S ⊗ (T ⊗ S)) ⊗≫
          (ε_ S T ▷ (T ⊗ ((S ⊗ T) ⊗ S)) ≫ 𝟙_ C ◁ (T ◁ ε_ T S ▷ S)) ⊗≫ ε_ S T ⊗≫ 𝟙 _ := by
        simp only [BookPicture.turnRight]; monoidal
      _ = 𝟙 _ ⊗≫ (T ⊗ S) ◁ η_ T S ▷ (T ⊗ S) ⊗≫
          T ◁ (f ▷ ((S ⊗ T) ⊗ S) ≫ (S ⊗ T) ◁ (ε_ T S ▷ S)) ⊗≫
          (ε_ S T ▷ (T ⊗ S) ≫ 𝟙_ C ◁ ε_ S T) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (T ⊗ S) ◁ (η_ T S ▷ T ≫ (α_ T S T).hom ≫ T ◁ ε_ T S) ▷ S ⊗≫
          T ◁ f ▷ S ⊗≫ (T ⊗ S) ◁ ε_ S T ⊗≫ ε_ S T ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, ← whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation]; monoidal
  · symm
    calc
      _ = 𝟙 _ ⊗≫ (T ⊗ S) ◁ η_ T S ▷ (T ⊗ S) ⊗≫ ((T ⊗ S) ⊗ T) ◁ f ▷ S ⊗≫
          (T ◁ (S ◁ T ◁ (S ◁ ε_ S T))) ⊗≫ T ◁ ε_ T S ▷ S ⊗≫ ε_ S T ⊗≫ 𝟙 _ := by
        simp only [BookPicture.turnLeft]; monoidal
      _ = 𝟙 _ ⊗≫ (T ⊗ S) ◁ η_ T S ▷ (T ⊗ S) ⊗≫ ((T ⊗ S) ⊗ T) ◁ f ▷ S ⊗≫
          T ◁ ((S ⊗ T) ◁ (S ◁ ε_ S T) ≫ ε_ T S ▷ (S ⊗ 𝟙_ C)) ⊗≫ ε_ S T ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ (T ⊗ S) ◁ η_ T S ▷ (T ⊗ S) ⊗≫
          T ◁ ((S ⊗ T) ◁ (f ▷ S) ≫ ε_ T S ▷ ((S ⊗ T) ⊗ S)) ⊗≫
            (T ⊗ S) ◁ ε_ S T ⊗≫ ε_ S T ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ T ◁ (S ◁ η_ T S ≫ (α_ S T S).inv ≫ ε_ T S ▷ S) ▷ (T ⊗ S) ⊗≫
          T ◁ f ▷ S ⊗≫ (T ⊗ S) ◁ ε_ S T ⊗≫ ε_ S T ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.coevaluation_evaluation]; monoidal

end Mates

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

attribute [local instance] SpecialOrbifoldDatum.linePairing

/-- **The crossed cap and cup of a crossed flip** compose to the contraction of the first sheet. -/
theorem crossedCap_crossVertex_crossedCup :
    crossedCap θ (crossVertex D) ≫ crossedCup θ (crossVertexBar D) =
      contraction (D.actAt 0) (dualActRight θ (D.actAt 0)) := by
  let s₀ := (D.sheetWeight 0).hom
  let si := (D.sheetWeight 0).inv
  let s₁ := (D.sheetWeight 1).hom
  let S : C := (D.Tᘁ : C)
  let K := contraction (D.actAt 0) (dualActRight θ (D.actAt 0))
  have law : crossedCap θ D.alpha ≫ (s₁ ≫ s₁) ▷ S ≫ crossedCup θ D.alphaBar =
      (si ≫ si) ▷ S ≫ K := D.crossed_alpha_alphaBar
  have hK : K ≫ s₀ ▷ S = s₀ ▷ S ≫ K :=
    (whiskerRight_comp_contraction D (D.actAt_sheetWeight 0 0)).symm
  calc
    _ = s₀ ▷ S ≫ (crossedCap θ D.alpha ≫ (s₁ ≫ s₁) ▷ S ≫ crossedCup θ D.alphaBar) ≫ s₀ ▷ S := by
      simp only [crossVertex, crossVertexBar, crossedCap_pre_fst, crossedCap_post_fst,
        crossedCup_pre_fst, crossedCup_post_fst, comp_whiskerRight, Category.assoc, s₀, s₁, S]
    _ = (s₀ ≫ si ≫ si ≫ s₀) ▷ S ≫ K := by
      rw [law, Category.assoc, hK]
      simp only [comp_whiskerRight, Category.assoc]
    _ = _ := by simp [s₀, si, K, S]

/-- **The flip round a slot has a left inverse up to the contraction of its two lines.** -/
theorem exists_crossTurnBack_inverse :
    ∃ g : D.T ⊗ (D.Tᘁ : C) ⟶ D.T ⊗ (D.Tᘁ : C),
      g ≫ crossTurnBack θ D.T (D.T ◁ θ.inv.app D.T ≫ crossVertex D) =
        contraction (D.actAt 0) (dualActRight θ (D.actAt 0)) := by
  let S : C := (D.Tᘁ : C)
  let mate := rightMate (D.T ⊗ S) (D.T ⊗ S) (D.T ⊗ S) (D.T ⊗ S)
  let f := D.T ◁ θ.inv.app D.T ≫ crossVertex D
  let m := transpose D.T S f ≫ (β_ S D.T).inv
  refine ⟨mate (D.T ◁ (θ.hom.app D.T)ᘁ ≫ crossedCup θ (crossVertexBar D)), ?_⟩
  have hk : crossTurnBack θ D.T f = mate (crossedCap θ f) := by
    rw [crossTurnBack_eq_turnRight, ← turnLeft_transpose_crossing (θ := θ) f,
      ← linePairing_evaluation]
    exact turnRight_eq_rightMate m
  have hc : crossedCap θ f ≫ D.T ◁ (θ.hom.app D.T)ᘁ ≫ crossedCup θ (crossVertexBar D) =
      contraction (D.actAt 0) (dualActRight θ (D.actAt 0)) := by
    have e : (θ.inv.app D.T)ᘁ ≫ (θ.hom.app D.T)ᘁ = 𝟙 S := by
      rw [← comp_rightAdjointMate]
      exact (congrArg rightAdjointMate (θ.hom_inv_id_app D.T)).trans rightAdjointMate_id
    rw [crossedCap_pre_snd, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
    erw [e]
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, crossedCap_crossVertex_crossedCup]
  have hm : mate (contraction (D.actAt 0) (dualActRight θ (D.actAt 0))) =
      contraction (D.actAt 0) (dualActRight θ (D.actAt 0)) :=
    rightMate_contraction _ (by
      rw [linePairing_evaluation, dualActRight_evaluationTwisted D.isRibbon]
      simp [S]) (by
      rw [← bendOutput_coRight D.isRibbon D.symmetric, bendOutput_evaluation])
  rw [hk]
  exact (CenterInduction.rightMate_comp (X := D.T ⊗ S) (X' := D.T ⊗ S) (Y := D.T ⊗ S)
    (Y' := D.T ⊗ S) (Z := D.T ⊗ S) (Z' := D.T ⊗ S) _ _).symm.trans
      ((congrArg mate hc).trans hm)

end FieldTheoryResults.Orbifold

end
