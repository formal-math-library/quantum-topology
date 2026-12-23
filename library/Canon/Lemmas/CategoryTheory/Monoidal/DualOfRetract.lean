import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Retract
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Duals of retracts

In an idempotent complete monoidal category a retract of an object with a right dual has a right
dual: it is cut out of the dual by the adjoint mate of the idempotent.  No adjoint of tensoring
is needed.

## Main results

* `CategoryTheory.exists_exactPairing_of_retract`: the dual of a retract.
-/

universe v u

namespace CategoryTheory

open MonoidalCategory

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [IsIdempotentComplete A]

/-- In an idempotent complete monoidal category a retract of an object with a right dual has a
right dual. -/
theorem exists_exactPairing_of_retract {a b : A} (r : Retract a b) (b' : A) [ExactPairing b b'] :
    ∃ a' : A, Nonempty (ExactPairing a a') := by
  let _ : HasRightDual b := ⟨b'⟩
  let e : b ⟶ b := r.r ≫ r.i
  have he : rightAdjointMate e ≫ rightAdjointMate e = rightAdjointMate e := by
    rw [← comp_rightAdjointMate]
    simp [e]
  obtain ⟨a', i', p', hip, hpi⟩ := IsIdempotentComplete.idempotents_split bᘁ (rightAdjointMate e) he
  refine ⟨a', ⟨{
    coevaluation' := η_ b bᘁ ≫ (r.r ⊗ₘ p')
    evaluation' := (i' ⊗ₘ r.i) ≫ ε_ b bᘁ
    coevaluation_evaluation' := ?_
    evaluation_coevaluation' := ?_ }⟩⟩
  · have hX : i' ▷ b ≫ bᘁ ◁ r.r ≫ bᘁ ◁ r.i ≫ ε_ b bᘁ = i' ▷ b ≫ ε_ b bᘁ := by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← rightAdjointMate_comp_evaluation,
        ← comp_whiskerRight_assoc, ← hpi, reassoc_of% hip]
    calc
      _ = 𝟙 _ ⊗≫ a' ◁ η_ b bᘁ ⊗≫ a' ◁ r.r ▷ bᘁ ⊗≫ ((a' ⊗ a) ◁ p' ≫
            (i' ▷ a ≫ bᘁ ◁ r.i ≫ ε_ b bᘁ) ▷ a') ⊗≫ 𝟙 _ := by
          simp only [tensorHom_def]; monoidal
      _ = 𝟙 _ ⊗≫ a' ◁ η_ b bᘁ ⊗≫ (a' ◁ r.r ≫ i' ▷ a) ▷ bᘁ ⊗≫ (bᘁ ◁ r.i ≫ ε_ b bᘁ) ▷ bᘁ ⊗≫
            𝟙_ A ◁ p' ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ a' ◁ η_ b bᘁ ⊗≫ (i' ▷ b ≫ bᘁ ◁ r.r ≫ bᘁ ◁ r.i ≫ ε_ b bᘁ) ▷ bᘁ ⊗≫
            𝟙_ A ◁ p' ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (a' ◁ η_ b bᘁ ≫ i' ▷ (b ⊗ bᘁ)) ⊗≫ ε_ b bᘁ ▷ bᘁ ⊗≫ 𝟙_ A ◁ p' ⊗≫ 𝟙 _ := by
          rw [hX]; monoidal
      _ = 𝟙 _ ⊗≫ i' ▷ 𝟙_ A ⊗≫
            (bᘁ ◁ η_ b bᘁ ≫ (α_ bᘁ b bᘁ).inv ≫ ε_ b bᘁ ▷ bᘁ) ⊗≫ 𝟙_ A ◁ p' ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (i' ≫ p') ⊗≫ 𝟙 _ := by
          rw [ExactPairing.coevaluation_evaluation]; monoidal
      _ = _ := by rw [hip]; monoidal
  · have hX : p' ▷ a ≫ i' ▷ a ≫ bᘁ ◁ r.i ≫ ε_ b bᘁ = bᘁ ◁ r.i ≫ ε_ b bᘁ := by
      rw [← comp_whiskerRight_assoc, hpi, ← whisker_exchange_assoc,
        rightAdjointMate_comp_evaluation, ← MonoidalCategory.whiskerLeft_comp_assoc]
      simp [e]
    calc
      _ = 𝟙 _ ⊗≫ η_ b bᘁ ▷ a ⊗≫ (r.r ▷ (bᘁ ⊗ a) ≫
            a ◁ (p' ▷ a ≫ i' ▷ a ≫ bᘁ ◁ r.i ≫ ε_ b bᘁ)) ⊗≫ 𝟙 _ := by
          simp only [tensorHom_def]; monoidal
      _ = 𝟙 _ ⊗≫ (η_ b bᘁ ▷ a ≫ (b ⊗ bᘁ) ◁ r.i) ⊗≫ b ◁ ε_ b bᘁ ⊗≫ r.r ▷ 𝟙_ A ⊗≫ 𝟙 _ := by
          rw [hX, ← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ 𝟙_ A ◁ r.i ⊗≫
            (η_ b bᘁ ▷ b ≫ (α_ b bᘁ b).hom ≫ b ◁ ε_ b bᘁ) ⊗≫ r.r ▷ 𝟙_ A ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (r.i ≫ r.r) ⊗≫ 𝟙 _ := by
          rw [ExactPairing.evaluation_coevaluation]; monoidal
      _ = _ := by rw [r.retract]; monoidal

end CategoryTheory
