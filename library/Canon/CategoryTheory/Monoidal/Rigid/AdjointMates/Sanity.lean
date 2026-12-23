import Canon.CategoryTheory.Monoidal.Rigid.AdjointMates
import Canon.Models.MatVec

/-!
# Tests for the adjoint mates of a morphism

* Agreement with Mathlib: the two components are `leftAdjointMate` and `rightAdjointMate`.
* Properties: each mate is the only morphism between the duals that is compatible with the
  counits; the mates of an identity are identities, and passing to mates reverses composition, so
  each kind of dual is a contravariant functor.
* Example: in the category of rational matrices, with objects the finite index sets and every
  object dual to itself on both sides, both mates of a matrix are its transpose.  The mates of a
  matrix that is not symmetric differ from it, and mates do not preserve the order of composition.
-/

namespace CategoryTheory.MonoidalCategory.AdjointMatesSanity

open CategoryTheory MonoidalCategory

section General

variable {C : Type*} [Category C] [MonoidalCategory C] [RigidCategory C] {A B D : C}

/-- The first adjoint mate is the left adjoint mate of Mathlib. -/
theorem adjointMates_fst (f : A ⟶ B) : (adjointMates f).1 = (ᘁf) := rfl

/-- The second adjoint mate is the right adjoint mate of Mathlib. -/
theorem adjointMates_snd (f : A ⟶ B) : (adjointMates f).2 = fᘁ := rfl

/-- The first mate is compatible with the counits `X ⊗ ᘁX ⟶ 𝟙_ C`. -/
theorem whiskerLeft_adjointMates_fst_comp_evaluation (f : A ⟶ B) :
    A ◁ (adjointMates f).1 ≫ ε_ (ᘁA) A = f ▷ (ᘁB) ≫ ε_ (ᘁB) B :=
  leftAdjointMate_comp_evaluation f

/-- The first mate is the only morphism `ᘁB ⟶ ᘁA` compatible with the counits. -/
theorem eq_adjointMates_fst_of_evaluation (f : A ⟶ B) (g : (ᘁB) ⟶ (ᘁA))
    (h : A ◁ g ≫ ε_ (ᘁA) A = f ▷ (ᘁB) ≫ ε_ (ᘁB) B) : g = (adjointMates f).1 := by
  have key := congrArg (tensorLeftHomEquiv (ᘁB) (ᘁA) A (𝟙_ C)) h
  rw [tensorLeftHomEquiv_whiskerLeft_comp_evaluation,
    tensorLeftHomEquiv_whiskerRight_comp_evaluation] at key
  exact (cancel_mono (ρ_ (ᘁA)).inv).1 key

/-- The second mate is compatible with the counits `Xᘁ ⊗ X ⟶ 𝟙_ C`. -/
theorem adjointMates_snd_whiskerRight_comp_evaluation (f : A ⟶ B) :
    (adjointMates f).2 ▷ A ≫ ε_ A Aᘁ = Bᘁ ◁ f ≫ ε_ B Bᘁ :=
  rightAdjointMate_comp_evaluation f

/-- The second mate is the only morphism `Bᘁ ⟶ Aᘁ` compatible with the counits. -/
theorem eq_adjointMates_snd_of_evaluation (f : A ⟶ B) (g : Bᘁ ⟶ Aᘁ)
    (h : g ▷ A ≫ ε_ A Aᘁ = Bᘁ ◁ f ≫ ε_ B Bᘁ) : g = (adjointMates f).2 := by
  have key := congrArg (tensorRightHomEquiv Bᘁ A Aᘁ (𝟙_ C)) h
  rw [tensorRightHomEquiv_whiskerRight_comp_evaluation,
    tensorRightHomEquiv_whiskerLeft_comp_evaluation] at key
  exact (cancel_mono (λ_ Aᘁ).inv).1 key

/-- The first mate is compatible with the units `𝟙_ C ⟶ ᘁX ⊗ X`. -/
theorem coevaluation_comp_adjointMates_fst (f : A ⟶ B) :
    η_ (ᘁB) B ≫ (adjointMates f).1 ▷ B = η_ (ᘁA) A ≫ (ᘁA) ◁ f :=
  coevaluation_comp_leftAdjointMate f

/-- The second mate is compatible with the units `𝟙_ C ⟶ X ⊗ Xᘁ`. -/
theorem coevaluation_comp_adjointMates_snd (f : A ⟶ B) :
    η_ B Bᘁ ≫ B ◁ (adjointMates f).2 = η_ A Aᘁ ≫ f ▷ Aᘁ :=
  coevaluation_comp_rightAdjointMate f

/-- Both mates of an identity are identities. -/
theorem adjointMates_id : adjointMates (𝟙 A) = (𝟙 (ᘁA), 𝟙 Aᘁ) :=
  Prod.ext leftAdjointMate_id rightAdjointMate_id

/-- The first mate reverses composition. -/
theorem adjointMates_comp_fst (f : A ⟶ B) (g : B ⟶ D) :
    (adjointMates (f ≫ g)).1 = (adjointMates g).1 ≫ (adjointMates f).1 :=
  comp_leftAdjointMate

/-- The second mate reverses composition. -/
theorem adjointMates_comp_snd (f : A ⟶ B) (g : B ⟶ D) :
    (adjointMates (f ≫ g)).2 = (adjointMates g).2 ≫ (adjointMates f).2 :=
  comp_rightAdjointMate

end General

section Matrices

open Canon.Models.MatVec

/-- In the category of rational matrices every object is also its own dual on the other side,
with the same unit and counit. -/
@[reducible] noncomputable def rightRigidMatVec : RightRigidCategory Obj where
  rightDual X :=
    { rightDual := ⟨X.I⟩
      exact := inferInstanceAs (ExactPairing (ᘁX) X) }

attribute [local instance] rightRigidMatVec

/-- The category of rational matrices is rigid. -/
@[reducible] noncomputable def rigidMatVec : RigidCategory Obj where

attribute [local instance] rigidMatVec

theorem mat_coevaluation_rightDual (X : Obj) (u : (𝟙_ Obj).I) (i : (X ⊗ Xᘁ).I) :
    mat (η_ X Xᘁ) u i = if i.1 = i.2 then 1 else 0 := rfl

theorem mat_evaluation_rightDual (X : Obj) (i : (Xᘁ ⊗ X).I) (u : (𝟙_ Obj).I) :
    mat (ε_ X Xᘁ) i u = if i.1 = i.2 then 1 else 0 := rfl

/-- In the category of rational matrices the first mate of a matrix is its transpose. -/
theorem mat_adjointMates_fst {X Y : Obj} (f : X ⟶ Y) (i : Y.I) (j : X.I) :
    mat (adjointMates f).1 i j = mat f j i :=
  mat_leftAdjointMate f i j

/-- In the category of rational matrices the second mate of a matrix is its transpose. -/
theorem mat_adjointMates_snd {X Y : Obj} (f : X ⟶ Y) (i : Y.I) (j : X.I) :
    mat (adjointMates f).2 i j = mat f j i := by
  show mat (rightAdjointMate f) i j = mat f j i
  simp only [rightAdjointMate, mat_comp, mat_leftUnitor_hom, mat_rightUnitor_inv, Prod.ext_iff,
    punit_eq_left, and_true, mat_whiskerRight, mat_coevaluation_rightDual, mul_ite,
    mul_one, mul_zero, mat_associator_inv, ite_and, mat_whiskerLeft, ite_mul, one_mul, zero_mul,
    mat_evaluation_rightDual, Canon.Models.MatVec.sum_tensor, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq,
    Finset.sum_const, Finset.card_univ, card_unit, one_smul]

/-- The elementary matrix `E₀₁` as an endomorphism of the object with two indices. -/
def e01 : (⟨Fin 2⟩ : Obj) ⟶ ⟨Fin 2⟩ := (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ)

/-- The elementary matrix `E₁₀` as an endomorphism of the object with two indices. -/
def e10 : (⟨Fin 2⟩ : Obj) ⟶ ⟨Fin 2⟩ := (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ)

/-- Both mates of the elementary matrix `E₀₁` have the entries of `E₁₀`. -/
theorem mat_adjointMates_e01 (i j : Fin 2) :
    mat (adjointMates e01).1 i j = mat e10 i j ∧ mat (adjointMates e01).2 i j = mat e10 i j := by
  rw [mat_adjointMates_fst, mat_adjointMates_snd]
  fin_cases i <;> fin_cases j <;> exact ⟨rfl, rfl⟩

/-- The mates of `E₀₁` do not have the entries of `E₀₁`: the mate of a morphism is not the
morphism itself read between the duals. -/
theorem mat_adjointMates_e01_ne :
    mat (adjointMates e01).1 (0 : Fin 2) (1 : Fin 2) ≠ mat e01 (0 : Fin 2) (1 : Fin 2) ∧
      mat (adjointMates e01).2 (0 : Fin 2) (1 : Fin 2) ≠ mat e01 (0 : Fin 2) (1 : Fin 2) := by
  rw [mat_adjointMates_fst, mat_adjointMates_snd]
  have h : mat e01 (1 : Fin 2) (0 : Fin 2) ≠ mat e01 (0 : Fin 2) (1 : Fin 2) := by
    show (0 : ℚ) ≠ 1
    exact zero_ne_one
  exact ⟨h, h⟩

/-- Mates do not preserve the order of composition: the mate of `E₀₁ ≫ E₁₀` is not the composite
of the mate of `E₀₁` followed by the mate of `E₁₀`. -/
theorem adjointMates_comp_fst_ne :
    (adjointMates (e01 ≫ e10)).1 ≠ (adjointMates e01).1 ≫ (adjointMates e10).1 := by
  intro h
  have h00 : mat (adjointMates (e01 ≫ e10)).1 (0 : Fin 2) (0 : Fin 2) =
      mat ((adjointMates e01).1 ≫ (adjointMates e10).1) (0 : Fin 2) (0 : Fin 2) := by rw [h]
  rw [mat_adjointMates_fst] at h00
  have hl : mat (e01 ≫ e10) (0 : Fin 2) (0 : Fin 2) = 1 := by
    show ∑ y : Fin 2, mat e01 0 y * mat e10 y 0 = 1
    rw [Fin.sum_univ_two]
    simp [mat, e01, e10]
  have hr : mat ((adjointMates e01).1 ≫ (adjointMates e10).1) (0 : Fin 2) (0 : Fin 2) = 0 := by
    show ∑ y : Fin 2, mat (adjointMates e01).1 (0 : Fin 2) y * mat (adjointMates e10).1 y (0 : Fin 2) = 0
    simp only [mat_adjointMates_fst]
    rw [Fin.sum_univ_two]
    simp [mat, e01, e10]
  rw [hl, hr] at h00
  exact one_ne_zero h00

end Matrices

end CategoryTheory.MonoidalCategory.AdjointMatesSanity
