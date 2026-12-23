/-
Reducing the residual fields of both pieces.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.Frames

/-!
# Reducing the residual fields of both pieces

The residual fields of two pieces are reduced one after the other, the fields of the other piece
being spectators.  The composite is block diagonal, and the Lagrangian subspaces add up.

## Main definitions

* `FieldTheoryResults.BVBFV.pairMatrix`: the embedding of smaller residual fields of both pieces.

## Main results

* `FieldTheoryResults.BVBFV.extendMatrix_mul_extendMatrix`: it is the composite of two embeddings.
* `FieldTheoryResults.BVBFV.map_extendVector_vecMulLinear`: spectators stay where they are.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Classical
open Matrix

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {ι ρ₂ ρ₁ ρ₂' ρ₁' : Type}

variable (ι) in
/-- The embedding of smaller residual fields of two pieces into larger ones, for every component. -/
def pairMatrix (R₂ : Bool → ρ₂' → ρ₂ → ℝ) (R₁ : Bool → ρ₁' → ρ₁ → ℝ) :
    Bool × ι × (ρ₂' ⊕ ρ₁') → Bool × ι × (ρ₂ ⊕ ρ₁) → ℝ :=
  componentMatrix ι fun b => fromBlocks (R₂ b) 0 0 (R₁ b)

variable [Fintype ι] [Fintype ρ₂] [Fintype ρ₁] [Fintype ρ₂'] [Fintype ρ₁']
  {A₂ : Bool × ι × ρ₂' → Bool × ι × ρ₂ → ℝ}

omit [Fintype ρ₂] in
/-- Fields of the second piece are spectators of a reduction of the first. -/
theorem vecMul_extendMatrix_extendVector (v : Bool × ι × ρ₁ → ℝ) :
    extendVector (Equiv.sumComm ρ₁ ρ₂') v ᵥ*
        of (extendMatrix (Equiv.refl (ρ₂ ⊕ ρ₁)) (Equiv.refl (ρ₂' ⊕ ρ₁)) A₂) =
      extendVector (Equiv.sumComm ρ₁ ρ₂) v := by
  rw [vecMul_eq_sum]
  funext ⟨b, i, y⟩
  rcases y with y | t
  · refine ((sum_smul_extendMatrix (κ := Equiv.refl _) (κ' := Equiv.refl _) _).1 (b, i, y)).trans ?_
    rw [Finset.sum_eq_zero fun x _ => ?_]
    · rfl
    · exact (congrArg (· • _) (extendVector_inr (κ := Equiv.sumComm ρ₁ ρ₂') v x)).trans
        (zero_smul _ _)
  · exact (sum_smul_extendMatrix (κ := Equiv.refl _) (κ' := Equiv.refl _) _).2 (b, i, t)

omit [Fintype ρ₂] in
/-- So the first piece may be reduced before or after a subspace of them is taken. -/
theorem map_extendVector_vecMulLinear (K : Submodule ℝ (Bool × ι × ρ₁ → ℝ)) :
    (K.map (extendVector (Equiv.sumComm ρ₁ ρ₂'))).map
        (of (extendMatrix (Equiv.refl (ρ₂ ⊕ ρ₁)) (Equiv.refl (ρ₂' ⊕ ρ₁)) A₂)).vecMulLinear =
      K.map (extendVector (Equiv.sumComm ρ₁ ρ₂)) := by
  rw [← Submodule.map_comp]
  exact congrArg (K.map ·) (LinearMap.ext vecMul_extendMatrix_extendVector)

omit [Fintype ρ₂] [Fintype ρ₁'] in
/-- **The reductions of both pieces, one after the other.** -/
theorem extendMatrix_mul_extendMatrix (R₂ : Bool → ρ₂' → ρ₂ → ℝ) (R₁ : Bool → ρ₁' → ρ₁ → ℝ) :
    of (extendMatrix (Equiv.sumComm ρ₁ ρ₂') (Equiv.sumComm ρ₁' ρ₂') (componentMatrix ι R₁)) *
        of (extendMatrix (Equiv.refl (ρ₂ ⊕ ρ₁)) (Equiv.refl (ρ₂' ⊕ ρ₁)) (componentMatrix ι R₂)) =
      of (pairMatrix ι R₂ R₁) := by
  refine Matrix.ext fun x y => ?_
  rw [mul_apply_eq_vecMul]
  obtain ⟨b, i, r | r⟩ := x
  · have h : of (extendMatrix (Equiv.sumComm ρ₁ ρ₂') (Equiv.sumComm ρ₁' ρ₂') (componentMatrix ι R₁))
        (b, i, Sum.inl r) = Pi.single (b, i, Sum.inl r) 1 := by
      refine (extendMatrix_inr (κ := Equiv.sumComm ρ₁ ρ₂') (κ' := Equiv.sumComm ρ₁' ρ₂')
        (A := componentMatrix ι R₁) (b, i, r)).trans ?_
      congr!
    rw [h, single_one_vecMul]
    refine (congrFun (extendMatrix_inl (κ := Equiv.refl (ρ₂ ⊕ ρ₁)) (κ' := Equiv.refl (ρ₂' ⊕ ρ₁))
      (b, i, r)) y).trans ?_
    obtain ⟨b', i', t | t⟩ := y
    · rfl
    · exact (ite_self _).symm
  · have h : of (extendMatrix (Equiv.sumComm ρ₁ ρ₂') (Equiv.sumComm ρ₁' ρ₂') (componentMatrix ι R₁))
        (b, i, Sum.inr r) = extendVector (Equiv.sumComm ρ₁ ρ₂') (componentMatrix ι R₁ (b, i, r)) :=
      extendMatrix_inl (κ := Equiv.sumComm ρ₁ ρ₂') (κ' := Equiv.sumComm ρ₁' ρ₂') (b, i, r)
    rw [h, vecMul_extendMatrix_extendVector]
    obtain ⟨b', i', t | t⟩ := y
    · exact (ite_self _).symm
    · rfl

end FieldTheoryResults.BVBFV
