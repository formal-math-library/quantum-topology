import Canon.Analysis.Complex.TopologicalRecursion.Modular
import Mathlib.Tactic.LinearCombination

open Matrix SymplecticGroup

noncomputable section

namespace SymplecticGroup.Sanity

/-- `T = (1 0; 1 1) ∈ Sp(2, ℤ)`: `A = A''`, `B = A'' + B''`. -/
def modT : symplecticGroup (Fin 1) ℤ :=
  ⟨fromBlocks 1 0 1 1, fromBlocks_mem_iff.2 ⟨by simp, by simp, by simp⟩⟩

/-- `ST = (0 1; -1 1) ∈ Sp(2, ℤ)`: `A = B''`, `B = -A'' + B''`. -/
def modST : symplecticGroup (Fin 1) ℤ :=
  ⟨fromBlocks 0 1 (-1) 1, fromBlocks_mem_iff.2 ⟨by simp, by simp, by simp⟩⟩

/-- `T⁻¹ = (1 0; -1 1)`. -/
theorem coe_modT_inv :
    ((modT⁻¹ : symplecticGroup (Fin 1) ℤ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ) =
      fromBlocks 1 0 (-1) 1 := by
  rw [SymplecticGroup.coe_inv]
  simp [modT, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg]

/-- The identity change has `δ_{AA''} = 1`. -/
theorem deltaAA_one {g : ℕ} : deltaAA (1 : symplecticGroup (Fin g) ℤ) = 1 := by
  ext i j
  simp [deltaAA, toBlocks₁₁, one_apply, apply_ite (Int.cast : ℤ → ℂ)]

/-- The identity change has `δ_{AB''} = 0`. -/
theorem deltaAB_one {g : ℕ} : deltaAB (1 : symplecticGroup (Fin g) ℤ) = 0 := by
  ext i j
  simp [deltaAB, toBlocks₁₂, one_apply]

/-- The identity change has `δ_{BA''} = 0`. -/
theorem deltaBA_one {g : ℕ} : deltaBA (1 : symplecticGroup (Fin g) ℤ) = 0 := by
  ext i j
  simp [deltaBA, toBlocks₂₁, one_apply]

/-- The identity change has `δ_{BB''} = 1`. -/
theorem deltaBB_one {g : ℕ} : deltaBB (1 : symplecticGroup (Fin g) ℤ) = 1 := by
  ext i j
  simp [deltaBB, toBlocks₂₂, one_apply, apply_ite (Int.cast : ℤ → ℂ)]

/-- Degenerate: the identity change leaves every cycle family unchanged. -/
theorem changeOfCycles_one {g : ℕ} {H : Type*} [AddCommGroup H] (e : Fin g ⊕ Fin g → H) :
    changeOfCycles 1 e = e := by
  funext k
  simp [changeOfCycles, one_apply]

/-- Degenerate: the identity change leaves the forms `du` unchanged. -/
theorem modularForms_one {g : ℕ} {X : Type*} (τ : Matrix (Fin g) (Fin g) ℂ)
    (du : Fin g → X → ℂ) : modularForms τ 1 du = du := by
  funext i p
  simp [modularForms, abelFactor, deltaAB_one, deltaBB_one, one_apply]

/-- Degenerate: the identity change fixes every period matrix, `τ'' = τ`. -/
theorem modularPeriodMatrix_one {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    modularPeriodMatrix τ 1 = τ := by
  simp [modularPeriodMatrix, abelFactor, deltaAA_one, deltaAB_one, deltaBA_one, deltaBB_one]

/-- Under `T`, the new cycles are `A'' = A` and `B'' = B - A` (not `B + A`, which is the inverse
convention). -/
theorem changeOfCycles_modT {H : Type*} [AddCommGroup H] (e : Fin 1 ⊕ Fin 1 → H) :
    changeOfCycles modT e (Sum.inl 0) = e (Sum.inl 0) ∧
      changeOfCycles modT e (Sum.inr 0) = e (Sum.inr 0) - e (Sum.inl 0) := by
  refine ⟨?_, ?_⟩
  · simp [changeOfCycles, coe_modT_inv, Fintype.sum_sum_type]
  · simp [changeOfCycles, coe_modT_inv, Fintype.sum_sum_type]
    abel

/-- Under `T`, the period matrix becomes `τ'' = τ - 1`. -/
theorem modularPeriodMatrix_modT (τ : Matrix (Fin 1) (Fin 1) ℂ) :
    modularPeriodMatrix τ modT 0 0 = τ 0 0 - 1 := by
  simp [modularPeriodMatrix, abelFactor, deltaAA, deltaAB, deltaBA, deltaBB,
    modT, mul_apply]
  ring

/-- Under `ST`, the period matrix becomes `τ'' = (1 - τ)⁻¹`. -/
theorem modularPeriodMatrix_modST (τ : Matrix (Fin 1) (Fin 1) ℂ) :
    modularPeriodMatrix τ modST 0 0 = (1 - τ 0 0)⁻¹ := by
  simp [modularPeriodMatrix, abelFactor, deltaAA, deltaAB, deltaBA, deltaBB,
    modST, mul_apply]

/-- Under `ST`, the Abel map transforms as `du'' = (1 - τ)⁻¹ du`. -/
theorem modularForms_modST {X : Type*} (τ : Matrix (Fin 1) (Fin 1) ℂ) (du : Fin 1 → X → ℂ)
    (p : X) : modularForms τ modST du 0 p = (1 - τ 0 0)⁻¹ * du 0 p := by
  simp [modularForms, abelFactor, deltaAB, deltaBB, modST]

/-- The identity change of basis induces `κ̂ = 0` (for every `τ`, invertible or not). -/
theorem kappaHat_one {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    kappaHat τ 1 = 0 := by
  ext i j
  simp [kappaHat, deltaAB, mul_apply, toBlocks₁₂]

/-- Under `ST`, `κ̂ = (δ_{BB''} δ_{AB''}⁻¹ - τ)⁻¹ = (1 - τ)⁻¹`. -/
theorem kappaHat_modST (τ : Matrix (Fin 1) (Fin 1) ℂ) :
    kappaHat τ modST 0 0 = (1 - τ 0 0)⁻¹ := by
  simp [kappaHat, abelFactor, deltaAB, deltaBB, modST, mul_apply]

/-- `κ̂` is symmetric for every symmetric `τ` and every `M ∈ Sp(2g, ℤ)`. -/
theorem kappaHat_transpose {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : τᵀ = τ)
    (M : symplecticGroup (Fin g) ℤ) : (kappaHat τ M)ᵀ = kappaHat τ M := by
  have hM : fromBlocks (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁
      (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂
      (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁
      (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ ∈ symplecticGroup (Fin g) ℤ := by
    rw [fromBlocks_toBlocks]
    exact M.2
  obtain ⟨-, hbd, -⟩ := fromBlocks_mem_iff.1 hM
  have hbd' : (deltaAB M)ᵀ * deltaBB M = (deltaBB M)ᵀ * deltaAB M := by
    have h := congrArg (fun N : Matrix (Fin g) (Fin g) ℤ => N.map (Int.castRingHom ℂ)) hbd
    simp only [Matrix.map_mul] at h
    simp only [transpose_map, Int.coe_castRingHom] at h
    exact h
  unfold kappaHat abelFactor
  set b := deltaAB M
  set d := deltaBB M
  by_cases hX : IsUnit (d - τ * b).det
  · have hXt : IsUnit (d - τ * b)ᵀ.det := by rwa [det_transpose]
    have key : bᵀ * (d - τ * b) = (d - τ * b)ᵀ * b := by
      rw [transpose_sub, transpose_mul, hτ, Matrix.mul_sub, Matrix.sub_mul, hbd', Matrix.mul_assoc]
    rw [transpose_mul, transpose_nonsing_inv]
    calc (d - τ * b)ᵀ⁻¹ * bᵀ = (d - τ * b)ᵀ⁻¹ * (bᵀ * (d - τ * b)) * (d - τ * b)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hX, Matrix.mul_one]
      _ = b * (d - τ * b)⁻¹ := by
          rw [key, ← Matrix.mul_assoc, nonsing_inv_mul _ hXt, Matrix.one_mul]
  · rw [nonsing_inv_apply_not_isUnit _ hX]
    simp

/-- Under `ST`, `δ_{AB''} = 1` (`A = B''`), not the zero block that `1` gives.
Catalogue: qt-con-symplectic-modular-change-of-homology-basis. -/
theorem deltaAB_modST : deltaAB modST = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [deltaAB, modST]

/-- Under `ST`, `δ_{BA''} = -1` (`B = -A'' + B''`), not the zero block that `1` gives.
Catalogue: qt-con-symplectic-modular-change-of-homology-basis. -/
theorem deltaBA_modST : deltaBA modST = -1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [deltaBA, modST]

/-- Catalogue: qt-con-symplectic-modular-change-of-homology-basis. -/
theorem abelFactor_I_modST :
    abelFactor (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)) modST 0 0 = (1 + Complex.I) / 2 := by
  simp [abelFactor, deltaAB, deltaBB, modST]
  apply inv_eq_of_mul_eq_one_right
  linear_combination (-1 / 2 : ℂ) * Complex.I_sq

end SymplecticGroup.Sanity
