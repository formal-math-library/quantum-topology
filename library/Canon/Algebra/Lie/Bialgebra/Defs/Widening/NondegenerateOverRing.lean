import Canon.Algebra.Lie.Bialgebra.Defs
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module


noncomputable section

open TensorProduct

namespace LieBialgebra.WideningNondegenerate

section

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type*) [CommRing R]

def upperRow : LieSubalgebra R (Matrix (Fin 2) (Fin 2) R) where
  carrier := {A | A 1 0 = 0 ∧ A 1 1 = 0}
  add_mem' := by
    rintro A B ⟨hA0, hA1⟩ ⟨hB0, hB1⟩
    exact ⟨by simp [hA0, hB0], by simp [hA1, hB1]⟩
  zero_mem' := by simp
  smul_mem' := by
    rintro c A ⟨hA0, hA1⟩
    exact ⟨by simp [hA0], by simp [hA1]⟩
  lie_mem' := by
    rintro A B ⟨hA0, hA1⟩ ⟨hB0, hB1⟩
    constructor <;>
      simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_two, hA0, hA1,
        hB0, hB1]

def x : upperRow R := ⟨!![1, 0; 0, 0], by simp [upperRow]⟩

def y : upperRow R := ⟨!![0, 1; 0, 0], by simp [upperRow]⟩

def c₀ : upperRow R →ₗ[R] R :=
  Matrix.entryLinearMap R R (0 : Fin 2) (0 : Fin 2) ∘ₗ
    ((upperRow R).incl : upperRow R →ₗ[R] Matrix (Fin 2) (Fin 2) R)

def c₁ : upperRow R →ₗ[R] R :=
  Matrix.entryLinearMap R R (0 : Fin 2) (1 : Fin 2) ∘ₗ
    ((upperRow R).incl : upperRow R →ₗ[R] Matrix (Fin 2) (Fin 2) R)

variable {R}

theorem c₀_apply (a : upperRow R) : c₀ R a = (a : Matrix (Fin 2) (Fin 2) R) 0 0 := rfl

theorem c₁_apply (a : upperRow R) : c₁ R a = (a : Matrix (Fin 2) (Fin 2) R) 0 1 := rfl

theorem coords_x_y :
    c₀ R (x R) = 1 ∧ c₁ R (x R) = 0 ∧ c₀ R (y R) = 0 ∧ c₁ R (y R) = 1 := by
  simp [x, y, c₀_apply, c₁_apply]

theorem decomp (a : upperRow R) : a = c₀ R a • x R + c₁ R a • y R := by
  obtain ⟨A, hA0, hA1⟩ := a
  refine Subtype.ext ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [x, y, hA0, hA1, c₀_apply, c₁_apply]

theorem lie_eq (a b : upperRow R) :
    ⁅a, b⁆ = (c₀ R a * c₁ R b - c₁ R a * c₀ R b) • y R := by
  obtain ⟨A, hA0, hA1⟩ := a
  obtain ⟨B, hB0, hB1⟩ := b
  refine Subtype.ext ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [y, LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_two, hA0, hA1,
      hB0, hB1, c₀_apply, c₁_apply] <;> ring

variable (R)

def drinfeldNondeg : LieBialgebra R (upperRow R) where
  cobracket := (c₁ R).smulRight (x R ⊗ₜ[R] y R - y R ⊗ₜ[R] x R)
  cobracket_mem_span a := by
    rw [LinearMap.smulRight_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x R, y R, rfl⟩)
  coJacobi := LinearMap.ext fun a => by
    obtain ⟨h0x, h1x, h0y, h1y⟩ := coords_x_y (R := R)
    simp [h1x, h1y, TensorProduct.tmul_sub, TensorProduct.sub_tmul]
    module
  cocycle := Subtype.ext <| LinearMap.ext fun a => LinearMap.ext fun b => by
    obtain ⟨h0x, h1x, h0y, h1y⟩ := coords_x_y (R := R)
    simp [lie_eq, h0x, h1x, h0y, h1y, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
      TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    module

theorem isNondegenerate_drinfeldNondeg [Nontrivial R] :
    (drinfeldNondeg R).IsNondegenerateTwoDimensional := by
  obtain ⟨h0x, h1x, h0y, h1y⟩ := coords_x_y (R := R)
  let e : upperRow R ≃ₗ[R] (Fin 2 → R) :=
    { toFun := fun a => ![c₀ R a, c₁ R a]
      map_add' := fun a b => by ext i; fin_cases i <;> simp
      map_smul' := fun t a => by ext i; fin_cases i <;> simp
      invFun := fun v => v 0 • x R + v 1 • y R
      left_inv := fun a => (decomp a).symm
      right_inv := fun v => by
        ext i
        fin_cases i <;> simp [h0x, h1x, h0y, h1y] }
  let bas : Module.Basis (Fin 2) R (upperRow R) := Module.Basis.ofEquivFun e
  refine ⟨⟨Module.Free.of_basis bas, Module.Finite.of_basis bas, ?_⟩, fun h => ?_⟩
  · rw [Module.finrank_eq_card_basis bas, Fintype.card_fin]
  · have := congrArg (fun f => TensorProduct.lift ((LinearMap.mul R R).compl₁₂ (c₀ R) (c₁ R))
      (f (x R ⊗ₜ[R] y R))) h
    simp [drinfeldNondeg, LieModule.toModuleHom_apply, lie_eq, h0x, h1x, h0y, h1y] at this

theorem isNondegenerate_over_int : (drinfeldNondeg ℤ).IsNondegenerateTwoDimensional :=
  isNondegenerate_drinfeldNondeg ℤ

theorem not_isField_int : ¬ IsField ℤ :=
  Int.not_isField

theorem isNondegenerate_over_rat : IsField ℚ ∧ (drinfeldNondeg ℚ).IsNondegenerateTwoDimensional :=
  ⟨Field.toIsField ℚ, isNondegenerate_drinfeldNondeg ℚ⟩

end

end LieBialgebra.WideningNondegenerate
