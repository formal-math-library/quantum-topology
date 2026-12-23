import Canon.Algebra.Lie.Bialgebra.Defs
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module


noncomputable section

open TensorProduct

namespace LieBialgebra.WideningCoboundary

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

theorem lie_eq (a b : upperRow R) :
    ⁅a, b⁆ = (c₀ R a * c₁ R b - c₁ R a * c₀ R b) • y R := by
  obtain ⟨A, hA0, hA1⟩ := a
  obtain ⟨B, hB0, hB1⟩ := b
  refine Subtype.ext ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [y, LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_two, hA0, hA1,
      hB0, hB1, c₀_apply, c₁_apply] <;> ring

theorem lie_wedge (a : upperRow R) :
    ⁅a, x R ⊗ₜ[R] y R - y R ⊗ₜ[R] x R⁆ = c₀ R a • (x R ⊗ₜ[R] y R - y R ⊗ₜ[R] x R) := by
  obtain ⟨h0x, h1x, h0y, h1y⟩ := coords_x_y (R := R)
  have hx : ⁅a, x R⁆ = (-c₁ R a) • y R := by rw [lie_eq, h0x, h1x]; congr 1; ring
  have hy : ⁅a, y R⁆ = c₀ R a • y R := by rw [lie_eq, h0y, h1y]; congr 1; ring
  simp only [lie_sub, LieModule.lie_tmul_right, hx, hy, TensorProduct.smul_tmul,
    TensorProduct.tmul_smul, smul_sub]
  module

variable (R)

def jordanian : LieBialgebra R (upperRow R) where
  cobracket := LieAlgebra.coboundaryCobracket R (x R ⊗ₜ[R] y R - y R ⊗ₜ[R] x R)
  cobracket_mem_span a := by
    rw [LieAlgebra.coboundaryCobracket_apply, lie_wedge]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x R, y R, rfl⟩)
  coJacobi := LinearMap.ext fun a => by
    obtain ⟨h0x, h1x, h0y, h1y⟩ := coords_x_y (R := R)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LieAlgebra.coboundaryCobracket_apply,
      lie_wedge, map_smul, map_sub, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, h0x, h0y,
      one_smul, zero_smul]
    simp [TensorProduct.tmul_sub, TensorProduct.sub_tmul]
    module
  cocycle := Subtype.ext <| LinearMap.ext fun a => LinearMap.ext fun b => by
    simp [lie_lie]
    abel

theorem isCoboundary_jordanian :
    (jordanian R).IsCoboundary (x R ⊗ₜ[R] y R - y R ⊗ₜ[R] x R) :=
  ⟨Submodule.subset_span ⟨x R, y R, rfl⟩, rfl⟩

theorem coboundaryCobracket_x_ne_zero [Nontrivial R] :
    LieAlgebra.coboundaryCobracket R (x R ⊗ₜ[R] y R - y R ⊗ₜ[R] x R) (x R) =
        x R ⊗ₜ[R] y R - y R ⊗ₜ[R] x R ∧
      x R ⊗ₜ[R] y R - y R ⊗ₜ[R] x R ≠ 0 := by
  obtain ⟨h0x, h1x, h0y, h1y⟩ := coords_x_y (R := R)
  refine ⟨by rw [LieAlgebra.coboundaryCobracket_apply, lie_wedge, h0x, one_smul], fun h => ?_⟩
  have := congrArg (TensorProduct.lift ((LinearMap.mul R R).compl₁₂ (c₀ R) (c₁ R))) h
  simp [h0x, h1x, h0y, h1y] at this

theorem exists_over_int : ∃ (B : LieBialgebra ℤ (upperRow ℤ)) (r : upperRow ℤ ⊗[ℤ] upperRow ℤ),
    B.IsCoboundary r ∧ B.cobracket ≠ 0 :=
  ⟨jordanian ℤ, _, isCoboundary_jordanian ℤ, fun h => (coboundaryCobracket_x_ne_zero ℤ).2
    (((coboundaryCobracket_x_ne_zero ℤ).1).symm.trans (LinearMap.congr_fun h (x ℤ)))⟩

theorem not_isField_int : ¬ IsField ℤ :=
  Int.not_isField

theorem exists_over_zmod_two :
    ∃ (B : LieBialgebra (ZMod 2) (upperRow (ZMod 2)))
      (r : upperRow (ZMod 2) ⊗[ZMod 2] upperRow (ZMod 2)), B.IsCoboundary r ∧ B.cobracket ≠ 0 :=
  ⟨jordanian (ZMod 2), _, isCoboundary_jordanian (ZMod 2), fun h =>
    (coboundaryCobracket_x_ne_zero (ZMod 2)).2
      (((coboundaryCobracket_x_ne_zero (ZMod 2)).1).symm.trans
        (LinearMap.congr_fun h (x (ZMod 2))))⟩

theorem ringChar_zmod_two_ne_zero : ringChar (ZMod 2) ≠ 0 := by
  rw [ZMod.ringChar_zmod_n]
  norm_num

theorem exists_over_rat : IsField ℚ ∧ ringChar ℚ = 0 ∧
    ∃ (B : LieBialgebra ℚ (upperRow ℚ)) (r : upperRow ℚ ⊗[ℚ] upperRow ℚ),
      B.IsCoboundary r ∧ B.cobracket ≠ 0 :=
  ⟨Field.toIsField ℚ, ringChar.eq_zero, jordanian ℚ, _, isCoboundary_jordanian ℚ, fun h =>
    (coboundaryCobracket_x_ne_zero ℚ).2
      (((coboundaryCobracket_x_ne_zero ℚ).1).symm.trans (LinearMap.congr_fun h (x ℚ)))⟩

end

end LieBialgebra.WideningCoboundary
