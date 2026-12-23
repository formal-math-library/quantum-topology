/-
Conjugation by the diagonal part of the universal R-matrix of the h-adic quantum group.
-/
import Canon.Lemmas.QuantumGroup.UhCartanFactor
import Canon.Lemmas.QuantumGroup.HadicPBW.CartanDiagonal

/-!
# Conjugation by the diagonal part of the R-matrix

Let `D` be the diagonal part `QuantumGroup.UhB.diagonalPart k C t hC` of the universal R-matrix of
`U_h(𝔤)`.  An element `x` has the degree `α` in the root lattice when `[H_i, x] = ⟨α, α_i^∨⟩ x` for
all `i`.  This file proves the formula (70) of Habiro and Lê for all such elements.

## Main result

* `Checks.DiagonalPart.mul_tmul_mul_inv`: `D (x ⊗̂ y) D⁻¹ = x K_β ⊗̂ K_α y` for elements `x`, `y` of
  the degrees `α`, `β`.
-/

namespace Checks.DiagonalPart

open PowerSeries QuantumGroup UhB

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  {C : CartanDatum I} {t : k⟦X⟧}

/-- For the degree `α` in the root lattice, the Cartan element `∑_j (∑_i d_i c_ij d_j ν_i) H_j` at
`ν_i = ⟨α, α_i^∨⟩` is `H_α`. -/
theorem sum_smul_H (hC : C.IsFiniteType) (α : I →₀ ℤ) :
    ∑ j, (PowerSeries.C (algebraMap ℚ k (∑ i, C.d i * rMatrix.invPairing C i j * C.d j *
      (C.toWeight α i : ℚ))) : k⟦X⟧) • H k C t j = rootH k C t α := by
  have h : ∀ j, ∑ i, (C.d i : ℚ) * rMatrix.invPairing C i j * C.d j * (C.toWeight α i : ℚ) =
      ((α j * C.d j : ℤ) : ℚ) := fun j => by
    have e : ∀ i, (C.d i : ℚ) * rMatrix.invPairing C i j * C.d j * (C.toWeight α i : ℚ) =
        ∑ l, C.d j * α l * (C.d i * rMatrix.invPairing C i j * C.cartan i l) := fun i => by
      rw [CartanDatum.toWeight_apply, Int.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by push_cast; ring
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_comm,
      Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm]
    simp_rw [rMatrix.sum_invPairing_mul_cartan hC.isUnit_det_pairing j]
    rw [Finset.sum_eq_single j (fun l _ hl => by rw [if_neg hl.symm, mul_zero])
      fun h => absurd (Finset.mem_univ j) h, if_pos rfl]
    push_cast
    ring
  rw [rootH_eq_sum_zsmul_H, Finsupp.sum_fintype _ _ fun i => by rw [zero_mul, zero_smul]]
  exact Finset.sum_congr rfl fun j _ => by
    rw [h, map_intCast, map_intCast, Int.cast_smul_eq_zsmul]

/-- If `x` has the degree `α`, then `D (x ⊗̂ 1) = (x ⊗̂ K_α) D`. -/
theorem mul_tmul_one (hC : C.IsFiniteType) {α : I →₀ ℤ} {x : UhB k C t}
    (hx : ∀ i, H k C t i * x - x * H k C t i = C.toWeight α i • x) :
    (diagonalPart k C t hC).val * Hadic.tmul k x 1 =
      Hadic.tmul k x (rootK k C t α : UhB k C t) * (diagonalPart k C t hC).val := by
  have h := rMatrix.cartanExponent_mul_tmul_one k C t hx
  rw [sum_smul_H hC] at h
  have h1 := cartan_mul_tmul_one_of_cartanExponent k C t t (fun i => by
    rw [rootH_eq_sum_zsmul_H]
    exact Commute.sum_right _ _ _ fun j _ =>
      (show Commute (H k C t i) (H k C t j) from H_mul_H k C t i j).smul_right _) h
  rwa [← cartanEval_exp_eq_exp, ← rootK_eq_cartanEval] at h1

/-- If `y` has the degree `β`, then `D (1 ⊗̂ y) = (K_β ⊗̂ y) D`. -/
theorem mul_one_tmul (hC : C.IsFiniteType) {β : I →₀ ℤ} {y : UhB k C t}
    (hy : ∀ i, H k C t i * y - y * H k C t i = C.toWeight β i • y) :
    (diagonalPart k C t hC).val * Hadic.tmul k 1 y =
      Hadic.tmul k (rootK k C t β : UhB k C t) y * (diagonalPart k C t hC).val := by
  have h := congrArg (Hadic.completedTensorComm k (UhB k C t) (UhB k C t)) (mul_tmul_one hC hy)
  have hD : Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (diagonalPart k C t hC).val =
      (diagonalPart k C t hC).val := completedTensorComm_cartan k C t t
  rwa [map_mul, map_mul, hD, Hadic.completedTensorComm_tmul, Hadic.completedTensorComm_tmul] at h

/-- Conjugation by the diagonal part `D` of the R-matrix: `D (x ⊗̂ y) D⁻¹ = x K_β ⊗̂ K_α y` for
elements `x`, `y` of the degrees `α`, `β` in the root lattice. -/
theorem mul_tmul_mul_inv (hC : C.IsFiniteType) {α β : I →₀ ℤ} {x y : UhB k C t}
    (hx : ∀ i, H k C t i * x - x * H k C t i = C.toWeight α i • x)
    (hy : ∀ i, H k C t i * y - y * H k C t i = C.toWeight β i • y) :
    (diagonalPart k C t hC).val * Hadic.tmul k x y * (diagonalPart k C t hC)⁻¹.val =
      Hadic.tmul k (x * rootK k C t β) (rootK k C t α * y) := by
  have e : Hadic.tmul k x y = Hadic.tmul k x 1 * Hadic.tmul k 1 y := by
    rw [Hadic.tmul_mul_tmul, mul_one, one_mul]
  rw [Units.mul_inv_eq_iff_eq_mul, e, ← mul_assoc, mul_tmul_one hC hx, mul_assoc,
    mul_one_tmul hC hy, ← mul_assoc, Hadic.tmul_mul_tmul]

end Checks.DiagonalPart
