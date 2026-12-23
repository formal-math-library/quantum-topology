import Canon.Lemmas.DerivedGeometry.EtaleLift.RegularSequence
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The square system of a standard étale presentation

For `g₁, …, gₙ` in `n` variables, the relations `t J - 1, g` as a square system in the variables
`t, x₁, …, xₙ`, numbered by `Fin (n + 1)`.  Its Jacobian determinant is the square of `J`, so it
is invertible wherever the system holds.

## Main definitions

* `DerivedGeometry.StandardEtale.system g`: the square system.

## Main results

* `DerivedGeometry.StandardEtale.exists_mul_det_sub_one_mem`: the Jacobian is invertible at the
  solutions modulo an ideal.
-/

open MvPolynomial

namespace DerivedGeometry.StandardEtale

universe u

variable {C : Type u} [CommRing C] {n : ℕ} (g : Fin n → MvPolynomial (Fin n) C)

/-- The relations `t J - 1, g`, with `t` the variable `0`. -/
noncomputable def system : Fin (n + 1) → MvPolynomial (Fin (n + 1)) C :=
  Fin.cons (X 0 * rename Fin.succ (jacobian g).det - 1) fun j => rename Fin.succ (g j)

/-- The system is the list of relations, renamed. -/
theorem rename_system (i : Fin (n + 1)) (hi : (i : ℕ) < (relations g).length) :
    rename (finSuccEquiv n) (system g i) = (relations g)[(i : ℕ)] := by
  have hs : (finSuccEquiv n ∘ Fin.succ : Fin n → Option (Fin n)) = some :=
    funext fun j => finSuccEquiv_succ j
  cases i using Fin.cases with
  | zero => simp [system, relations, inverter, lift, rename_rename, hs]
  | succ j => simp [system, relations, lift, rename_rename, hs]

/-- The first variable does not occur in a polynomial in the others. -/
theorem pderiv_zero_rename_succ (p : MvPolynomial (Fin n) C) :
    pderiv (0 : Fin (n + 1)) (rename Fin.succ p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp => simp [hp, pderiv_X_of_ne (Fin.succ_ne_zero i)]

/-- The Jacobian determinant of the system is the square of that of `g`. -/
theorem det_jacobian_system :
    (jacobian (system g)).det =
      rename Fin.succ (jacobian g).det * rename Fin.succ (jacobian g).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have h0 : ∀ j : Fin n, jacobian (system g) j.succ 0 = 0 := fun j => by
    simp [jacobian, system, pderiv_zero_rename_succ]
  have hmin : (jacobian (system g)).submatrix Fin.succ Fin.succ =
      (jacobian g).map (rename Fin.succ) := by
    ext j l
    simp [jacobian, system, pderiv_rename (Fin.succ_injective n)]
  have h00 : jacobian (system g) 0 0 = rename Fin.succ (jacobian g).det := by
    simp [jacobian, system, pderiv_zero_rename_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, h00, h0, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, hmin]
  rw [AlgHom.map_det]
  rfl

/-- **The Jacobian of the system is invertible at its solutions.** -/
theorem exists_mul_det_sub_one_mem {R : Type*} [CommRing R] (ρ : C →+* R) (N : Ideal R)
    (a : Fin (n + 1) → R) (ha : eval₂ ρ a (system g 0) ∈ N) :
    ∃ t : R, t * (Matrix.of fun l i => eval₂ ρ a (pderiv i (system g l))).det - 1 ∈ N := by
  have hdet : (Matrix.of fun l i => eval₂ ρ a (pderiv i (system g l))).det =
      eval₂Hom ρ a (jacobian (system g)).det := by
    rw [RingHom.map_det]
    rfl
  have h : a 0 * eval₂Hom ρ a (rename Fin.succ (jacobian g).det) - 1 ∈ N := by
    simpa [system] using ha
  refine ⟨a 0 * a 0, ?_⟩
  rw [hdet, det_jacobian_system, map_mul]
  convert Ideal.mul_mem_right (a 0 * eval₂Hom ρ a (rename Fin.succ (jacobian g).det) + 1) N h using 1
  ring

end DerivedGeometry.StandardEtale
