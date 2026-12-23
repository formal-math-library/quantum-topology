import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tensor powers of matrices with two rows

The tensor power of a two by two matrix acts on the functions from `Fin m` to `Fin 2`. We decompose
the maps between two such powers by their weights for the diagonal matrices.
-/

open Matrix

namespace ComplementaryLemmas.ReductiveEnvelope

variable {R : Type*} [CommRing R]

/-- The `m`-th tensor power of a two by two matrix. -/
def power (g : Matrix (Fin 2) (Fin 2) R) (m : ℕ) : Matrix (Fin m → Fin 2) (Fin m → Fin 2) R :=
  fun s' s => ∏ i, g (s' i) (s i)

/-- The tensor power of the identity. -/
theorem power_one (m : ℕ) : power (1 : Matrix (Fin 2) (Fin 2) R) m = 1 := by
  ext s' s
  rw [power, Matrix.one_apply]
  split_ifs with h
  · subst h
    exact Finset.prod_eq_one fun i _ => Matrix.one_apply_eq _
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

/-- Tensor powers are multiplicative. -/
theorem power_mul (g h : Matrix (Fin 2) (Fin 2) R) (m : ℕ) :
    power (g * h) m = power g m * power h m := by
  ext s' s
  simp only [power, Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.prod_mul_distrib]

/-- Tensor powers and transposition. -/
theorem power_transpose (g : Matrix (Fin 2) (Fin 2) R) (m : ℕ) : power gᵀ m = (power g m)ᵀ := rfl

/-- Tensor powers and maps of rings. -/
theorem power_map {S : Type*} [CommRing S] (φ : R →+* S) (g : Matrix (Fin 2) (Fin 2) R) (m : ℕ) :
    (power g m).map φ = power (g.map φ) m := by
  ext s' s
  simp [power, map_prod]

/-- The upper unitriangular matrix with entry `t`. -/
def upper (t : R) : Matrix (Fin 2) (Fin 2) R := !![1, t; 0, 1]

/-- The lower unitriangular matrix with entry `t`. -/
def lower (t : R) : Matrix (Fin 2) (Fin 2) R := !![1, 0; t, 1]

/-- The group law of the upper unitriangular matrices. -/
theorem upper_mul (s t : R) : upper s * upper t = upper (s + t) := by
  simp [upper, add_comm]

/-- The group law of the lower unitriangular matrices. -/
theorem lower_mul (s t : R) : lower s * lower t = lower (s + t) := by
  simp [lower]

/-- The identity is upper unitriangular. -/
theorem upper_zero : upper (0 : R) = 1 := by
  rw [upper, Matrix.one_fin_two]

/-- The identity is lower unitriangular. -/
theorem lower_zero : lower (0 : R) = 1 := by
  rw [lower, Matrix.one_fin_two]

/-- The transpose of an upper unitriangular matrix. -/
theorem upper_transpose (t : R) : (upper t)ᵀ = lower t := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- A map between tensor powers is equivariant for `g`. -/
def Commutes {m n : ℕ} (F : Matrix (Fin n → Fin 2) (Fin m → Fin 2) R)
    (g : Matrix (Fin 2) (Fin 2) R) : Prop :=
  F * power g m = power g n * F

end ComplementaryLemmas.ReductiveEnvelope
