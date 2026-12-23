/-
Forms on the weights of the simple factors of a group of the standing assumption at a root of unity.
-/
import Canon.ChainFactorization.RootOfUnityAssumption
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Int.Basic

/-!
# Forms on the factors of an allowed product

On a simple factor of a group of the standing assumption at a root of unity of order `ℓ` the form
that the roots fix is integral after multiplication by the Cartan determinant, which is prime to `ℓ`.
On a general linear factor the symmetrizers have one common value.

## Main results

* `ChainFactorization.exists_form_of_isSimpleFactor`: the form of a simple factor.
* `ChainFactorization.exists_d_eq_of_isGLFactor`: the symmetrizers of a general linear factor.
-/

open QuantumGroup

namespace ChainFactorization

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- An integer prime to `ℓ` as natural numbers is coprime to it in `ℤ`. -/
theorem isCoprime_order_of_coprime {a : ℤ} (h : (orderOf q).Coprime a.natAbs) :
    IsCoprime (orderOf q : ℤ) a :=
  Int.isCoprime_iff_nat_coprime.2 (by simpa using h)

/-- The odd order of `q` may be cancelled against `2`. -/
theorem dvd_of_dvd_two_mul (hG : G.IsFrobeniusOrder q) {a : ℤ}
    (h : (orderOf q : ℤ) ∣ 2 * a) : (orderOf q : ℤ) ∣ a :=
  (isCoprime_order_of_coprime (a := 2) (by simpa using hG.odd.coprime_two_right)).dvd_of_dvd_mul_left
    h

/-- In a general linear factor the symmetrizers have one common value. -/
theorem exists_d_eq_of_isGLFactor {n : ℕ} {P : Submodule ℤ Λ} {S : Set I}
    (ε : Module.Basis (Fin n) ℤ P) (e : Fin (n - 1) ≃ S)
    (he : ∀ p : Fin (n - 1), G.root (e p) = (ε ⟨p, by omega⟩ : Λ) - ε ⟨p + 1, by omega⟩ ∧
      ∀ a, G.coroot (e p) (ε a) = (if a = ⟨p, by omega⟩ then 1 else 0) -
        if a = ⟨p + 1, by omega⟩ then 1 else 0)
    (hG : G.IsFrobeniusOrder q) :
    ∃ c : ℕ, (orderOf q).Coprime c ∧ ∀ p, G.cartan.d (e p) = c := by
  by_cases hn : n - 1 = 0
  · exact ⟨1, Nat.coprime_one_right _, fun p => absurd p.2 (by omega)⟩
  refine ⟨G.cartan.d (e ⟨0, by omega⟩), hG.coprime _, fun p => ?_⟩
  obtain ⟨p, hp⟩ := p
  induction p with
  | zero => rfl
  | succ k ih =>
    have hk : k < n - 1 := by omega
    rw [← ih hk]
    have hsymm := G.cartan.symm (e ⟨k, hk⟩ : I) (e ⟨k + 1, hp⟩)
    have h1 : G.cartan.cartan (e ⟨k, hk⟩) (e ⟨k + 1, hp⟩) = -1 := by
      rw [← G.coroot_root, (he ⟨k + 1, hp⟩).1, map_sub, (he ⟨k, hk⟩).2, (he ⟨k, hk⟩).2]
      simp [Fin.ext_iff]
      omega
    have h2 : G.cartan.cartan (e ⟨k + 1, hp⟩) (e ⟨k, hk⟩) = -1 := by
      rw [← G.coroot_root, (he ⟨k, hk⟩).1, map_sub, (he ⟨k + 1, hp⟩).2, (he ⟨k + 1, hp⟩).2]
      simp [Fin.ext_iff]
      omega
    rw [h1, h2] at hsymm
    simpa using hsymm.symm

open Matrix in
/-- For a symmetrised square matrix of nonzero determinant, `diag(d) adj(A)` is symmetric. -/
theorem isSymm_diagonal_mul_adjugate {T : Type*} [Fintype T] [DecidableEq T] {A : Matrix T T ℤ}
    {d : T → ℤ} (hA : ∀ a b, d a * A a b = d b * A b a) (hdet : A.det ≠ 0) :
    (Matrix.diagonal d * A.adjugate).IsSymm := by
  set P : Matrix T T ℤ := Matrix.diagonal d with hP
  have hPA : P * A = Aᵀ * P := by
    ext a b
    rw [hP, diagonal_mul, mul_diagonal, transpose_apply, hA, mul_comm]
  have h1 : P * A.adjugate * A = A.det • P := by
    rw [Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one]
  have h2 : (P * A.adjugate)ᵀ * A = A.det • P := by
    rw [transpose_mul, hP, diagonal_transpose, ← hP, adjugate_transpose, Matrix.mul_assoc, hPA,
      ← Matrix.mul_assoc, adjugate_mul, det_transpose, Matrix.smul_mul, Matrix.one_mul]
  refine smul_right_injective (Matrix T T ℤ) hdet ?_
  calc A.det • (P * A.adjugate)ᵀ = (P * A.adjugate)ᵀ * (A * A.adjugate) := by
        rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
    _ = P * A.adjugate * (A * A.adjugate) := by
        rw [← Matrix.mul_assoc, h2, ← h1, Matrix.mul_assoc]
    _ = A.det • (P * A.adjugate) := by rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one]

/-- The form of a simple factor. -/
theorem exists_form_of_isSimpleFactor (hG : G.IsFrobeniusOrder q) {P : Submodule ℤ Λ} {S : Set I}
    (h : IsSimpleFactor G (orderOf q) P S) :
    ∃ (N : ℤ) (B : P →ₗ[ℤ] P →ₗ[ℤ] ℤ), IsCoprime (orderOf q : ℤ) N ∧
      (∀ x y, B x y = B y x) ∧
      ∀ i ∈ S, ∀ (hi : G.root i ∈ P) (x : P),
        B x ⟨G.root i, hi⟩ = N * (G.cartan.d i * G.coroot i x) := by
  classical
  obtain ⟨-, -, -, hdet⟩ := h
  obtain ⟨T, rfl⟩ : ∃ T : Finset I, ↑T = S := ⟨S.toFinset, Set.coe_toFinset S⟩
  set A : Matrix T T ℤ := G.cartan.cartan.submatrix (↑) (↑) with hA
  have hN : IsCoprime (orderOf q : ℤ) A.det := isCoprime_order_of_coprime (hdet T rfl)
  have hne : A.det ≠ 0 := fun h0 => by
    have h1 := hdet T rfl
    rw [show (G.cartan.cartan.submatrix ((↑) : T → I) ((↑) : T → I)).det = 0 from h0,
      Int.natAbs_zero, Nat.coprime_zero_right] at h1
    exact absurd h1 (by have := hG.one_lt; omega)
  set M : Matrix T T ℤ := Matrix.diagonal (fun a : T => (G.cartan.d a : ℤ)) * A.adjugate with hM
  have hMs : ∀ a b, M b a = M a b := fun a b =>
    (isSymm_diagonal_mul_adjugate (A := A) (d := fun a : T => (G.cartan.d a : ℤ))
      (fun a b => G.cartan.symm a b) hne).apply a b
  let B : P →ₗ[ℤ] P →ₗ[ℤ] ℤ :=
    LinearMap.mk₂ ℤ (fun x y => ∑ a : T, ∑ b : T, M a b * (G.coroot a x * G.coroot b y))
      (fun x x' y => by simp [add_mul, Finset.sum_add_distrib, mul_add])
      (fun r x y => by simp [map_zsmul, Finset.mul_sum, mul_left_comm, mul_assoc])
      (fun x y y' => by simp [mul_add, Finset.sum_add_distrib])
      (fun r x y => by simp [map_zsmul, Finset.mul_sum, mul_left_comm])
  have hBxy : ∀ x y : P,
      B x y = ∑ a : T, ∑ b : T, M a b * (G.coroot a x * G.coroot b y) := fun x y => rfl
  refine ⟨A.det, B, hN, fun x y => ?_, fun i hi hi' x => ?_⟩
  · rw [hBxy, hBxy]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hMs, mul_comm (G.coroot b _)]
  · have h1 : ∀ a : T, ∑ b : T, M a b * (G.coroot a x * G.coroot b (G.root i)) =
        G.coroot a x * (M * A) a ⟨i, hi⟩ := fun a => by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [G.coroot_root, hA, Matrix.submatrix_apply]
      ring
    have h2 : M * A = A.det • Matrix.diagonal (fun a : T => (G.cartan.d a : ℤ)) := by
      rw [hM, Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one]
    rw [hBxy]
    simp only [h1, h2, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ⟨i, hi⟩ (fun a _ ha => by
        rw [Matrix.diagonal_apply_ne _ ha, mul_zero, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), Matrix.diagonal_apply_eq]
    ring

end ChainFactorization
