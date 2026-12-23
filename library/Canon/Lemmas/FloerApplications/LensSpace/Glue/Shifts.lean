/-
Correction-term shifts of a positive lattice along a line of discriminant classes.
-/
import Canon.Lemmas.Greene.CorrectionTerms
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Shifts along a line of classes

For a symmetric integer matrix `G` of determinant `p` and characteristic covectors `ξ₀ + 2 i ν`,
`FarFloer.LensSpace.HasShifts` says that the greatest shift `(n - ξ G⁻¹ ξ) / 4` in the class of
`ξ₀ + 2 i ν` is that of the lens space `L(p, 1)` less `2 V`, as the surgery formula says.  From this
alone `ν G⁻¹ ν + 1 / p` is an integer and the class of `ξ₀` is the one with pairing `-p` in the
unimodular lattice `fromBlocks G ν ν m`.

## Main definitions

* `FarFloer.LensSpace.invPairing`: the pairing of covectors by `G⁻¹`.
* `FarFloer.LensSpace.shiftSet`, `FarFloer.LensSpace.HasShifts`.

## Main results

* `FarFloer.LensSpace.HasShifts.exists_glueInt`: the integrality at the first three classes.
-/

open Matrix Finset

namespace FarFloer.LensSpace

variable {n : ℕ}

/-- The pairing of two covectors for the inverse of a Gram matrix. -/
noncomputable def invPairing (G : Matrix (Fin n) (Fin n) ℤ) (ξ η : Fin n → ℤ) : ℚ :=
  (fun j => (ξ j : ℚ)) ⬝ᵥ (G.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ fun j => (η j : ℚ)

/-- The shifts of the covectors of the class of `ξ`. -/
noncomputable def shiftSet (G : Matrix (Fin n) (Fin n) ℤ) (ξ : Fin n → ℤ) : Set ℚ :=
  {r | ∃ z : Fin n → ℤ,
    r = ((n : ℚ) - invPairing G (ξ + (2 : ℤ) • (G *ᵥ z)) (ξ + (2 : ℤ) • (G *ᵥ z))) / 4}

/-- The greatest shifts along the classes `ξ₀ + 2 i ν` are those of `L(p, 1)` less `2 V`. -/
structure HasShifts (G : Matrix (Fin n) (Fin n) ℤ) (p : ℕ) (ν ξ₀ : Fin n → ℤ) (V : ℕ → ℕ) :
    Prop where
  /-- The covector `ξ₀` is characteristic. -/
  even_add_diag : ∀ j, Even (ξ₀ j + G j j)
  /-- The greatest shift in each class. -/
  isGreatest : ∀ i : ℕ, i ≤ p → IsGreatest (shiftSet G (ξ₀ + (2 * (i : ℤ)) • ν))
    (((2 * (i : ℚ) - p) ^ 2 / p - 1) / 4 - 2 * V (min i (p - i)))

variable {G : Matrix (Fin n) (Fin n) ℤ}

/-- The pairing is additive in the second covector. -/
theorem invPairing_add_right (ξ η η' : Fin n → ℤ) :
    invPairing G ξ (η + η') = invPairing G ξ η + invPairing G ξ η' := by
  simp only [invPairing, Pi.add_apply, Int.cast_add]
  rw [← dotProduct_add, ← mulVec_add]
  rfl

/-- The pairing is linear in the second covector. -/
theorem invPairing_smul_right (a : ℤ) (ξ η : Fin n → ℤ) :
    invPairing G ξ (a • η) = a * invPairing G ξ η := by
  simp only [invPairing, Pi.smul_apply, smul_eq_mul, Int.cast_mul]
  rw [← smul_eq_mul, ← dotProduct_smul, ← mulVec_smul]
  rfl

/-- The pairing is symmetric. -/
theorem invPairing_comm (hG : G.IsSymm) (ξ η : Fin n → ℤ) :
    invPairing G ξ η = invPairing G η ξ := by
  have h : ((G.map (Int.cast : ℤ → ℚ))⁻¹).IsSymm := by
    rw [IsSymm, transpose_nonsing_inv, ← transpose_map, hG.eq]
  simp only [invPairing]
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, h.eq]

/-- The pairing with a covector in the image of `G` is the evaluation. -/
theorem invPairing_mulVec_right (hdet : G.det ≠ 0) (ξ z : Fin n → ℤ) :
    invPairing G ξ (G *ᵥ z) = ((ξ ⬝ᵥ z : ℤ) : ℚ) := by
  have hu : IsUnit (G.map (Int.cast : ℤ → ℚ)).det := by
    rw [← Int.cast_det, isUnit_iff_ne_zero, Int.cast_ne_zero]
    exact hdet
  have h : (fun j => ((G *ᵥ z) j : ℚ)) = G.map (Int.cast : ℤ → ℚ) *ᵥ fun j => (z j : ℚ) := by
    funext j
    simp [mulVec, dotProduct]
  rw [invPairing, h, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  simp [dotProduct]

/-- The square of a sum. -/
theorem invPairing_add_smul_self (hG : G.IsSymm) (a : ℤ) (ξ η : Fin n → ℤ) :
    invPairing G (ξ + a • η) (ξ + a • η) =
      invPairing G ξ ξ + 2 * a * invPairing G ξ η + (a : ℚ) ^ 2 * invPairing G η η := by
  rw [invPairing_add_right, invPairing_smul_right, invPairing_comm hG (ξ + a • η) ξ,
    invPairing_comm hG (ξ + a • η) η, invPairing_add_right, invPairing_smul_right,
    invPairing_add_right, invPairing_smul_right, invPairing_comm hG η ξ]
  ring

/-- A form of a symmetric matrix is, modulo two, the linear form of its diagonal. -/
theorem even_dotProduct_add_dotProduct_mulVec (hG : G.IsSymm) {ξ : Fin n → ℤ}
    (hξ : ∀ j, Even (ξ j + G j j)) (z : Fin n → ℤ) : Even (ξ ⬝ᵥ z + z ⬝ᵥ G *ᵥ z) := by
  let L : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => if j < i then G i j else 0
  have hsplit : G = diagonal (fun j => G j j) + L + Lᵀ := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [L, h, h.ne, h.not_gt, hG.apply i j]
    · simp [L]
    · simp [L, h, h.ne', h.not_gt]
  have hT : z ⬝ᵥ Lᵀ *ᵥ z = z ⬝ᵥ L *ᵥ z := by
    rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec]
  conv => arg 1; arg 2; rw [hsplit]
  rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, hT, add_assoc, ← add_assoc]
  refine Even.add ?_ ⟨_, rfl⟩
  simp only [dotProduct, mulVec_diagonal, ← sum_add_distrib]
  refine sum_induction _ Even (fun _ _ => Even.add) Even.zero fun j _ => ?_
  have e : ξ j * z j + z j * (G j j * z j) =
      (ξ j + G j j) * z j + G j j * ((z j - 1) * ((z j - 1) + 1)) := by ring
  rw [e]
  exact ((hξ j).mul_right _).add ((Int.even_mul_succ_self _).mul_left _)

/-- Shifting a characteristic covector by twice a vector of the lattice changes its square by a
multiple of eight. -/
theorem exists_invPairing_shift (hG : G.IsSymm) (hdet : G.det ≠ 0) {ξ : Fin n → ℤ}
    (hξ : ∀ j, Even (ξ j + G j j)) (z : Fin n → ℤ) :
    ∃ k : ℤ, invPairing G (ξ + (2 : ℤ) • (G *ᵥ z)) (ξ + (2 : ℤ) • (G *ᵥ z)) =
      invPairing G ξ ξ + 8 * k := by
  obtain ⟨k, hk⟩ := even_dotProduct_add_dotProduct_mulVec hG hξ z
  refine ⟨k, ?_⟩
  rw [invPairing_add_smul_self hG, invPairing_mulVec_right hdet, invPairing_mulVec_right hdet,
    dotProduct_comm (G *ᵥ z)]
  qify at hk
  push_cast
  linarith

variable {p : ℕ} {ν ξ₀ : Fin n → ℤ} {V : ℕ → ℕ}

namespace HasShifts

/-- The covectors of the line are characteristic. -/
theorem even_add_diag_line (h : HasShifts G p ν ξ₀ V) (i : ℤ) (j : Fin n) :
    Even ((ξ₀ + (2 * i) • ν) j + G j j) := by
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_right_comm, mul_assoc]
  exact (h.even_add_diag j).add (even_two_mul _)

/-- The squares along the line are, modulo eight, those of `L(p, 1)`. -/
theorem exists_line_square (h : HasShifts G p ν ξ₀ V) (hG : G.IsSymm) (hdet : G.det ≠ 0) {i : ℕ}
    (hi : i ≤ p) : ∃ k : ℤ, invPairing G ξ₀ ξ₀ + 4 * i * invPairing G ξ₀ ν +
      4 * (i : ℚ) ^ 2 * invPairing G ν ν + (2 * (i : ℚ) - p) ^ 2 / p = n + 1 + 8 * k := by
  obtain ⟨z, hz⟩ := (h.isGreatest i hi).1
  obtain ⟨k, hk⟩ := exists_invPairing_shift hG hdet (h.even_add_diag_line i) z
  rw [hk, invPairing_add_smul_self hG] at hz
  push_cast at hz
  exact ⟨V (min i (p - i)) - k, by push_cast; linarith⟩

/-- The linking number of `ν` is `-1 / p` modulo one and `ξ₀` pairs with it to an integer of the
parity of one more than this sum. -/
theorem exists_glueInt (h : HasShifts G p ν ξ₀ V) (hG : G.IsSymm) (hdet : G.det ≠ 0)
    (hp : 2 ≤ p) : ∃ m s : ℤ, invPairing G ν ν + 1 / p = m ∧ invPairing G ξ₀ ν = s + 1 ∧
      Even (s + m) := by
  obtain ⟨k₀, h₀⟩ := h.exists_line_square hG hdet (i := 0) (Nat.zero_le _)
  obtain ⟨k₁, h₁⟩ := h.exists_line_square hG hdet (i := 1) (by omega)
  obtain ⟨k₂, h₂⟩ := h.exists_line_square hG hdet (i := 2) hp
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e : ∀ i : ℚ, (2 * i - p) ^ 2 / p = p - 4 * i + 4 * i ^ 2 * (1 / p) := fun i => by
    field_simp; ring
  rw [e] at h₀ h₁ h₂
  push_cast at h₀ h₁ h₂
  refine ⟨k₀ - 2 * k₁ + k₂, 2 * (k₁ - k₀) - (k₀ - 2 * k₁ + k₂), ?_, ?_, k₁ - k₀, by ring⟩
  · push_cast; linarith
  · push_cast; linarith

end HasShifts

end FarFloer.LensSpace
