import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The classes with `C² = -1` as spin-rotation invariant Majorana systems

On two copies of `n` modes let `W` be the matrix of a particle-hole conjugation of square `-1`.
Then `[[0, -W], [W, 0]]` is one of square `1`, commuting with the spin generators
`[[0, -1], [1, 0]]` and `diag(i, -i)`, and the Hamiltonians that commute with both are the doubles
`diag(H, H)`.  So the classes C, CI and CII are D, BDI and DIII with these further generators.

## Main results

* `AltlandZirnbauer.spinDouble_iff`: the operators commuting with the generators.
* `AltlandZirnbauer.spinDouble_conjugation`: the doubled conjugation.
* `AltlandZirnbauer.spinDouble_charge_iff`: particle-hole symmetry of a double.
* `AltlandZirnbauer.spinDouble_time_iff`: time reversal of a double.
-/

namespace AltlandZirnbauer

open Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n] [Neg K]

/-- The operators commuting with both spin generators are the doubles. -/
theorem spinDouble_iff (X : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    (X * fromBlocks 0 (-1) 1 0 = fromBlocks 0 (-1) 1 0 * X ∧
      X * fromBlocks (Complex.I • 1) 0 0 (-Complex.I • 1) =
        fromBlocks (Complex.I • 1) 0 0 (-Complex.I • 1) * X) ↔
      ∃ H : Matrix n n ℂ, X = fromBlocks H 0 0 H := by
  refine ⟨fun ⟨h₁, h₂⟩ => ?_, ?_⟩
  · rw [← fromBlocks_toBlocks X, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at h₁ h₂
    have hI : ∀ z : ℂ, Complex.I * z = -(Complex.I * z) → z = 0 := fun z hz =>
      (mul_eq_zero.1 (CharZero.eq_neg_self_iff.1 hz)).resolve_left Complex.I_ne_zero
    have h12 : X.toBlocks₁₂ = 0 := by
      ext i j
      have e := congrFun₂ h₂.2.1 i j
      simp at e
      exact hI _ e.symm
    have h21 : X.toBlocks₂₁ = 0 := by
      ext i j
      have e := congrFun₂ h₂.2.2.1 i j
      simp at e
      exact hI _ e
    have h22 : X.toBlocks₂₂ = X.toBlocks₁₁ := by
      simpa [h12, h21] using h₁.2.2.1
    refine ⟨X.toBlocks₁₁, ?_⟩
    conv_lhs => rw [← fromBlocks_toBlocks X]
    rw [h12, h21, h22]
  · rintro ⟨H, rfl⟩
    simp [fromBlocks_multiply]

/-- Conjugation of square `-1` doubles to conjugation of square `1`, which commutes with the spin
generators. -/
theorem spinDouble_conjugation {W : Matrix n n ℂ} (hW : W * W.map (starRingEnd ℂ) = -1) :
    let M : Matrix (n ⊕ n) (n ⊕ n) ℂ := fromBlocks 0 (-W) W 0
    M * M.map (starRingEnd ℂ) = 1 ∧
      M * (fromBlocks 0 (-1) 1 0 : Matrix (n ⊕ n) (n ⊕ n) ℂ).map (starRingEnd ℂ) =
        fromBlocks 0 (-1) 1 0 * M ∧
      M * (fromBlocks (Complex.I • 1) 0 0 (-Complex.I • 1) : Matrix (n ⊕ n) (n ⊕ n) ℂ).map
          (starRingEnd ℂ) = fromBlocks (Complex.I • 1) 0 0 (-Complex.I • 1) * M := by
  intro M
  have hmap : ∀ A : Matrix n n ℂ, (-A).map (starRingEnd ℂ) = -A.map (starRingEnd ℂ) :=
    fun A => Matrix.map_neg _ (map_neg _) A
  have hsm : ∀ c : ℂ, (c • (1 : Matrix n n ℂ)).map (starRingEnd ℂ) = starRingEnd ℂ c • 1 :=
    fun c => by ext i j; rcases eq_or_ne i j with rfl | h <;> simp [*]
  refine ⟨?_, ?_, ?_⟩
  · simp [M, fromBlocks_map, fromBlocks_multiply, hmap, hW, ← fromBlocks_one]
  · simp [M, fromBlocks_map, fromBlocks_multiply, hmap]
  · simp [M, fromBlocks_map, fromBlocks_multiply, hmap, hsm]

/-- A double has particle-hole symmetry for the doubled conjugation exactly if the family has it
for the conjugation of square `-1`. -/
theorem spinDouble_charge_iff (H : K → Matrix n n ℂ) (W : Matrix n n ℂ) :
    (∀ k, fromBlocks 0 (-W) W 0 * (fromBlocks (H k) 0 0 (H k)).map (starRingEnd ℂ) =
        -(fromBlocks (H (-k)) 0 0 (H (-k)) * fromBlocks 0 (-W) W 0)) ↔
      ∀ k, W * (H k).map (starRingEnd ℂ) = -(H (-k) * W) := by
  simp [fromBlocks_map, fromBlocks_multiply, fromBlocks_neg, neg_eq_iff_eq_neg]

/-- A double has the doubled time reversal exactly if the family has time reversal `U`, and the
doubled operator commutes with the doubled conjugation when `U` commutes with `W`. -/
theorem spinDouble_time_iff (H : K → Matrix n n ℂ) (U W : Matrix n n ℂ) :
    ((∀ k, fromBlocks U 0 0 U * (fromBlocks (H k) 0 0 (H k)).map (starRingEnd ℂ) =
        fromBlocks (H (-k)) 0 0 (H (-k)) * fromBlocks U 0 0 U) ↔
      ∀ k, U * (H k).map (starRingEnd ℂ) = H (-k) * U) ∧
    (U * W.map (starRingEnd ℂ) = W * U.map (starRingEnd ℂ) →
      fromBlocks U 0 0 U * (fromBlocks 0 (-W) W 0).map (starRingEnd ℂ) =
        fromBlocks 0 (-W) W 0 * (fromBlocks U 0 0 U).map (starRingEnd ℂ)) := by
  have hmap : ∀ A : Matrix n n ℂ, (-A).map (starRingEnd ℂ) = -A.map (starRingEnd ℂ) :=
    fun A => Matrix.map_neg _ (map_neg _) A
  constructor
  · simp [fromBlocks_map, fromBlocks_multiply]
  · intro h
    simp [fromBlocks_map, fromBlocks_multiply, hmap, h]

end AltlandZirnbauer
