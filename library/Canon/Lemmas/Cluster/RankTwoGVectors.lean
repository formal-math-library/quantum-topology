/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.GVector
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# The g-vectors of the first mutated variables of types `A₁` and `B₂`

With principal coefficients the mutated variable of type `A₁` is `(1 + t) / x` and has the
g-vector `-1`; in type `B₂` with `ε = (0, 2; -1, 0)` the variable mutated at the second label is
`(x₁ + t₂) / x₂`, with the g-vector `(1, -1)`.

## Main statements

* `Cluster.isGVector_rankOne_mutated`;
* `Cluster.isGVector_b2_mutated`.
-/

open MvPolynomial

namespace Cluster

/-- The mutated variable of type `A₁` has the g-vector `-1`. -/
theorem isGVector_rankOne_mutated :
    IsGVector (0 : Matrix (Fin 1) (Fin 1) ℤ)
      ((algebraMap (MvPolynomial (Fin 1 ⊕ Fin 1) ℚ) (FractionRing (MvPolynomial (Fin 1 ⊕ Fin 1) ℚ))
          (X (Sum.inr 0)) +
              1) / algebraMap (MvPolynomial (Fin 1 ⊕ Fin 1) ℚ) _ (X (Sum.inl 0))) ![-1] := by
  set F := FractionRing (MvPolynomial (Fin 1 ⊕ Fin 1) ℚ)
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 1 ⊕ Fin 1) ℚ) F
  have hne : (X (Sum.inr 0) + 1 : MvPolynomial (Fin 1 ⊕ Fin 1) ℚ) ≠ 0 := fun h => by
    simpa using congrArg (eval (0 : Fin 1 ⊕ Fin 1 → ℚ)) h
  refine ⟨div_ne_zero ?_ ((map_ne_zero_iff _ hinj).2 (X_ne_zero _)), X (Sum.inr 0) + 1,
    X (Sum.inl 0), 0, Pi.single 0 1, X_ne_zero _, ?_, isWeightedHomogeneous_X ℚ _ _, ?_, ?_⟩
  · rw [← map_one (algebraMap (MvPolynomial (Fin 1 ⊕ Fin 1) ℚ) F), ← map_add]
    exact (map_ne_zero_iff _ hinj).2 hne
  · refine IsWeightedHomogeneous.add ?_ (isWeightedHomogeneous_one ℚ _)
    have h := isWeightedHomogeneous_X ℚ (principalWeight (0 : Matrix (Fin 1) (Fin 1) ℤ)) (Sum.inr 0)
    have e : principalWeight (0 : Matrix (Fin 1) (Fin 1) ℤ) (Sum.inr 0) = 0 := by
      funext j
      simp [principalWeight]
    rwa [e] at h
  · rw [div_mul_cancel₀ _ ((map_ne_zero_iff _ hinj).2 (X_ne_zero _)), map_add, map_one]
  · funext j
    fin_cases j
    simp

/-- The variable of type `B₂` mutated at the second label has the g-vector `(1, -1)`. -/
theorem isGVector_b2_mutated :
    IsGVector (!![0, 2; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ)
      ((algebraMap (MvPolynomial (Fin 2 ⊕ Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2 ⊕ Fin 2) ℚ))
          (X (Sum.inr 1)) +
              algebraMap (MvPolynomial (Fin 2 ⊕ Fin 2) ℚ) _ (X (Sum.inl 0))) / algebraMap
              (MvPolynomial (Fin 2 ⊕ Fin 2) ℚ) _ (X (Sum.inl 1)))
      ![1, -1] := by
  set F := FractionRing (MvPolynomial (Fin 2 ⊕ Fin 2) ℚ)
  set ε : Matrix (Fin 2) (Fin 2) ℤ := !![0, 2; -1, 0] with hε
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2 ⊕ Fin 2) ℚ) F
  have hne : (X (Sum.inr 1) + X (Sum.inl 0) : MvPolynomial (Fin 2 ⊕ Fin 2) ℚ) ≠ 0 := fun h => by
    simpa using congrArg (eval (fun _ => (1 : ℚ))) h
  refine ⟨div_ne_zero ?_ ((map_ne_zero_iff _ hinj).2 (X_ne_zero _)), X (Sum.inr 1) + X (Sum.inl 0),
    X (Sum.inl 1), ![1, 0], Pi.single 1 1, X_ne_zero _, IsWeightedHomogeneous.add ?_ ?_,
    isWeightedHomogeneous_X ℚ _ _, ?_, ?_⟩
  · rw [← map_add]
    exact (map_ne_zero_iff _ hinj).2 hne
  · have e : principalWeight ε (Sum.inr 1) = ![1, 0] := by
      funext j
      fin_cases j <;> simp [principalWeight, hε]
    exact e ▸ isWeightedHomogeneous_X ℚ (principalWeight ε) (Sum.inr 1)
  · have e : principalWeight ε (Sum.inl 0) = ![1, 0] := by
      funext j
      fin_cases j <;> simp [principalWeight]
    exact e ▸ isWeightedHomogeneous_X ℚ (principalWeight ε) (Sum.inl 0)
  · rw [div_mul_cancel₀ _ ((map_ne_zero_iff _ hinj).2 (X_ne_zero _)), map_add]
  · funext j
    fin_cases j <;> simp

end Cluster
