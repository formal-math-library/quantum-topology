/-
The block computations behind the perturbation identity.
-/
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Block computations for one arc and for two matchings side by side

Identities between matrices of two or three blocks with entries in a ring in which every element
is its own negative.  They are the computations in the induction that proves the perturbation
identity of a noncrossing matching: `τ` stands for an arc from the first block to the last, `τ'`
for its reverse, `K` and `G` for the chains and the side matrix of the inner matching, `U`, `V`,
`M`, `Y` for data between the blocks.

## Main results

* `BorderedFloer.CurveFloer.arc_square`, `BorderedFloer.CurveFloer.arc_lower`,
  `BorderedFloer.CurveFloer.arc_contraction`: one arc.
* `BorderedFloer.CurveFloer.split_contraction`: two matchings side by side.
-/

open Matrix

namespace BorderedFloer.CurveFloer

variable {A : Type*} [Ring A]

/-- The chains of a matching inside one arc, as blocks. -/
theorem arc_chain (T X U V M K τ' : A) (hK : K = T + T * X * K) :
    (!![0, 0, 0; 0, K, 0; τ', 0, 0] : Matrix (Fin 3) (Fin 3) A) =
      !![0, 0, 0; 0, T, 0; τ', 0, 0] +
        !![0, 0, 0; 0, T, 0; τ', 0, 0] * !![0, 0, 0; U, X, 0; M, V, 0] *
          !![0, 0, 0; 0, K, 0; τ', 0, 0] := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [← hK]

/-- The side matrix of a matching inside one arc, as blocks. -/
theorem arc_side (R X U V M K τ τ' : A) :
    (!![0, τ * (V * K), τ;
        0, R + K * X * R + R * X * K + K * X * R * X * K + K * (U * (τ * (V * K))), K * (U * τ);
        0, 0, 0] : Matrix (Fin 3) (Fin 3) A) =
      !![0, 0, τ; 0, R, 0; 0, 0, 0] +
        !![0, 0, 0; 0, K, 0; τ', 0, 0] * !![0, 0, 0; U, X, 0; M, V, 0] *
          !![0, 0, τ; 0, R, 0; 0, 0, 0] +
        !![0, 0, τ; 0, R, 0; 0, 0, 0] * !![0, 0, 0; U, X, 0; M, V, 0] *
          !![0, 0, 0; 0, K, 0; τ', 0, 0] +
        !![0, 0, 0; 0, K, 0; τ', 0, 0] * !![0, 0, 0; U, X, 0; M, V, 0] *
          !![0, 0, τ; 0, R, 0; 0, 0, 0] * !![0, 0, 0; U, X, 0; M, V, 0] *
          !![0, 0, 0; 0, K, 0; τ', 0, 0] := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [mul_assoc, add_mul]
  abel

variable {D U V M K τ τ' W J G el er : A}

/-- The square of the differential of a matching inside one arc, as blocks. -/
theorem arc_square (hKK : K * K = 0) :
    (!![τ * M + τ * (V * (K * U)), τ * (V + V * (K * D)), 0;
        D * U + K * (U * (τ * (V * K))) * U + K * (U * (τ * M)),
          D * D + ((U + D * (K * U)) * (τ * (V * K)) + K * (U * (τ * (V + V * (K * D))))),
          (U + D * (K * U)) * τ;
        V * U, M * (τ * (V * K)) + V * D + V * (K * (U * (τ * (V * K)))),
          M * τ + V * (K * (U * τ))] : Matrix (Fin 3) (Fin 3) A) =
      !![0, τ * (V * K), τ; U, D + K * (U * (τ * (V * K))), K * (U * τ); M, V, 0] *
        !![0, τ * (V * K), τ; U, D + K * (U * (τ * (V * K))), K * (U * τ); M, V, 0] := by
  have hKK' : ∀ Z, K * (K * Z) = 0 := fun Z => by rw [← mul_assoc, hKK, zero_mul]
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [mul_assoc, add_mul, mul_add, hKK'] <;> abel

/-- The products with the lower part of the square for one arc, as blocks. -/
theorem arc_lower (hKK : K * K = 0) (hKJ : K * J = 0) (hJK : J * K = 0) :
    (!![0, τ * (V * (D * K) + V * (K * (W * K))), 0;
        0, K * W * G + G * W * K + ((K * (D * U) + K * (W * (K * U))) * (τ * (V * K)) +
            K * (U * (τ * (V * (D * K) + V * (K * (W * K)))))),
          (K * (D * U) + K * (W * (K * U))) * τ;
        0, 0, 0] : Matrix (Fin 3) (Fin 3) A) =
      !![0, 0, 0; 0, K, 0; τ', 0, 0] *
          !![0, 0, 0; D * U + K * (U * (τ * (V * K))) * U + K * (U * (τ * M)), W + J, 0;
            V * U, M * (τ * (V * K)) + V * D + V * (K * (U * (τ * (V * K)))), 0] *
          !![0, τ * (V * K), τ; 0, G + K * (U * (τ * (V * K))), K * (U * τ); 0, 0, 0] +
        !![0, τ * (V * K), τ; 0, G + K * (U * (τ * (V * K))), K * (U * τ); 0, 0, 0] *
          !![0, 0, 0; D * U + K * (U * (τ * (V * K))) * U + K * (U * (τ * M)), W + J, 0;
            V * U, M * (τ * (V * K)) + V * D + V * (K * (U * (τ * (V * K)))), 0] *
          !![0, 0, 0; 0, K, 0; τ', 0, 0] := by
  have hKK' : ∀ Z, K * (K * Z) = 0 := fun Z => by rw [← mul_assoc, hKK, zero_mul]
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [mul_assoc, add_mul, mul_add, hKK, hKK', hKJ, hJK] <;> abel

/-- The contraction of the differential for one arc, as blocks. -/
theorem arc_contraction (h2 : ∀ x : A, x + x = 0) (hKK : K * K = 0) (hττ' : τ * τ' = el)
    (hτ'τ : τ' * τ = er) (hU : U * el = U) (hV : er * V = V) :
    (!![el, 0, 0; 0, D * K + K * D, 0; 0, 0, er] : Matrix (Fin 3) (Fin 3) A) =
      !![0, τ * (V * K), τ; U, D + K * (U * (τ * (V * K))), K * (U * τ); M, V, 0] *
          !![0, 0, 0; 0, K, 0; τ', 0, 0] +
        !![0, 0, 0; 0, K, 0; τ', 0, 0] *
          !![0, τ * (V * K), τ; U, D + K * (U * (τ * (V * K))), K * (U * τ); M, V, 0] := by
  have hKK' : ∀ Z, K * (K * Z) = 0 := fun Z => by rw [← mul_assoc, hKK, zero_mul]
  have hτVK : τ' * (τ * (V * K)) = V * K := by
    rw [← mul_assoc τ', hτ'τ, ← mul_assoc er, hV]
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [mul_assoc, add_mul, mul_add, hKK, hKK', hττ',
      hτ'τ, hU, hτVK, h2]

/-- The chains of two matchings side by side, as blocks. -/
theorem split_chain (T₁ T₂ X₁ X₂ Y K₁ K₂ : A) (h₁ : K₁ = T₁ + T₁ * X₁ * K₁)
    (h₂ : K₂ = T₂ + T₂ * X₂ * K₂) :
    (!![K₁, 0; K₂ * (Y * K₁), K₂] : Matrix (Fin 2) (Fin 2) A) =
      !![T₁, 0; 0, T₂] + !![T₁, 0; 0, T₂] * !![X₁, 0; Y, X₂] * !![K₁, 0; K₂ * (Y * K₁), K₂] := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [← h₁, ← h₂]
  conv_lhs => rw [h₂]
  simp [mul_assoc, add_mul]

/-- The contraction of the differential for two matchings side by side, as blocks. -/
theorem split_contraction {d₁ d₂ X₁ X₂ Y K₁ K₂ W₁ W₂ p q u₁ u₂ : A} (h2 : ∀ x : A, x + x = 0)
    (h₁ : d₁ * K₁ + K₁ * d₁ = p + K₁ * W₁ * K₁ +
      (u₁ + K₁ * X₁ * u₁ + u₁ * X₁ * K₁ + K₁ * X₁ * u₁ * X₁ * K₁))
    (h₂ : d₂ * K₂ + K₂ * d₂ = q + K₂ * W₂ * K₂ +
      (u₂ + K₂ * X₂ * u₂ + u₂ * X₂ * K₂ + K₂ * X₂ * u₂ * X₂ * K₂))
    (hqY : q * Y = Y) (hYp : Y * p = Y) :
    (!![d₁, 0; Y, d₂] * !![K₁, 0; K₂ * (Y * K₁), K₂] +
        !![K₁, 0; K₂ * (Y * K₁), K₂] * !![d₁, 0; Y, d₂] : Matrix (Fin 2) (Fin 2) A) =
      !![p, 0; 0, q] +
        !![K₁, 0; K₂ * (Y * K₁), K₂] * !![W₁, 0; Y * d₁ + d₂ * Y, W₂] *
          !![K₁, 0; K₂ * (Y * K₁), K₂] +
        (!![u₁, 0; 0, u₂] + !![K₁, 0; K₂ * (Y * K₁), K₂] * !![X₁, 0; Y, X₂] * !![u₁, 0; 0, u₂] +
          !![u₁, 0; 0, u₂] * !![X₁, 0; Y, X₂] * !![K₁, 0; K₂ * (Y * K₁), K₂] +
          !![K₁, 0; K₂ * (Y * K₁), K₂] * !![X₁, 0; Y, X₂] * !![u₁, 0; 0, u₂] *
            !![X₁, 0; Y, X₂] * !![K₁, 0; K₂ * (Y * K₁), K₂]) := by
  have hsw : ∀ a b c : A, a + b = c → a = c + b := fun a b c h => by
    rw [← h, add_assoc, h2, add_zero]
  have key₂ : ∀ Z, d₂ * (K₂ * Z) = (q + K₂ * W₂ * K₂ +
      (u₂ + K₂ * X₂ * u₂ + u₂ * X₂ * K₂ + K₂ * X₂ * u₂ * X₂ * K₂) + K₂ * d₂) * Z := fun Z => by
    rw [← mul_assoc, hsw _ _ _ h₂]
  have key₁ : K₁ * d₁ = p + K₁ * W₁ * K₁ +
      (u₁ + K₁ * X₁ * u₁ + u₁ * X₁ * K₁ + K₁ * X₁ * u₁ * X₁ * K₁) + d₁ * K₁ :=
    hsw _ _ _ ((add_comm _ _).trans h₁)
  have hqY' : ∀ Z, q * (Y * Z) = Y * Z := fun Z => by rw [← mul_assoc, hqY]
  ext i j : 1
  fin_cases i <;> fin_cases j
  · simp [h₁, mul_assoc]
  · simp
  · have h2' : ∀ x : A, 2 * x = 0 := fun x => by rw [two_mul, h2]
    simp [mul_assoc, mul_add, add_mul, key₂, key₁, hqY', hYp]
    abel_nf
    simp [h2']
  · simp [h₂, mul_assoc]

end BorderedFloer.CurveFloer
