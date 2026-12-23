/-
Tests of the canonical map from the completed tensor square of `S[[h]]` to `(S ⊗ S)[[h]]`.
-/
import Canon.Hadic.TensorSquare
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Multilinear.Basic
import Canon.Lemmas.Hadic.TensorSquareBijective
import Canon.Lemmas.Hadic.TensorSquareSlice

/-!
# Tests for `Canon.Hadic.TensorSquare`

The map out of the completed tensor square of `S[[h]]` is tested on pure tensors, of constants
and of monomials, on the two orders of a pair of idempotents, and over the ring of coefficients
itself, where it is the multiplication of series; it is bijective, and it is the only linear map
with its values on pure tensors.  The completion of the source is needed: over `ℚ[T]` the tensor
square that is not completed is not sent onto the series over the tensor square.
-/

namespace Hadic.TensorSquareSanity

open PowerSeries
open scoped TensorProduct

variable {k : Type*} [CommRing k] {S : Type*} [Ring S] [Algebra k S]

/-- The product of an element in the first tensor factor and an element in the second is the
pure tensor of the two. -/
theorem single_mul_single (a b : S) :
    PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => S) 0 a *
        PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => S) 1 b =
      PiTensorProduct.tprod k ![a, b] := by
  rw [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod]
  congr 1
  funext i
  fin_cases i <;> simp

/-- The canonical map from `S[[h]] ⊗̂ S[[h]]` to `(S ⊗ S)[[h]]` on a pure tensor of two series:
the coefficient of `hⁿ` is the sum of the pure tensors `aᵢ ⊗ bⱼ` with `i + j = n`, the
coefficients of the first series standing in the first factor. -/
theorem coeff_tensorSquare_tmul (a b : FormalSeries S) (n : ℕ) :
    coeff n (FormalSeries.toPowerSeries (FormalSeries.tensorSquare k S (tmul k a b))) =
      ∑ p ∈ Finset.antidiagonal n,
        PiTensorProduct.tprod k ![coeff p.1 (FormalSeries.toPowerSeries a),
          coeff p.2 (FormalSeries.toPowerSeries b)] := by
  rw [FormalSeries.tensorSquare, FormalSeries.tensorLift_tmul, map_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [FormalSeries.toPowerSeries_map, FormalSeries.toPowerSeries_map, coeff_map, coeff_map]
  exact single_mul_single _ _

/-- On constant series the canonical map is the pure tensor of the constants. -/
theorem tensorSquare_tmul_C (a b : S) :
    FormalSeries.toPowerSeries (FormalSeries.tensorSquare k S
        (tmul k (FormalSeries.toPowerSeries.symm (C a))
          (FormalSeries.toPowerSeries.symm (C b)))) =
      C (PiTensorProduct.tprod k ![a, b]) := by
  ext n
  rw [coeff_tensorSquare_tmul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  simp only [coeff_C]
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [if_neg hn]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' := Finset.mem_antidiagonal.1 hp
    by_cases h1 : p.1 = 0
    · have h2 : p.2 ≠ 0 := by omega
      rw [if_neg h2]
      exact (PiTensorProduct.tprod k).map_coord_zero (1 : Fin 2) (by simp)
    · rw [if_neg h1]
      exact (PiTensorProduct.tprod k).map_coord_zero (0 : Fin 2) (by simp)

/-- After the flip of the completed tensor square the coefficients of the first series stand
in the second factor. -/
theorem coeff_tensorSquare_comm_tmul (a b : FormalSeries S) (n : ℕ) :
    coeff n (FormalSeries.toPowerSeries (FormalSeries.tensorSquare k S
        (completedTensorComm k (FormalSeries S) (FormalSeries S) (tmul k a b)))) =
      ∑ p ∈ Finset.antidiagonal n,
        PiTensorProduct.tprod k ![coeff p.1 (FormalSeries.toPowerSeries b),
          coeff p.2 (FormalSeries.toPowerSeries a)] := by
  rw [completedTensorComm_tmul, coeff_tensorSquare_tmul]

/-- The canonical map is linear over `k⟦X⟧`: the variable on the left of the tensor product
goes to the variable. -/
theorem tensorSquare_tmul_X_smul (a b : FormalSeries S) :
    FormalSeries.tensorSquare k S (tmul k ((X : k⟦X⟧) • a) b) =
      (X : k⟦X⟧) • FormalSeries.tensorSquare k S (tmul k a b) := by
  rw [FormalSeries.tensorSquare, FormalSeries.tensorLift_tmul, FormalSeries.tensorLift_tmul,
    map_smul, smul_mul_assoc]

/-- The canonical map is bijective: the completed tensor square of `S[[h]]` over `k⟦X⟧` is the
ring of formal series over the tensor square of `S`. -/
theorem tensorSquare_bijective : Function.Bijective (FormalSeries.tensorSquare k S) :=
  FormalSeries.tensorSquare_bijective k S

/-- The canonical map is the only `k⟦X⟧`-linear map from the completed tensor square of `S[[h]]`
to `(S ⊗ S)[[h]]` with its values on the elements `a ⊗̂ b`: a linear map that sends every
`a ⊗̂ b` to the series whose coefficient of `hⁿ` is the sum of the `aᵢ ⊗ bⱼ` with `i + j = n`
is the canonical map. -/
theorem eq_tensorSquare_of_coeff_tmul
    (φ : completedTensor k (FormalSeries S) (FormalSeries S) →ₗ[k⟦X⟧]
      FormalSeries (⨂[k] (_ : Fin 2), S))
    (h : ∀ (a b : FormalSeries S) (n : ℕ),
      coeff n (FormalSeries.toPowerSeries (φ (tmul k a b))) =
        ∑ p ∈ Finset.antidiagonal n,
          PiTensorProduct.tprod k ![coeff p.1 (FormalSeries.toPowerSeries a),
            coeff p.2 (FormalSeries.toPowerSeries b)]) :
    φ = (FormalSeries.tensorSquare k S).toLinearMap := by
  refine completedTensor_linearMap_ext k fun a b => ?_
  apply FormalSeries.toPowerSeries.injective
  ext n
  rw [h, AlgHom.toLinearMap_apply, coeff_tensorSquare_tmul]

/-- The completion of the source is needed.  For `S = ℚ[T]` the series `∑ (Tⁿ ⊗ Tⁿ) hⁿ` over
`S ⊗ S` is not the image of any element of the tensor product `S[[h]] ⊗ S[[h]]` over `ℚ⟦X⟧`
that is not completed. -/
theorem tensorSquare_toCompletion_ne_diagonal
    (t : FormalSeries (Polynomial ℚ) ⊗[ℚ⟦X⟧] FormalSeries (Polynomial ℚ)) :
    FormalSeries.tensorSquare ℚ (Polynomial ℚ)
        (toCompletion ℚ (FormalSeries (Polynomial ℚ) ⊗[ℚ⟦X⟧] FormalSeries (Polynomial ℚ)) t) ≠
      FormalSeries.toPowerSeries.symm (PowerSeries.mk fun n =>
        PiTensorProduct.tprod ℚ fun _ : Fin 2 => (Polynomial.X : Polynomial ℚ) ^ n) :=
  FormalSeries.ne_diagonal_of_tmul
    (Φ := fun t => FormalSeries.tensorSquare ℚ (Polynomial ℚ) (toCompletion ℚ _ t))
    (by rw [map_zero, map_zero]) (fun x y => by rw [map_add, map_add])
    (fun a b => FormalSeries.tensorLift_tmul _ _ _ a b) t

/-- So the canonical map does not send the tensor square of `ℚ[T][[h]]` that is not completed
onto the ring of formal series over the tensor square of `ℚ[T]`. -/
theorem not_surjective_tensorSquare_comp_toCompletion :
    ¬ Function.Surjective
      fun t : FormalSeries (Polynomial ℚ) ⊗[ℚ⟦X⟧] FormalSeries (Polynomial ℚ) =>
        FormalSeries.tensorSquare ℚ (Polynomial ℚ)
          (toCompletion ℚ (FormalSeries (Polynomial ℚ) ⊗[ℚ⟦X⟧] FormalSeries (Polynomial ℚ)) t) :=
  fun h => (h _).elim tensorSquare_toCompletion_ne_diagonal

/-- The degrees in `h` add: the pure tensor of `a h` and `b h²` goes to `(a ⊗ b) h³`. -/
theorem tensorSquare_tmul_monomial (a b : S) :
    FormalSeries.toPowerSeries (FormalSeries.tensorSquare k S
        (tmul k (FormalSeries.toPowerSeries.symm (monomial 1 a))
          (FormalSeries.toPowerSeries.symm (monomial 2 b)))) =
      monomial 3 (PiTensorProduct.tprod k ![a, b]) := by
  ext n
  rw [coeff_tensorSquare_tmul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  simp only [coeff_monomial]
  by_cases hn : n = 3
  · subst hn
    rw [if_pos rfl, Finset.sum_eq_single (1, 2)]
    · simp
    · intro p hp hne
      have hp' := Finset.mem_antidiagonal.1 hp
      by_cases h1 : p.1 = 1
      · have h2 : p.2 ≠ 2 := by
          intro h2
          exact hne (Prod.ext h1 h2)
        rw [if_neg h2]
        exact (PiTensorProduct.tprod k).map_coord_zero (1 : Fin 2) (by simp)
      · rw [if_neg h1]
        exact (PiTensorProduct.tprod k).map_coord_zero (0 : Fin 2) (by simp)
    · intro h
      exact absurd (Finset.mem_antidiagonal.2 (show (1, 2).1 + (1, 2).2 = 3 from rfl)) h
  · rw [if_neg hn]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' := Finset.mem_antidiagonal.1 hp
    by_cases h1 : p.1 = 1
    · have h2 : p.2 ≠ 2 := by omega
      rw [if_neg h2]
      exact (PiTensorProduct.tprod k).map_coord_zero (1 : Fin 2) (by simp)
    · rw [if_neg h1]
      exact (PiTensorProduct.tprod k).map_coord_zero (0 : Fin 2) (by simp)

/-- Over the ring of coefficients itself the tensor square of `k` is `k`, and the
canonical map is the multiplication of `k⟦X⟧`: the pure tensor of two series goes to their
product. -/
theorem map_constantBaseRingEquiv_tensorSquare_tmul (a b : FormalSeries k) :
    PowerSeries.map
        (PiTensorProduct.constantBaseRingEquiv (Fin 2) k : (⨂[k] (_ : Fin 2), k) →+* k)
        (FormalSeries.toPowerSeries (FormalSeries.tensorSquare k k (tmul k a b))) =
      FormalSeries.toPowerSeries a * FormalSeries.toPowerSeries b := by
  ext n
  rw [coeff_map, coeff_tensorSquare_tmul, map_sum, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [RingHom.coe_coe, PiTensorProduct.constantBaseRingEquiv_tprod, Fin.prod_univ_two]
  rfl

/-- The functional `x ⊗ y ↦ x₁ y₂` on the tensor square of `ℚ × ℚ`. -/
noncomputable def coordOneTwo : (⨂[ℚ] (_ : Fin 2), (ℚ × ℚ)) →ₗ[ℚ] ℚ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ).compLinearMap
    fun i => if i = 0 then LinearMap.fst ℚ ℚ ℚ else LinearMap.snd ℚ ℚ ℚ)

/-- The value of the functional on a pure tensor. -/
theorem coordOneTwo_tprod (f : Fin 2 → ℚ × ℚ) :
    coordOneTwo (PiTensorProduct.tprod ℚ f) = (f 0).1 * (f 1).2 := by
  rw [coordOneTwo, PiTensorProduct.lift.tprod]
  simp [Fin.prod_univ_two]

/-- The canonical map is not symmetric in the two factors.  Over `ℚ × ℚ` with its idempotents
`e₁ = (1, 0)` and `e₂ = (0, 1)`, the functional `x ⊗ y ↦ x₁ y₂` takes the value `1` on the
constant term of the image of `e₁ ⊗ e₂` and the value `0` on that of the image of `e₂ ⊗ e₁`. -/
theorem coordOneTwo_tensorSquare_tmul :
    coordOneTwo (coeff 0 (FormalSeries.toPowerSeries (FormalSeries.tensorSquare ℚ (ℚ × ℚ)
        (tmul ℚ (FormalSeries.toPowerSeries.symm (C ((1, 0) : ℚ × ℚ)))
          (FormalSeries.toPowerSeries.symm (C ((0, 1) : ℚ × ℚ))))))) = 1 ∧
      coordOneTwo (coeff 0 (FormalSeries.toPowerSeries (FormalSeries.tensorSquare ℚ (ℚ × ℚ)
        (tmul ℚ (FormalSeries.toPowerSeries.symm (C ((0, 1) : ℚ × ℚ)))
          (FormalSeries.toPowerSeries.symm (C ((1, 0) : ℚ × ℚ))))))) = 0 := by
  rw [tensorSquare_tmul_C, tensorSquare_tmul_C, coeff_zero_C, coeff_zero_C, coordOneTwo_tprod,
    coordOneTwo_tprod]
  simp

end Hadic.TensorSquareSanity
