import Canon.Export.Invariant.ColouredBraidInvariant
import Canon.Lemmas.Export.Invariant.WeylProduct
import Canon.Lemmas.RootSystem.FormDenominator
import Canon.Lemmas.RootSystem.ScaledFormPos
import Canon.Lemmas.RootSystem.TensorMultiplicityOne
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.Lemmas.RootSystem.TypeAForm

/-!
# Values of the exponents of the coloured invariants

For a datum of finite type the exponent `L (x, y)` is a symmetric bilinear form on the weights with
`L (α_i, y) = L * d i * y i`, and it is the only one with the values `L * d i * a i j` at the simple
roots.  In type `A_n`, where `L = n + 1`, it is `(n + 1) ∑ f g - (∑ f) (∑ g)` at the weights with
the coordinates `f`, `g` in the weights of the vector module.

## Main results

* `Export.pairingExponent_toWeight_left`: the values at the root lattice.
* `Export.eq_pairingExponent`: the values at the simple roots determine the exponent.
* `Export.pairingExponent_typeAWeight`: the exponent in type `A_n`.
-/

open Matrix QuantumGroup QuantumGroup.CartanDatum

namespace Export

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The division by the determinant of the Cartan matrix is exact. -/
theorem index_mul_pairingExponent (hC : C.IsFiniteType) (x y : I → ℤ) :
    C.index * pairingExponent C x y = C.formDenominator * C.scaledWeightForm x y :=
  Int.mul_ediv_cancel' (index_dvd_formDenominator_mul_scaledWeightForm hC x y)

theorem pairingExponent_comm (x y : I → ℤ) : pairingExponent C x y = pairingExponent C y x := by
  rw [pairingExponent, pairingExponent, C.scaledWeightForm_comm]

/-- The exponent is invariant under the Weyl group. -/
theorem pairingExponent_apply_apply {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ C.weylGroup)
    (x y : I → ℤ) : pairingExponent C (w x) (w y) = pairingExponent C x y := by
  rw [pairingExponent, pairingExponent, C.scaledWeightForm_apply_apply hw]

theorem pairingExponent_add_left (hC : C.IsFiniteType) (x x' y : I → ℤ) :
    pairingExponent C (x + x') y = pairingExponent C x y + pairingExponent C x' y := by
  refine mul_left_cancel₀ (C.index_ne_zero hC) ?_
  simp only [mul_add, index_mul_pairingExponent hC, C.scaledWeightForm_add_left]

theorem pairingExponent_smul_left (hC : C.IsFiniteType) (m : ℤ) (x y : I → ℤ) :
    pairingExponent C (m • x) y = m * pairingExponent C x y := by
  refine mul_left_cancel₀ (C.index_ne_zero hC) ?_
  rw [mul_left_comm, index_mul_pairingExponent hC, index_mul_pairingExponent hC,
    C.scaledWeightForm_smul_left, mul_left_comm]

/-- The exponent at an element of the root lattice and a weight. -/
theorem pairingExponent_toWeight_left (hC : C.IsFiniteType) (β y : I → ℤ) :
    pairingExponent C (C.toWeight β) y = C.formDenominator * C.form β y := by
  refine mul_left_cancel₀ (C.index_ne_zero hC) ?_
  rw [index_mul_pairingExponent hC, C.scaledWeightForm_toWeight_left, mul_left_comm]

/-- The exponent at a simple root and a weight. -/
theorem pairingExponent_simpleRoot_left (hC : C.IsFiniteType) (i : I) (y : I → ℤ) :
    pairingExponent C (C.simpleRoot i) y = C.formDenominator * (C.d i * y i) := by
  refine mul_left_cancel₀ (C.index_ne_zero hC) ?_
  rw [index_mul_pairingExponent hC, C.scaledWeightForm_simpleRoot_left]
  ring

/-- The values at the simple roots determine the exponent. -/
theorem eq_pairingExponent (hC : C.IsFiniteType) (B : (I → ℤ) →ₗ[ℤ] (I → ℤ) →ₗ[ℤ] ℤ)
    (hB : ∀ i j, B (C.simpleRoot i) (C.simpleRoot j) =
      C.formDenominator * (C.d i * C.cartan i j)) (x y : I → ℤ) :
    B x y = pairingExponent C x y := by
  have hsum (f : (I → ℤ) →ₗ[ℤ] ℤ) (z : I → ℤ) :
      C.index * f z = ∑ i, (C.cartan.adjugate *ᵥ z) i * f (C.simpleRoot i) := by
    rw [← smul_eq_mul, ← map_smul, ← C.toWeight_adjugate_mulVec, toWeight, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hroot (i : I) : B (C.simpleRoot i) y = pairingExponent C (C.simpleRoot i) y := by
    refine mul_left_cancel₀ (C.index_ne_zero hC) ?_
    rw [hsum, pairingExponent_simpleRoot_left hC]
    simp only [hB]
    have := congrFun (C.toWeight_adjugate_mulVec y) i
    rw [toWeight_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [mul_left_comm, mul_left_comm C.index, ← this, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine mul_left_cancel₀ (C.index_ne_zero hC) ?_
  rw [← LinearMap.flip_apply, hsum, ← pairingExponent_smul_left hC, ← C.toWeight_adjugate_mulVec,
    pairingExponent_toWeight_left hC, form, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.flip_apply, hroot, pairingExponent_simpleRoot_left hC, mul_left_comm]

/-- The denominator of the form in type `A_n`. -/
theorem formDenominator_typeA (n : ℕ) : (typeA n).formDenominator = n + 1 := by
  have h (x y : Fin n → ℤ) :
      (typeA n).weightForm x y = (typeA n).scaledWeightForm x y / (typeA n).index := by
    obtain _ | n := n
    · simp [weightForm, scaledWeightForm]
    · exact weightForm_eq_div _ ⟨0, rfl⟩ x y
  have h₁ := formDenominator_dvd_index_of_weightForm_eq _ h
  have h₂ := index_dvd_formDenominator_mul_scaledWeightForm (isFiniteType_typeA n)
    (typeAWeight n (Pi.single 0 1)) (typeAWeight n (Pi.single 0 1))
  rw [index_typeA] at h₁ h₂
  refine Nat.dvd_antisymm (by exact_mod_cast h₁) (Int.natCast_dvd_natCast.1 ?_)
  have := (dvd_mul_left ((n : ℤ) + 1) (typeA n).formDenominator).sub h₂
  simpa [scaledWeightForm_typeAWeight, Pi.single_apply, ← mul_sub] using this

/-- The exponent in type `A_n` at the weights with given coordinates. -/
theorem pairingExponent_typeAWeight {n : ℕ} (f g : Fin (n + 1) → ℤ) :
    pairingExponent (typeA n) (typeAWeight n f) (typeAWeight n g) =
      (n + 1) * ∑ i, f i * g i - (∑ i, f i) * ∑ i, g i := by
  rw [pairingExponent, scaledWeightForm_typeAWeight, formDenominator_typeA, index_typeA]
  push_cast
  rw [Int.mul_ediv_cancel_left _ (by omega)]

/-- The exponent in type `G₂`, where the first simple root is short. -/
theorem pairingExponent_typeG2 (x y : Fin 2 → ℤ) :
    pairingExponent typeG2 x y = 2 * x 0 * y 0 + 3 * x 0 * y 1 + 3 * x 1 * y 0 + 6 * x 1 * y 1 := by
  have hi : typeG2.index = 1 := by decide
  have hL : typeG2.formDenominator = 1 := by
    have := formDenominator_dvd_index_of_weightForm_eq _ (typeG2.weightForm_eq_div ⟨0, rfl⟩)
    rw [hi] at this
    exact Nat.dvd_one.1 (by exact_mod_cast this)
  have hc : typeG2.cartan = !![2, -3; -1, 2] := rfl
  have hd : typeG2.d = ![1, 3] := rfl
  simp [pairingExponent, hL, hi, scaledWeightForm_eq_sum, hc, hd, adjugate_fin_two,
    Fin.sum_univ_two]
  ring

end Export
