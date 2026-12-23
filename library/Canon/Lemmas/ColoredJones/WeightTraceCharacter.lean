import Canon.Lemmas.ColoredJones.WeightTrace
import Canon.Lemmas.QuantumGroup.Sl2Weight.Casimir
import Canon.Lemmas.QuantumGroup.Sl2Weight.Trace
import Canon.Lemmas.LaurentPolynomial.Units
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The character formula for the matrix of a braid word

The matrix `ColoredJones.braidMatrix (n + 1) p w` of a braid word on `p` strands, all of the
colour `n + 1`, commutes with the action of quantum `sl₂` on the `p`-th tensor power of the
`(n + 1)`-dimensional representation.  Over the field of fractions of `ℤ[T;T⁻¹]` that tensor
power is a sum of irreducible representations, and the irreducible representation of highest
weight `l` has the weights `l, l - 2, …, -l`, each once.  So the trace of the matrix weighted by
`T ^ (c · weight)` is the sum over `l ≥ 0` of its trace on the highest weight vectors of weight
`l` times `T ^ (c l) + T ^ (c (l - 2)) + ⋯ + T ^ (-c l)`; and the trace on the highest weight
vectors of weight `l` is the difference of the traces over the labellings of the weights `l` and
`l + 2`.  Both sides are Laurent polynomials, so the identity holds in `ℤ[T;T⁻¹]`.

## Main results

* `ColoredJones.sum_braidMatrix_diag_mul_T`: the character formula.
-/

open LaurentPolynomial QuantumGroup QuantumGroup.Sl2RMatrix QuantumGroup.Sl2Weight

namespace ColoredJones

/-- **The character formula for the matrix of a braid word.** The sum of the diagonal entries of
the matrix of a braid word on `p` strands of the colour `n + 1`, each multiplied by
`T ^ (c · weight)` for the weight of its labelling, is the sum over `l = 0, …, p n` of
`weightTrace l - weightTrace (l + 2)` times `T ^ (c l) + T ^ (c (l - 2)) + ⋯ + T ^ (-c l)`. -/
theorem sum_braidMatrix_diag_mul_T (n p : ℕ) (w : List (Fin (p - 1) × Bool)) (c : ℤ) :
    ∑ a : Fin p → Fin (n + 1), braidMatrix (n + 1) p w a a * T (c * weight n p a) =
      ∑ l ∈ Finset.range (p * n + 1),
        (weightTrace n p w l - weightTrace n p w ((l : ℤ) + 2)) *
          ∑ i ∈ Finset.range (l + 1), T (c * ((l : ℤ) - 2 * i)) := by
  -- the powers of a unit of `ℤ[T;T⁻¹]` with the value `T ^ e`
  have hpow : ∀ (u : (LaurentPolynomial ℤ)ˣ) (e : ℤ), (u : LaurentPolynomial ℤ) = T e →
      ∀ k : ℤ, ((u ^ k : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T (e * k) := by
    intro u e hu k
    induction k using Int.induction_on with
    | zero => rw [zpow_zero, Units.val_one, mul_zero, T_zero]
    | succ k ih => rw [zpow_add_one, Units.val_mul, ih, hu, ← T_add, mul_add, mul_one]
    | pred k ih =>
      rw [zpow_sub_one, Units.val_mul, ih, mul_sub, mul_one, sub_eq_add_neg, T_add]
      refine congrArg _ (Units.inv_eq_of_mul_eq_one_right ?_)
      rw [hu, ← T_add, add_neg_cancel, T_zero]
  -- pass to the field of fractions, where the tensor power is a weight representation
  let φ : LaurentPolynomial ℤ →+* FractionRing (LaurentPolynomial ℤ) := algebraMap _ _
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  have hv : ∀ a : ℤ,
      Units.map (φ : LaurentPolynomial ℤ →* FractionRing (LaurentPolynomial ℤ)) v ^ a = 1 →
        a = 0 := by
    intro a ha
    rw [← map_zpow] at ha
    have h1 : ((v ^ a : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = 1 :=
      hφ (by rw [map_one]; exact congrArg Units.val ha)
    rw [hpow v 2 rfl, ← T_zero] at h1
    have h2 := T_injective h1
    omega
  have hrep := isRep_eAll_fAll_inv _ hv n p
  obtain ⟨hME, hMF, hMK⟩ := map_braidMatrix_commute φ n p w
  have hinv := fun l : ℕ => mulVec_mem_hwSpace hrep hME hMK l
  -- the powers of the image of the unit `T ^ c`
  have hz : ∀ k : ℤ,
      ((Units.map (φ : LaurentPolynomial ℤ →* FractionRing (LaurentPolynomial ℤ))
        (isUnit_T (R := ℤ) c).unit ^ k : (FractionRing (LaurentPolynomial ℤ))ˣ) :
          FractionRing (LaurentPolynomial ℤ)) = φ (T (c * k)) := by
    intro k
    rw [← map_zpow, Units.coe_map, hpow _ c (IsUnit.unit_spec _)]
    rfl
  apply hφ
  rw [map_sum, map_sum]
  calc ∑ a : Fin p → Fin (n + 1), φ (braidMatrix (n + 1) p w a a * T (c * weight n p a))
      = ∑ a : Fin p → Fin (n + 1), ((braidMatrix (n + 1) p w).map φ) a a *
          ((Units.map (φ : LaurentPolynomial ℤ →* FractionRing (LaurentPolynomial ℤ))
            (isUnit_T (R := ℤ) c).unit ^ weight n p a : (FractionRing (LaurentPolynomial ℤ))ˣ) :
              FractionRing (LaurentPolynomial ℤ)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_mul, hz, Matrix.map_apply]
    _ = _ := sum_diag_mul_zpow hrep hME hMF hMK _ (p * n) (weight_le n p) hinv
    _ = _ := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← sum_diag_sub_sum_diag hrep hME hMF hMK l (hinv l), sum_filter_map_braidMatrix,
          sum_filter_map_braidMatrix, map_mul, map_sub, map_sum]
        refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
        rw [hz]

end ColoredJones
