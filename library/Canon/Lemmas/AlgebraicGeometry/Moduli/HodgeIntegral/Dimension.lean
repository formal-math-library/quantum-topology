/-
Hodge integrals of homogeneous classes vanish off the dimension.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.HodgeNumber
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The degree of Hodge classes

The polynomial of `λ_j` has degree `j` when `ch_{2i+1}` has degree `2i + 1`, so the Hodge integral
of a product of Chern classes of total degree `k` against `∏ ψ_i^{d_i}` is zero unless
`k + ∑ d_i = 3g - 3 + n`.

## Main results

* `GromovWitten.isWeightedHomogeneous_chernClassPolynomial`: the degree of `λ_j`.
* `GromovWitten.hodgeNumber_monomial_eq_zero`, `GromovWitten.hodgeNumber_eq_zero`: vanishing.
-/

noncomputable section

open Finset MvPolynomial

namespace GromovWitten

/-- The polynomial of `λ_j` in the Chern characters has degree `j`. -/
theorem isWeightedHomogeneous_chernClassPolynomial (j : ℕ) :
    IsWeightedHomogeneous (fun i => 2 * i + 1) (chernClassPolynomial j) j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero =>
      rw [chernClassPolynomial]
      exact isWeightedHomogeneous_one ℚ _
    | succ j =>
      rw [chernClassPolynomial]
      refine (IsWeightedHomogeneous.sum univ _ (j + 1) fun i _ => ?_).C_mul _
      rw [mul_assoc]
      refine IsWeightedHomogeneous.C_mul ?_ _
      have hi : 2 * (i : ℕ) ≤ j := by omega
      have h := (isWeightedHomogeneous_X ℚ (fun i => 2 * i + 1) (i : ℕ)).mul
        (ih (j - 2 * i) (by omega))
      rwa [show 2 * (i : ℕ) + 1 + (j - 2 * i) = j + 1 by omega] at h

/-- The weight of an exponent is the sum of the degrees over its multiset. -/
theorem weight_eq_sum_toMultiset (s : ℕ →₀ ℕ) :
    Finsupp.weight (fun i => 2 * i + 1) s =
      ((Finsupp.toMultiset s).map fun i => 2 * i + 1).sum := by
  induction s using Finsupp.induction with
  | zero => simp
  | single_add a b f _ _ ih =>
    rw [map_add, map_add, Multiset.map_add, Multiset.sum_add, ih]
    simp [Finsupp.weight_single, Finsupp.toMultiset_single, Multiset.map_nsmul,
      Multiset.sum_nsmul]

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- A homogeneous polynomial in the Chern characters keeps its degree under change of
coefficients. -/
theorem isWeightedHomogeneous_map_chernClassPolynomial (j : ℕ) :
    IsWeightedHomogeneous (fun i => 2 * i + 1)
      (MvPolynomial.map (algebraMap ℚ R) (chernClassPolynomial j)) j := fun s hs => by
  rw [coeff_map] at hs
  exact isWeightedHomogeneous_chernClassPolynomial j fun h => hs (by rw [h, map_zero])

/-- **A monomial in the `λ_j` of the wrong degree integrates to zero.** -/
theorem hodgeNumber_monomial_eq_zero (g : ℕ) (d : Multiset ℕ) (s : ℕ →₀ ℕ) (x : R)
    (h : d.sum + Finsupp.weight id s + 3 ≠ 3 * g + d.card) :
    hodgeNumber g d (monomial s x) = 0 := by
  set f : ℕ → MvPolynomial ℕ R := fun j =>
    MvPolynomial.map (algebraMap ℚ R) (chernClassPolynomial j)
  have hQ : IsWeightedHomogeneous (fun i => 2 * i + 1) (eval₂ C f (monomial s x))
      (Finsupp.weight id s) := by
    rw [eval₂_monomial, Finsupp.prod]
    refine IsWeightedHomogeneous.C_mul ?_ _
    have := IsWeightedHomogeneous.prod s.support (fun j => f j ^ s j) (fun j => s j • j)
      fun j _ => (isWeightedHomogeneous_map_chernClassPolynomial (R := R) j).pow _
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  show ∑ u ∈ (eval₂ C f (monomial s x)).support, _ = 0
  refine sum_eq_zero fun u hu => ?_
  have hu' := hQ (MvPolynomial.mem_support_iff.1 hu)
  rw [hodgeCharNumber_eq_zero g _ d (by rw [← weight_eq_sum_toMultiset, hu']; exact h),
    map_zero, mul_zero]

/-- **A homogeneous class of the wrong degree integrates to zero.** -/
theorem hodgeNumber_eq_zero (g : ℕ) (d : Multiset ℕ) {P : MvPolynomial ℕ R} {k : ℕ}
    (hP : IsWeightedHomogeneous (id : ℕ → ℕ) P k) (h : d.sum + k + 3 ≠ 3 * g + d.card) :
    hodgeNumber g d P = 0 := by
  rw [P.as_sum, hodgeNumber_sum]
  refine sum_eq_zero fun s hs => hodgeNumber_monomial_eq_zero g d s _ ?_
  rw [hP (MvPolynomial.mem_support_iff.1 hs)]
  exact h

/-- The integral against the dual Hodge polynomial is the alternating sum over the `λ_i`. -/
theorem hodgeNumber_dualHodgePolynomial (g h : ℕ) (d : Multiset ℕ) (w : R) :
    hodgeNumber g d (dualHodgePolynomial h w) =
      ∑ i ∈ range (h + 1), (-1) ^ i * w ^ (h - i) * hodgeNumber g d (MvPolynomial.X i) := by
  rw [dualHodgePolynomial, hodgeNumber_sum]
  exact sum_congr rfl fun i _ => hodgeNumber_C_mul g d _ _

end GromovWitten
