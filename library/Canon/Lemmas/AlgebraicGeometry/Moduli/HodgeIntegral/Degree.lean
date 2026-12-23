/-
Hodge integrals off the dimension and with classes above the genus.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.ForgetPoint
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The degree of Hodge classes

The class `λ_j` has degree `j`, is `1` for `j = 0` and vanishes for `j > g`.  So the Hodge integral
of a product of these classes of total degree `k` against `∏ ψ_i^{d_i}` is zero unless
`k + ∑ d_i = 3g - 3 + n`.

## Main results

* `GromovWitten.hodgeIntegral_eq_zero`: vanishing off the dimension.
* `GromovWitten.hodgeIntegral_X_mul_eq_zero`: vanishing above the genus.
* `GromovWitten.hodgeIntegral_X_zero_mul`: the class `λ_0`.
-/

open Finset MvPolynomial StableNodalCurve

noncomputable section

namespace GromovWitten

variable {g : ℕ} {s d : Multiset ℕ}

/-- The integral of a product with another class. -/
theorem monomialIntegral_cons (j : ℕ) : ∃ k : Fin d.card → ℕ,
    (monomialIntegral g (j ::ₘ s) d : ℂ) = FurtherTheory.DeligneMumford.integral g d.card
      (((hodgeClass g d.card j) * (s.map (hodgeClass g d.card)).prod).1 *
        (List.ofFn fun i => FurtherTheory.DeligneMumford.psi i ^ k i).prod) ∧
    (monomialIntegral g s d : ℂ) = FurtherTheory.DeligneMumford.integral g d.card
      ((s.map (hodgeClass g d.card)).prod.1 *
        (List.ofFn fun i => FurtherTheory.DeligneMumford.psi i ^ k i).prod) := by
  obtain ⟨k, hk⟩ := exists_univ_val_map_eq d
  have h := fun s => monomialIntegral_eq g s k
  simp only [hk] at h
  exact ⟨k, by rw [h, Multiset.map_cons, Multiset.prod_cons], h s⟩

/-- The class `λ_0` is one. -/
theorem monomialIntegral_cons_zero : monomialIntegral g (0 ::ₘ s) d = monomialIntegral g s d := by
  by_cases hg : 2 < 2 * g + d.card
  · obtain ⟨k, h, h'⟩ := monomialIntegral_cons (g := g) (s := s) (d := d) 0
    have h0 : hodgeClass g d.card 0 = 1 := isHodgeFamily_hodgeClass.zero g _ hg
    rw [h0, one_mul, ← h'] at h
    exact_mod_cast h
  · rw [monomialIntegral_of_le_two g _ d (not_lt.1 hg),
      monomialIntegral_of_le_two g _ d (not_lt.1 hg)]

/-- The classes above the genus vanish. -/
theorem monomialIntegral_cons_of_lt {j : ℕ} (hj : g < j) : monomialIntegral g (j ::ₘ s) d = 0 := by
  by_cases hg : 2 < 2 * g + d.card
  · obtain ⟨k, h, -⟩ := monomialIntegral_cons (g := g) (s := s) (d := d) j
    have h0 : hodgeClass g d.card j = 0 := isHodgeFamily_hodgeClass.eq_zero g _ hg j hj
    rw [h0, zero_mul, Subalgebra.coe_zero, zero_mul, map_zero] at h
    exact_mod_cast h
  · exact monomialIntegral_of_le_two g _ d (not_lt.1 hg)

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The weight of an exponent is the sum of its multiset. -/
theorem weight_id_eq_sum_toMultiset (s : ℕ →₀ ℕ) :
    Finsupp.weight id s = (Finsupp.toMultiset s).sum := by
  induction s using Finsupp.induction with
  | zero => simp
  | single_add a b f _ _ ih =>
    rw [map_add, map_add, Multiset.sum_add, ih, Finsupp.weight_single, Finsupp.toMultiset_single,
      Multiset.sum_nsmul, Multiset.sum_singleton, id]

/-- **A monomial in the `λ_j` of the wrong degree integrates to zero.** -/
theorem hodgeIntegral_monomial_eq_zero (g : ℕ) (d : Multiset ℕ) (s : ℕ →₀ ℕ) (x : R)
    (h : d.sum + Finsupp.weight id s + 3 ≠ 3 * g + d.card) :
    hodgeIntegral g d (monomial s x) = 0 := by
  rw [weight_id_eq_sum_toMultiset] at h
  rw [hodgeIntegral_monomial, monomialIntegral_eq_zero g _ _ (by omega), map_zero, mul_zero]

/-- **A homogeneous class of the wrong degree integrates to zero.** -/
theorem hodgeIntegral_eq_zero (g : ℕ) (d : Multiset ℕ) {P : MvPolynomial ℕ R} {k : ℕ}
    (hP : IsWeightedHomogeneous (id : ℕ → ℕ) P k) (h : d.sum + k + 3 ≠ 3 * g + d.card) :
    hodgeIntegral g d P = 0 := by
  rw [P.as_sum, hodgeIntegral_sum]
  refine sum_eq_zero fun s hs => hodgeIntegral_monomial_eq_zero g d s _ ?_
  rw [hP (MvPolynomial.mem_support_iff.1 hs)]
  exact h

/-- The Hodge integral of a product with a class `λ_j`. -/
theorem hodgeIntegral_X_mul (g : ℕ) (d : Multiset ℕ) (j : ℕ) (P : MvPolynomial ℕ R) :
    hodgeIntegral g d (X j * P) = ∑ s ∈ P.support,
      P.coeff s * algebraMap ℚ R (monomialIntegral g (j ::ₘ Finsupp.toMultiset s) d) := by
  conv_lhs => rw [P.as_sum, mul_sum, hodgeIntegral_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [X, monomial_mul, one_mul, hodgeIntegral_monomial, map_add, Finsupp.toMultiset_single,
    one_nsmul, Multiset.singleton_add]

/-- **The class `λ_0` is one.** -/
theorem hodgeIntegral_X_zero_mul (g : ℕ) (d : Multiset ℕ) (P : MvPolynomial ℕ R) :
    hodgeIntegral g d (X 0 * P) = hodgeIntegral g d P := by
  simp only [hodgeIntegral_X_mul, monomialIntegral_cons_zero]
  rfl

/-- **The classes above the genus vanish.** -/
theorem hodgeIntegral_X_mul_eq_zero {g j : ℕ} (hj : g < j) (d : Multiset ℕ) (P : MvPolynomial ℕ R) :
    hodgeIntegral g d (X j * P) = 0 := by
  simp only [hodgeIntegral_X_mul, monomialIntegral_cons_of_lt hj, map_zero, mul_zero,
    sum_const_zero]

/-- The integral against the dual Hodge polynomial is the alternating sum over the `λ_i`. -/
theorem hodgeIntegral_dualHodgePolynomial (g h : ℕ) (d : Multiset ℕ) (w : R) :
    hodgeIntegral g d (dualHodgePolynomial h w) =
      ∑ i ∈ range (h + 1), (-1) ^ i * w ^ (h - i) * hodgeIntegral g d (MvPolynomial.X i) := by
  rw [dualHodgePolynomial, hodgeIntegral_sum]
  exact sum_congr rfl fun i _ => hodgeIntegral_C_mul g d _ _

end GromovWitten
