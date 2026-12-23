/-
Residues of rational functions with monic denominators over a commutative ring.
-/
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination

/-!
# The sum of the residues of `G / Q`

For a monic `Q` the coefficient of `u ^ (deg Q - 1)` in the remainder of `G` by `Q` is the sum of
the residues of `G / Q` at its poles. A polynomial that is one modulo a monic factor and zero
modulo the other keeps the residues at the roots of the first, and when `Q * H = u ^ D` the sum is
the coefficient of `u ^ (D - 1)` in `G * H`.

## Main results

* `Cluster.ResidueRank.topCoeff_mul_idempotent`: localisation at one factor.
* `Cluster.ResidueRank.topCoeff_eq_coeff_mul`: the sum as one coefficient.
* `Cluster.ResidueRank.mul_geomSum_eq`: the expansion of a product of linear factors with
  nilpotent roots.
-/

noncomputable section

open Polynomial

namespace Cluster.ResidueRank

variable {A : Type*} [CommRing A]

/-- The coefficient of `u ^ (deg Q - 1)` in the remainder by `Q`: the sum of the residues of
`G / Q`. -/
def topCoeff (Q : A[X]) : A[X] →ₗ[A] A :=
  lcoeff A (Q.natDegree - 1) ∘ₗ modByMonicHom Q

/-- The value of `topCoeff`. -/
theorem topCoeff_apply (Q G : A[X]) : topCoeff Q G = (G %ₘ Q).coeff (Q.natDegree - 1) :=
  rfl

/-- Polynomials congruent modulo `Q` have the same sum of residues. -/
theorem topCoeff_eq_of_dvd_sub {Q G G' : A[X]} (hQ : Q.Monic) (h : Q ∣ G - G') :
    topCoeff Q G = topCoeff Q G' := by
  have h0 : topCoeff Q (G - G') = 0 := by
    rw [topCoeff_apply, (modByMonic_eq_zero_iff_dvd hQ).2 h, coeff_zero]
  exact sub_eq_zero.1 ((map_sub (topCoeff Q) G G').symm.trans h0)

/-- A monic cofactor cancels from the numerator and the denominator. -/
theorem topCoeff_mul_cancel [Nontrivial A] {Q Q' : A[X]} (hQ : Q.Monic) (hQ' : Q'.Monic)
    (hdeg : Q.natDegree ≠ 0) (G : A[X]) : topCoeff (Q * Q') (Q' * G) = topCoeff Q G := by
  have hdiv : (Q' * G) %ₘ (Q * Q') = Q' * (G %ₘ Q) := by
    refine (div_modByMonic_unique (G /ₘ Q) _ (hQ.mul hQ') ⟨?_, ?_⟩).2
    · conv_rhs => rw [← modByMonic_add_div G Q]
      ring
    · rw [mul_comm Q, degree_eq_natDegree (hQ'.mul hQ).ne_zero, degree_lt_iff_coeff_zero]
      intro m hm
      rw [hQ'.natDegree_mul hQ] at hm
      rcases eq_or_ne (G %ₘ Q) 0 with h0 | h0
      · rw [h0, mul_zero, coeff_zero]
      · refine coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt ?_)
        have h1 := natDegree_modByMonic_lt G hQ fun h => hdeg (by rw [h, natDegree_one])
        omega
  rw [topCoeff_apply, topCoeff_apply, hdiv, hQ.natDegree_mul hQ']
  have h1 := natDegree_modByMonic_lt G hQ fun h => hdeg (by rw [h, natDegree_one])
  rw [show Q.natDegree + Q'.natDegree - 1 = Q'.natDegree + (Q.natDegree - 1) by omega,
    coeff_mul_add_eq_of_natDegree_le le_rfl (by omega), hQ'.coeff_natDegree, one_mul]

/-- **Localisation**: a polynomial that is zero modulo one factor and one modulo the other keeps
the residues at the roots of the latter, computed with an inverse of the former. -/
theorem topCoeff_mul_idempotent [Nontrivial A] {Q Q' e B : A[X]} (hQ : Q.Monic) (hQ' : Q'.Monic)
    (hdeg : Q.natDegree ≠ 0) (he : Q' ∣ e) (he1 : Q ∣ e - 1) (hB : Q ∣ Q' * B - 1) (G : A[X]) :
    topCoeff (Q * Q') (e * G) = topCoeff Q (B * G) := by
  obtain ⟨e', rfl⟩ := he
  rw [mul_assoc, topCoeff_mul_cancel hQ hQ' hdeg]
  refine topCoeff_eq_of_dvd_sub hQ ?_
  rw [show e' * G - B * G = (B * (Q' * e' - 1) - e' * (Q' * B - 1)) * G by ring]
  exact (dvd_sub (he1.mul_left _) (hB.mul_left _)).mul_right _

/-- **The sum of the residues as one coefficient**, when `Q` divides a power of the variable. -/
theorem topCoeff_eq_coeff_mul [Nontrivial A] {Q H : A[X]} (hQ : Q.Monic)
    (hdeg : Q.natDegree ≠ 0) {D : ℕ} (h : Q * H = X ^ D) (G : A[X]) :
    topCoeff Q G = (G * H).coeff (D - 1) := by
  have hH : H.Monic := hQ.of_mul_monic_left (h ▸ monic_X_pow D)
  have hD : Q.natDegree + H.natDegree = D := by
    rw [← hQ.natDegree_mul hH, h, natDegree_X_pow]
  have h1 := natDegree_modByMonic_lt G hQ fun h => hdeg (by rw [h, natDegree_one])
  conv_rhs => rw [← modByMonic_add_div G Q, add_mul, mul_right_comm Q, h, coeff_add,
    mul_comm (X ^ D), coeff_mul_X_pow', if_neg (by omega), add_zero,
    show D - 1 = (Q.natDegree - 1) + H.natDegree by omega,
    coeff_mul_add_eq_of_natDegree_le (by omega) le_rfl, hH.coeff_natDegree, mul_one]
  rfl

/-- The product of linear factors with nilpotent roots times the geometric sums is a power of the
variable. -/
theorem mul_geomSum_eq {κ : Type*} (s : Finset κ) (x : κ → A) (N : ℕ)
    (hx : ∀ i ∈ s, x i ^ N = 0) :
    (∏ i ∈ s, (X - C (x i))) *
        ∏ i ∈ s, ∑ n ∈ Finset.range N, C (x i) ^ n * X ^ (N - 1 - n) =
      X ^ (s.card * N) := by
  rw [← Finset.prod_mul_distrib, mul_comm s.card, pow_mul, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun i hi => ?_
  have h := geom_sum₂_mul (C (x i)) (X : A[X]) N
  rw [← C_pow, hx i hi, map_zero, zero_sub] at h
  linear_combination -h

end Cluster.ResidueRank

end
