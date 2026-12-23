/-
Tests for the quantum `sl(n)` link polynomial.
-/
import Canon.Homfly.Invariant.Sanity
import Canon.Homfly.QuantumLinkPolynomial
import Canon.Homfly.Witnesses.HopfValue
import Canon.Lemmas.Homfly.LinkInvariant
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the quantum `sl(n)` link polynomial `P_n`

The substitution `Homfly.quantumSubstitution n` is tested on `l`, `l⁻¹`, `m`, `m⁻¹` and on the
monomials, which determine it, and the value prescribed for the unknot is compared with the
quotient of `q ^ n - q ^ (-n)` by `q - q⁻¹` and computed for `n = 0`, `1`, `2` and for negative
`n`.

The rational function `Homfly.quantumSpecialization n L` is computed for the unknot and for the
trivial link with two components from their HOMFLY polynomials.  For the polynomial
`Homfly.quantumLinkPolynomial n L` the tests state the defining equation in the field of
fractions, for `n > 0` and for `n = 0` in the form of the source, and the uniqueness of a
Laurent polynomial with that equation, so that the choice in the definition is harmless.

They show that `P_n` is the value on the unknot times the HOMFLY polynomial with values in
`ℤ[q, q⁻¹]` and the parameters `q ^ n` and `q - q⁻¹`, hence an invariant of oriented links with
the skein relation `q ^ n P_n(L₊) - q ^ (-n) P_n(L₋) = (q - q⁻¹) P_n(L₀)`, which with the value
on the unknot determines it; that it is computed from the diagrams of the link by the invariants
of diagrams `LinkPoly.IsHomflyPT`; that `P_1` is `1` on every link; and they compute `P_n` on
the trivial links, the left-handed trefoil, the Hopf link and its mirror image, with the values
for `n = 2`, `n = 0` and `n = -2`.  The polynomial tells the trefoil from the unknot and the
Hopf link from its mirror image, and `P_2` is not `P_3`.

In the statements `q` is `T 1`, the power `q ^ j` is `T j`, and the field of fractions of
`ℤ[q, q⁻¹]` receives `ℤ[q, q⁻¹]` by `algebraMap`.
-/

namespace Homfly.QuantumLinkPolynomialSanity

open scoped Manifold

open Knot LaurentPolynomial

/-! ### The substitution -/

/-- The substitution sends `l ^ j` to `q ^ (-n * j)`. -/
theorem quantumSubstitution_C_T (n j : ℤ) :
    quantumSubstitution n (C (T j)) =
      algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ)) (T (-n * j)) := by
  rw [quantumSubstitution, eval₂_C, RingHom.comp_apply, eval₂_T, ← zpow_mul, val_unit_T_zpow]

/-- The substitution sends `l` to `q ^ (-n)`. -/
theorem quantumSubstitution_l (n : ℤ) :
    quantumSubstitution n (C (T 1)) =
      algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ)) (T (-n)) := by
  rw [quantumSubstitution_C_T, mul_one]

/-- The substitution sends `l⁻¹` to `q ^ n`. -/
theorem quantumSubstitution_l_inv (n : ℤ) :
    quantumSubstitution n (C (T (-1))) =
      algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ)) (T n) := by
  rw [quantumSubstitution_C_T, neg_mul_neg, mul_one]

/-- The substitution sends `m` to `q - q⁻¹`. -/
theorem quantumSubstitution_m (n : ℤ) :
    quantumSubstitution n (T 1) =
      algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ)) (T 1 - T (-1)) := by
  rw [quantumSubstitution, eval₂_T, zpow_one, Units.val_mk0]

/-- The substitution sends `m⁻¹` to the inverse of `q - q⁻¹`. -/
theorem quantumSubstitution_m_inv (n : ℤ) :
    quantumSubstitution n (T (-1)) *
      algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ)) (T 1 - T (-1)) =
        1 := by
  rw [← quantumSubstitution_m n, ← map_mul, ← T_add, neg_add_cancel, T_zero, map_one]

/-- The substitution sends the monomial `l ^ i m ^ j` to `q ^ (-n * i) (q - q⁻¹) ^ j`; these
values determine it, the monomials spanning `ℤ[l, l⁻¹, m, m⁻¹]`. -/
theorem quantumSubstitution_C_T_mul_T (n i j : ℤ) :
    quantumSubstitution n (C (T i) * T j) =
      algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ)) (T (-n * i)) *
        algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ)) (T 1 - T (-1)) ^
          j := by
  rw [map_mul, quantumSubstitution_C_T]
  congr 1
  rw [quantumSubstitution, eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]

/-- The substitution for `n = 0` sends `l` to `1`. -/
theorem quantumSubstitution_zero_l : quantumSubstitution 0 (C (T 1)) = 1 := by
  rw [quantumSubstitution_l, neg_zero, T_zero, map_one]

/-- The substitutions for `n = 1` and `n = 2` differ: they send `l` to `q⁻¹` and to `q⁻²`. -/
theorem quantumSubstitution_one_ne_two : quantumSubstitution 1 ≠ quantumSubstitution 2 := by
  intro h
  have h1 := congrArg (fun f => f (C (T 1))) h
  simp only [quantumSubstitution_l] at h1
  have h2 : (T (-1) : LaurentPolynomial ℤ) = T (-2) :=
    IsFractionRing.injective (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ)) h1
  have h3 := congrArg (eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero)) h2
  rw [eval₂_T, eval₂_T] at h3
  norm_num at h3

/-! ### The value on the unknot -/

/-- The quantum integer `[n]` is the quotient of `q ^ n - q ^ (-n)` by `q - q⁻¹`. -/
theorem T_sub_T_neg_mul_qInt (n : ℤ) :
    (T 1 - T (-1)) * QuantumGroup.qInt (R := LaurentPolynomial ℤ) (isUnit_T (1 : ℤ)).unit n =
      T n - T (-n) := by
  have h := QuantumGroup.sub_inv_mul_qInt (R := LaurentPolynomial ℤ) (isUnit_T (1 : ℤ)).unit n
  have h1 := val_unit_T_zpow 1
  have h2 := val_unit_T_zpow (-1)
  rw [zpow_one] at h1
  rw [zpow_neg_one] at h2
  rw [h1, h2, val_unit_T_zpow, val_unit_T_zpow] at h
  exact h

/-- For `n > 0` the value on the unknot is the quantum integer `[n]`. -/
theorem quantumUnknotValue_of_pos {n : ℤ} (hn : 0 < n) :
    quantumUnknotValue n = QuantumGroup.qInt (isUnit_T (1 : ℤ)).unit n := by
  rw [quantumUnknotValue, if_neg hn.ne', abs_of_pos hn]

/-- For `n > 0` the value on the unknot is the quotient of `q ^ n - q ^ (-n)` by `q - q⁻¹`. -/
theorem T_sub_T_neg_mul_quantumUnknotValue {n : ℤ} (hn : 0 < n) :
    (T 1 - T (-1)) * quantumUnknotValue n = T n - T (-n) := by
  rw [quantumUnknotValue_of_pos hn, T_sub_T_neg_mul_qInt]

/-- For `n = 0` the value on the unknot is `1`. -/
theorem quantumUnknotValue_zero : quantumUnknotValue 0 = 1 := by
  rw [quantumUnknotValue, if_pos rfl]

/-- The values on the unknot for `n` and `-n` are equal. -/
theorem quantumUnknotValue_neg (n : ℤ) : quantumUnknotValue (-n) = quantumUnknotValue n := by
  simp only [quantumUnknotValue, abs_neg, neg_eq_zero]

/-- For `n < 0` the value on the unknot is the quantum integer `[-n]`. -/
theorem quantumUnknotValue_of_neg {n : ℤ} (hn : n < 0) :
    quantumUnknotValue n = QuantumGroup.qInt (isUnit_T (1 : ℤ)).unit (-n) := by
  rw [quantumUnknotValue, if_neg hn.ne, abs_of_neg hn]

/-- The value on the unknot for `n = 1` is `1`. -/
theorem quantumUnknotValue_one : quantumUnknotValue 1 = 1 := by
  rw [quantumUnknotValue_of_pos one_pos, QuantumGroup.qInt_one]

/-- The value on the unknot for `n = 2` is `q + q⁻¹`. -/
theorem quantumUnknotValue_two : quantumUnknotValue 2 = T 1 + T (-1) := by
  have h1 := val_unit_T_zpow 1
  have h2 := val_unit_T_zpow (-1)
  rw [zpow_one] at h1
  rw [zpow_neg_one] at h2
  rw [quantumUnknotValue_of_pos two_pos, QuantumGroup.qInt_two, h1, h2]

/-! ### The specialisation in the field of fractions -/

/-- The specialisation of the unknot, whose HOMFLY polynomial is `1`, is the value prescribed
for the unknot. -/
theorem quantumSpecialization_unknot (n : ℤ) :
    quantumSpecialization n unknot.toSphere =
      algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
        (quantumUnknotValue n) := by
  rw [quantumSpecialization, polynomial_unknot, map_one, mul_one]

/-- The specialisation of the trivial link with two components, whose HOMFLY polynomial is
`(l⁻¹ - l) m⁻¹`, is the value on the unknot times the quotient of `q ^ n - q ^ (-n)` by
`q - q⁻¹`. -/
theorem quantumSpecialization_unlink_two (n : ℤ) :
    quantumSpecialization n (unlink 2).toSphere *
        algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ)) (T 1 - T (-1)) =
      algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
        (quantumUnknotValue n * (T n - T (-n))) := by
  have h1 : quantumSubstitution n (C (T (-1) - T 1)) =
      algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ)) (T n - T (-n)) := by
    rw [map_sub C, map_sub (quantumSubstitution n), quantumSubstitution_l_inv,
      quantumSubstitution_l, map_sub]
  rw [quantumSpecialization, polynomial_unlink_two, map_mul (quantumSubstitution n), h1,
    mul_assoc, mul_assoc, quantumSubstitution_m_inv, mul_one, ← map_mul]

/-! ### The defining equation and uniqueness -/

/-- The defining equation, for every integer `n` and every link `L`: the image of `P_n(L)` in
the field of fractions is the value on the unknot times `P_L(q ^ (-n), q - q⁻¹)`. -/
theorem algebraMap_quantumLinkPolynomial (n : ℤ) {k : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ) :
    algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
        (quantumLinkPolynomial n L) =
      algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
          (quantumUnknotValue n) *
        quantumSubstitution n (polynomial L) :=
  Classical.choose_spec (exists_algebraMap_eq_quantumSpecialization n L)

/-- A Laurent polynomial with the defining equation of `P_n(L)` is `P_n(L)`: nothing depends on
the choice made in the definition. -/
theorem eq_quantumLinkPolynomial (n : ℤ) {k : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ)
    (p : LaurentPolynomial ℤ)
    (hp : algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ)) p =
      algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
          (quantumUnknotValue n) *
        quantumSubstitution n (polynomial L)) :
    p = quantumLinkPolynomial n L :=
  IsFractionRing.injective (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
    (hp.trans (algebraMap_quantumLinkPolynomial n L).symm)

/-- The substitution sends the HOMFLY polynomial `P_L(l, m)` of a link `L` to the value at `L` of
every HOMFLY polynomial with values in `ℤ[q, q⁻¹]` and the parameters `q ^ n` and `q - q⁻¹`: the
rational function `P_L(q ^ (-n), q - q⁻¹)` is a Laurent polynomial. -/
theorem quantumSubstitution_polynomial (n : ℤ)
    {Q : (k : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ →
      LaurentPolynomial ℤ}
    (hQ : IsHomflyPolynomial ((isUnit_T (1 : ℤ)).unit ^ n) (T 1 - T (-1)) Q) {k : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ) :
    quantumSubstitution n (polynomial L) =
      algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ)) (Q k L) :=
  map_polynomial_eq_of_isHomflyPolynomial (quantumSubstitution n)
    (algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ)))
    (by rw [quantumSubstitution_l_inv, val_unit_T_zpow]) (quantumSubstitution_m n)
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 T_sub_T_neg_ne_zero) hQ L

/-- The polynomial `P_n(L)` is the value on the unknot times the value at `L` of every HOMFLY
polynomial with values in `ℤ[q, q⁻¹]` and the parameters `q ^ n` and `q - q⁻¹`, the invariant
with the skein relation `q ^ n P(L₊) - q ^ (-n) P(L₋) = (q - q⁻¹) P(L₀)` and the value `1` on the
unknot. -/
theorem quantumLinkPolynomial_eq_mul (n : ℤ)
    {Q : (k : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ →
      LaurentPolynomial ℤ}
    (hQ : IsHomflyPolynomial ((isUnit_T (1 : ℤ)).unit ^ n) (T 1 - T (-1)) Q) {k : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ) :
    quantumLinkPolynomial n L = quantumUnknotValue n * Q k L :=
  (eq_quantumLinkPolynomial n L _
    (by rw [map_mul, quantumSubstitution_polynomial n hQ])).symm

/-- For `n > 0`: `P_n(L) = [n] * P_L(q ^ (-n), q - q⁻¹)`. -/
theorem algebraMap_quantumLinkPolynomial_of_pos {n : ℤ} (hn : 0 < n) {k : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ) :
    algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
        (quantumLinkPolynomial n L) =
      algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
          (QuantumGroup.qInt (isUnit_T (1 : ℤ)).unit n) *
        quantumSubstitution n (polynomial L) := by
  rw [algebraMap_quantumLinkPolynomial, quantumUnknotValue_of_pos hn]

/-- For `n = 0`: `P_0(L) = P_L(1, q - q⁻¹)`. -/
theorem algebraMap_quantumLinkPolynomial_zero {k : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ) :
    algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
        (quantumLinkPolynomial 0 L) =
      quantumSubstitution 0 (polynomial L) := by
  rw [algebraMap_quantumLinkPolynomial, quantumUnknotValue_zero, map_one, one_mul]

/-! ### Invariance, the unknot and the skein relation -/

/-- Equivalent oriented links have the same polynomial `P_n`. -/
theorem quantumLinkPolynomial_eq_of_equivalent (n : ℤ) {k : ℕ}
    {L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ}
    (h : L.Equivalent L') : quantumLinkPolynomial n L = quantumLinkPolynomial n L' := by
  obtain ⟨Q, hQ⟩ := exists_isHomflyPolynomial_T_zpow n
  rw [quantumLinkPolynomial_eq_mul n hQ, quantumLinkPolynomial_eq_mul n hQ, hQ.1 k L L' h]

/-- The polynomial `P_n` of the unknot is the value prescribed for the unknot. -/
theorem quantumLinkPolynomial_unknot (n : ℤ) :
    quantumLinkPolynomial n unknot.toSphere = quantumUnknotValue n := by
  obtain ⟨Q, hQ⟩ := exists_isHomflyPolynomial_T_zpow n
  rw [quantumLinkPolynomial_eq_mul n hQ, hQ.2.1, mul_one]

/-- For `n > 0` the polynomial `P_n` of the unknot is the quantum integer `[n]`. -/
theorem quantumLinkPolynomial_unknot_of_pos {n : ℤ} (hn : 0 < n) :
    quantumLinkPolynomial n unknot.toSphere = QuantumGroup.qInt (isUnit_T (1 : ℤ)).unit n := by
  rw [quantumLinkPolynomial_unknot, quantumUnknotValue_of_pos hn]

/-- The polynomial `P_0` of the unknot is `1`. -/
theorem quantumLinkPolynomial_zero_unknot : quantumLinkPolynomial 0 unknot.toSphere = 1 := by
  rw [quantumLinkPolynomial_unknot, quantumUnknotValue_zero]

/-- The polynomial `P_2` of the unknot is `q + q⁻¹`. -/
theorem quantumLinkPolynomial_two_unknot :
    quantumLinkPolynomial 2 unknot.toSphere = T 1 + T (-1) := by
  rw [quantumLinkPolynomial_unknot, quantumUnknotValue_two]

/-- For `n < 0` the polynomial `P_n` of the unknot is the quantum integer `[-n]`. -/
theorem quantumLinkPolynomial_unknot_of_neg {n : ℤ} (hn : n < 0) :
    quantumLinkPolynomial n unknot.toSphere =
      QuantumGroup.qInt (isUnit_T (1 : ℤ)).unit (-n) := by
  rw [quantumLinkPolynomial_unknot, quantumUnknotValue_of_neg hn]

/-- The skein relation `q ^ n P_n(L₊) - q ^ (-n) P_n(L₋) = (q - q⁻¹) P_n(L₀)` for three links
that agree outside a coordinate ball of the 3-sphere and are a positive crossing, a negative
crossing and the smoothing that respects the orientations inside it. -/
theorem quantumLinkPolynomial_skein (n : ℤ) {k m : ℕ}
    {Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ}
    {K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m.succ}
    (h : Knot.IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0) :
    T n * quantumLinkPolynomial n Kp - T (-n) * quantumLinkPolynomial n Km =
      (T 1 - T (-1)) * quantumLinkPolynomial n K0 := by
  obtain ⟨Q, hQ⟩ := exists_isHomflyPolynomial_T_zpow n
  have h1 := hQ.2.2.1 k m Kp Km K0 h
  rw [← zpow_neg, val_unit_T_zpow, val_unit_T_zpow] at h1
  rw [quantumLinkPolynomial_eq_mul n hQ, quantumLinkPolynomial_eq_mul n hQ,
    quantumLinkPolynomial_eq_mul n hQ]
  linear_combination quantumUnknotValue n * h1

/-- The skein relation `q ^ n P_n(L₊) - q ^ (-n) P_n(L₋) = (q - q⁻¹) P_n(L₀)` for three links
that have diagrams which form a skein triple of diagrams. -/
theorem quantumLinkPolynomial_skein_of_isLinkSkeinTriple (n : ℤ) {k m : ℕ}
    {Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ}
    {K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m.succ}
    (h : Diagram.IsLinkSkeinTriple Kp Km K0) :
    T n * quantumLinkPolynomial n Kp - T (-n) * quantumLinkPolynomial n Km =
      (T 1 - T (-1)) * quantumLinkPolynomial n K0 := by
  obtain ⟨Q, hQ⟩ := exists_isHomflyPolynomial_T_zpow n
  have h1 := hQ.linkSkein h
  rw [← zpow_neg, val_unit_T_zpow, val_unit_T_zpow] at h1
  rw [quantumLinkPolynomial_eq_mul n hQ, quantumLinkPolynomial_eq_mul n hQ,
    quantumLinkPolynomial_eq_mul n hQ]
  linear_combination quantumUnknotValue n * h1

/-- The polynomial `P_0` satisfies the skein relation
`P_0(L₊) - P_0(L₋) = (q - q⁻¹) P_0(L₀)` of the Conway polynomial in the variable `q - q⁻¹`. -/
theorem quantumLinkPolynomial_zero_skein {k m : ℕ}
    {Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ}
    {K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m.succ}
    (h : Knot.IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0) :
    quantumLinkPolynomial 0 Kp - quantumLinkPolynomial 0 Km =
      (T 1 - T (-1)) * quantumLinkPolynomial 0 K0 := by
  have h1 := quantumLinkPolynomial_skein 0 h
  rw [neg_zero, T_zero, one_mul, one_mul] at h1
  exact h1

/-- A function on links that takes the same value on equivalent links, has the value of `P_n` on
the unknot and satisfies the skein relation of `P_n` is `P_n`: the normalisation on the unknot
and the skein relation determine the polynomial. -/
theorem eq_quantumLinkPolynomial_of_skein (n : ℤ)
    (R : (k : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ →
      LaurentPolynomial ℤ)
    (hR : ∀ (k : ℕ) (L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      k.succ), L.Equivalent L' → R k L = R k L')
    (hu : R 0 unknot.toSphere = quantumUnknotValue n)
    (hs : ∀ (k m : ℕ)
      (Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ)
      (K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m.succ),
      Knot.IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0 →
        T n * R k Kp - T (-n) * R k Km = (T 1 - T (-1)) * R m K0)
    {k : ℕ} (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ) :
    R k L = quantumLinkPolynomial n L := by
  have hT : (((isUnit_T (1 : ℤ)).unit ^ n : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      T n := val_unit_T_zpow n
  have hT' : ((((isUnit_T (1 : ℤ)).unit ^ n)⁻¹ : (LaurentPolynomial ℤ)ˣ) :
      LaurentPolynomial ℤ) = T (-n) := by
    rw [← zpow_neg, val_unit_T_zpow]
  exact Knot.skein_unique_ball_toSphere (F := R) (G := fun _ K => quantumLinkPolynomial n K)
    ((isUnit_T (1 : ℤ)).unit ^ n).isUnit
    ((isUnit_T (1 : ℤ)).unit ^ n)⁻¹.isUnit isLeftRegular_T_sub_T_neg
    (fun k K K' hK => hR k K K' hK.equivalent)
    (fun k K K' hK => quantumLinkPolynomial_eq_of_equivalent n hK.equivalent)
    (fun k m Kp Km K0 hK => by rw [hT, hT']; exact hs k m Kp Km K0 hK)
    (fun k m Kp Km K0 hK => by
      rw [hT, hT']; exact quantumLinkPolynomial_skein n hK)
    (hu.trans (quantumLinkPolynomial_unknot n).symm) k L

/-- The polynomial `P_n(L)` is the value on the unknot times the value, on every oriented diagram
of `L`, of every function on oriented diagrams that satisfies `LinkPoly.IsHomflyPT` with the
parameters `q ^ n` and `q - q⁻¹`. -/
theorem quantumLinkPolynomial_eq_of_isHomflyPT (n : ℤ)
    {F : (Σ D : Diagram.PD, D.Orientation) → LaurentPolynomial ℤ}
    (hF : LinkPoly.IsHomflyPT ((isUnit_T (1 : ℤ)).unit ^ n) (T 1 - T (-1)) F) {k : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ)
    (D : Σ D : Diagram.PD, D.Orientation) (hD : D.1.IsDiagramOfSphere D.2 L) :
    quantumLinkPolynomial n L = quantumUnknotValue n * F D := by
  obtain ⟨Q, hQ⟩ := exists_isHomflyPolynomial_T_zpow n
  rw [quantumLinkPolynomial_eq_mul n hQ,
    InvariantSanity.eq_of_isHomflyPT hQ hF k L D hD]

/-! ### Values -/

/-- The polynomial `P_1` is `1` on every link. -/
theorem quantumLinkPolynomial_one {k : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ) :
    quantumLinkPolynomial 1 L = 1 := by
  have hQ : IsHomflyPolynomial ((isUnit_T (1 : ℤ)).unit ^ (1 : ℤ)) (T 1 - T (-1))
      (fun _ _ => (1 : LaurentPolynomial ℤ)) := by
    refine ⟨fun _ _ _ _ => rfl, rfl, fun n m Kp Km K0 _ => ?_,
      isLeftRegular_T_sub_T_neg⟩
    rw [← zpow_neg, val_unit_T_zpow, val_unit_T_zpow, mul_one, mul_one, mul_one]
  rw [quantumLinkPolynomial_eq_mul 1 hQ, quantumUnknotValue_one, mul_one]

/-- The trivial link with `k + 1` components has the polynomial `P_n` equal to the value on the
unknot times `[n] ^ k`; for `n > 0` this is `[n] ^ (k + 1)`. -/
theorem quantumLinkPolynomial_unlink (n : ℤ) (k : ℕ) :
    quantumLinkPolynomial n (unlink (k + 1)).toSphere =
      quantumUnknotValue n * QuantumGroup.qInt (isUnit_T (1 : ℤ)).unit n ^ k := by
  obtain ⟨Q, hQ⟩ := exists_isHomflyPolynomial_T_zpow n
  have h1 := InvariantSanity.unlink_value hQ k
  rw [← zpow_neg, val_unit_T_zpow, val_unit_T_zpow, ← T_sub_T_neg_mul_qInt n, mul_pow] at h1
  have h2 : Q k (unlink (k + 1)).toSphere =
      QuantumGroup.qInt (R := LaurentPolynomial ℤ) (isUnit_T (1 : ℤ)).unit n ^ k :=
    (isLeftRegular_T_sub_T_neg.pow k) h1
  rw [quantumLinkPolynomial_eq_mul n hQ, h2]

/-- The trivial link with two components has the polynomial `P_n` equal to the value on the
unknot times `[n]`. -/
theorem quantumLinkPolynomial_unlink_two (n : ℤ) :
    quantumLinkPolynomial n (unlink 2).toSphere =
      quantumUnknotValue n * QuantumGroup.qInt (isUnit_T (1 : ℤ)).unit n := by
  rw [quantumLinkPolynomial_unlink n 1, pow_one]

/-- The polynomial `P_0` of the trivial link with two components is `0`. -/
theorem quantumLinkPolynomial_zero_unlink_two :
    quantumLinkPolynomial 0 (unlink 2).toSphere = 0 := by
  rw [quantumLinkPolynomial_unlink_two, QuantumGroup.qInt_zero, mul_zero]

/-- The polynomial `P_2` of the trivial link with two components is `(q + q⁻¹) ^ 2`. -/
theorem quantumLinkPolynomial_two_unlink_two :
    quantumLinkPolynomial 2 (unlink 2).toSphere = (T 1 + T (-1)) ^ 2 := by
  rw [quantumLinkPolynomial_unlink_two, ← quantumUnknotValue_of_pos two_pos,
    quantumUnknotValue_two, sq]

/-- The left-handed trefoil has the polynomial `P_n` equal to the value on the unknot times
`2 q ^ (2 n) - q ^ (4 n) + q ^ (2 n) (q - q⁻¹) ^ 2`. -/
theorem quantumLinkPolynomial_leftTrefoil (n : ℤ) :
    quantumLinkPolynomial n leftTrefoil.toSphere =
      quantumUnknotValue n * (2 * T (2 * n) - T (4 * n) + T (2 * n) * (T 1 - T (-1)) ^ 2) := by
  obtain ⟨Q, hQ⟩ := exists_isHomflyPolynomial_T_zpow n
  obtain ⟨F, hF⟩ := LinkPoly.exists_isHomflyPT ((isUnit_T (R := ℤ) (1 : ℤ)).unit ^ n)
    (T 1 - T (-1) : LaurentPolynomial ℤ)
    (QuantumGroup.qInt (R := LaurentPolynomial ℤ) (isUnit_T (1 : ℤ)).unit n)
    (by rw [← zpow_neg, val_unit_T_zpow, val_unit_T_zpow, T_sub_T_neg_mul_qInt])
  open InvariantSanity in
  have h1 := (eq_of_isHomflyPT hQ hF 0 _ ⟨_, _⟩
    Diagram.PD.PresentsSanity.isDiagramOfSphere_leftTrefoil).trans
      (LinkPoly.HomflySanity.trefoilLeft_value hF)
  rw [val_unit_T_zpow, T_pow, T_pow] at h1
  rw [quantumLinkPolynomial_eq_mul n hQ, h1]
  norm_num

/-- The left-handed trefoil has the polynomial `P_2` equal to `q + q ^ 3 + q ^ 5 - q ^ 9`, its
Jones polynomial `t⁻¹ + t⁻³ - t⁻⁴` at `t = q⁻²` times `q + q⁻¹`. -/
theorem quantumLinkPolynomial_two_leftTrefoil :
    quantumLinkPolynomial 2 leftTrefoil.toSphere = T 1 + T 3 + T 5 - T 9 := by
  rw [quantumLinkPolynomial_leftTrefoil, quantumUnknotValue_two]
  simp only [sq, two_mul, mul_add, add_mul, mul_sub, sub_mul, ← T_add]
  norm_num
  abel

/-- The left-handed trefoil has the polynomial `P_0` equal to `q ^ 2 - 1 + q ^ (-2)`, its
Alexander polynomial `t - 1 + t⁻¹` at `t = q ^ 2`. -/
theorem quantumLinkPolynomial_zero_leftTrefoil :
    quantumLinkPolynomial 0 leftTrefoil.toSphere = T 2 - 1 + T (-2) := by
  rw [quantumLinkPolynomial_leftTrefoil, quantumUnknotValue_zero]
  simp only [sq, mul_add, mul_sub, sub_mul, ← T_add, mul_zero, T_zero, one_mul, mul_one]
  norm_num
  abel

/-- The standard Hopf link, whose linking number is `-1`, has the polynomial `P_n` equal to the
value on the unknot times `q ^ (2 n) [n] - q ^ n (q - q⁻¹)`. -/
theorem quantumLinkPolynomial_hopfLink (n : ℤ) :
    quantumLinkPolynomial n hopfLink.toSphere =
      quantumUnknotValue n * (T (2 * n) * QuantumGroup.qInt (isUnit_T (1 : ℤ)).unit n -
        T n * (T 1 - T (-1))) := by
  obtain ⟨Q, hQ⟩ := exists_isHomflyPolynomial_T_zpow n
  have h1 := hopfLink_value
    (δ := QuantumGroup.qInt (R := LaurentPolynomial ℤ) (isUnit_T (1 : ℤ)).unit n)
    (by rw [← zpow_neg, val_unit_T_zpow, val_unit_T_zpow, T_sub_T_neg_mul_qInt])
    hQ
  rw [val_unit_T_zpow, T_pow] at h1
  rw [quantumLinkPolynomial_eq_mul n hQ, h1]
  norm_num

/-- The standard Hopf link has the polynomial `P_2` equal to `1 + q ^ 2 + q ^ 4 + q ^ 6`. -/
theorem quantumLinkPolynomial_two_hopfLink :
    quantumLinkPolynomial 2 hopfLink.toSphere = 1 + T 2 + T 4 + T 6 := by
  rw [quantumLinkPolynomial_hopfLink, ← quantumUnknotValue_of_pos two_pos, quantumUnknotValue_two]
  simp only [mul_add, add_mul, mul_sub, ← T_add]
  norm_num
  abel

/-- The standard Hopf link has the polynomial `P_0` equal to `q⁻¹ - q`. -/
theorem quantumLinkPolynomial_zero_hopfLink :
    quantumLinkPolynomial 0 hopfLink.toSphere = T (-1) - T 1 := by
  rw [quantumLinkPolynomial_hopfLink, quantumUnknotValue_zero, QuantumGroup.qInt_zero]
  simp only [mul_zero, T_zero, one_mul, zero_sub, neg_sub]

/-- The mirror image of the standard Hopf link has the polynomial `P_n` equal to the value on
the unknot times `q ^ (-n) (q - q⁻¹) + q ^ (-2 n) [n]`. -/
theorem quantumLinkPolynomial_hopfLink_mirror (n : ℤ) :
    quantumLinkPolynomial n hopfLink.mirror.toSphere =
      quantumUnknotValue n * (T (-n) * (T 1 - T (-1)) +
        T (-(2 * n)) * QuantumGroup.qInt (isUnit_T (1 : ℤ)).unit n) := by
  obtain ⟨Q, hQ⟩ := exists_isHomflyPolynomial_T_zpow n
  have h1 := hopfLink_mirror_value
    (δ := QuantumGroup.qInt (R := LaurentPolynomial ℤ) (isUnit_T (1 : ℤ)).unit n)
    (by rw [← zpow_neg, val_unit_T_zpow, val_unit_T_zpow, T_sub_T_neg_mul_qInt])
    hQ
  rw [← zpow_neg, val_unit_T_zpow, T_pow] at h1
  rw [quantumLinkPolynomial_eq_mul n hQ, h1]
  norm_num

/-- The mirror image of the standard Hopf link has the polynomial `P_2` equal to
`1 + q ^ (-2) + q ^ (-4) + q ^ (-6)`. -/
theorem quantumLinkPolynomial_two_hopfLink_mirror :
    quantumLinkPolynomial 2 hopfLink.mirror.toSphere = 1 + T (-2) + T (-4) + T (-6) := by
  rw [quantumLinkPolynomial_hopfLink_mirror, ← quantumUnknotValue_of_pos two_pos,
    quantumUnknotValue_two]
  simp only [mul_add, add_mul, mul_sub, ← T_add]
  norm_num
  abel

/-- On the Hopf link, passing to the mirror image changes `P_2` by the exchange of `q` and
`q⁻¹`. -/
theorem quantumLinkPolynomial_two_hopfLink_mirror_eq_invert :
    quantumLinkPolynomial 2 hopfLink.mirror.toSphere =
      invert (quantumLinkPolynomial 2 hopfLink.toSphere) := by
  rw [quantumLinkPolynomial_two_hopfLink_mirror, quantumLinkPolynomial_two_hopfLink]
  simp only [map_add, map_one, invert_T]

/-! ### Negative `n` -/

/-- The polynomial `P_{-2}` of the unknot is `q + q⁻¹`, the value of `P_2`. -/
theorem quantumLinkPolynomial_neg_two_unknot :
    quantumLinkPolynomial (-2) unknot.toSphere = T 1 + T (-1) := by
  rw [quantumLinkPolynomial_unknot, quantumUnknotValue_neg, quantumUnknotValue_two]

/-- The polynomial `P_{-2}` of the trivial link with two components is `-(q + q⁻¹) ^ 2`: the
substitution `l⁻¹ = q ^ (-2)` gives the HOMFLY polynomial `(l⁻¹ - l) m⁻¹` of this link the value
`[-2] = -[2]`. -/
theorem quantumLinkPolynomial_neg_two_unlink_two :
    quantumLinkPolynomial (-2) (unlink 2).toSphere = -(T 1 + T (-1)) ^ 2 := by
  rw [quantumLinkPolynomial_unlink_two, quantumUnknotValue_neg, quantumUnknotValue_two,
    QuantumGroup.qInt_neg, ← quantumUnknotValue_of_pos two_pos, quantumUnknotValue_two, sq,
    mul_neg]

/-- The left-handed trefoil has the polynomial `P_{-2}` equal to
`q⁻¹ + q ^ (-3) + q ^ (-5) - q ^ (-9)`. -/
theorem quantumLinkPolynomial_neg_two_leftTrefoil :
    quantumLinkPolynomial (-2) leftTrefoil.toSphere = T (-1) + T (-3) + T (-5) - T (-9) := by
  rw [quantumLinkPolynomial_leftTrefoil, quantumUnknotValue_neg, quantumUnknotValue_two]
  simp only [sq, two_mul, mul_add, add_mul, mul_sub, sub_mul, ← T_add]
  norm_num
  abel

/-- On the left-handed trefoil, the polynomial `P_{-2}` is `P_2` with `q` and `q⁻¹` exchanged. -/
theorem quantumLinkPolynomial_neg_two_leftTrefoil_eq_invert :
    quantumLinkPolynomial (-2) leftTrefoil.toSphere =
      invert (quantumLinkPolynomial 2 leftTrefoil.toSphere) := by
  rw [quantumLinkPolynomial_neg_two_leftTrefoil, quantumLinkPolynomial_two_leftTrefoil]
  simp only [map_add, map_sub, invert_T]

/-! ### What the polynomial tells apart -/

/-- The value at `q = 2` of a Laurent polynomial with integer coefficients. -/
theorem eval₂_two_T (j : ℤ) :
    eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero) (T j) = 2 ^ j := by
  rw [eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]

/-- The polynomial `P_2` of the unknot is not `1`: the normalisation by `[n]` matters. -/
theorem quantumLinkPolynomial_two_unknot_ne_one :
    quantumLinkPolynomial 2 unknot.toSphere ≠ 1 := by
  rw [quantumLinkPolynomial_two_unknot]
  intro h
  have h1 := congrArg (eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero)) h
  simp only [map_add, map_one, eval₂_two_T] at h1
  norm_num at h1

/-- The polynomial `P_2` tells the left-handed trefoil from the unknot. -/
theorem quantumLinkPolynomial_two_leftTrefoil_ne_unknot :
    quantumLinkPolynomial 2 leftTrefoil.toSphere ≠ quantumLinkPolynomial 2 unknot.toSphere := by
  rw [quantumLinkPolynomial_two_leftTrefoil, quantumLinkPolynomial_two_unknot]
  intro h
  have h1 := congrArg (eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero)) h
  simp only [map_add, map_sub, eval₂_two_T] at h1
  norm_num at h1

/-- The polynomial `P_0` tells the left-handed trefoil from the unknot. -/
theorem quantumLinkPolynomial_zero_leftTrefoil_ne_unknot :
    quantumLinkPolynomial 0 leftTrefoil.toSphere ≠ quantumLinkPolynomial 0 unknot.toSphere := by
  rw [quantumLinkPolynomial_zero_leftTrefoil, quantumLinkPolynomial_zero_unknot]
  intro h
  have h1 := congrArg (eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero)) h
  simp only [map_add, map_sub, map_one, eval₂_two_T] at h1
  norm_num at h1

/-- The polynomial `P_2` tells the Hopf link from its mirror image. -/
theorem quantumLinkPolynomial_two_hopfLink_ne_mirror :
    quantumLinkPolynomial 2 hopfLink.toSphere ≠
      quantumLinkPolynomial 2 hopfLink.mirror.toSphere := by
  rw [quantumLinkPolynomial_two_hopfLink, quantumLinkPolynomial_two_hopfLink_mirror]
  intro h
  have h1 := congrArg (eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero)) h
  simp only [map_add, map_one, eval₂_two_T] at h1
  norm_num at h1

/-- The polynomials `P_2` and `P_3` differ on the unknot. -/
theorem quantumLinkPolynomial_two_unknot_ne_three :
    quantumLinkPolynomial 2 unknot.toSphere ≠ quantumLinkPolynomial 3 unknot.toSphere := by
  intro h
  have h2 := T_sub_T_neg_mul_quantumUnknotValue (n := 2) (by norm_num)
  have h3 := T_sub_T_neg_mul_quantumUnknotValue (n := 3) (by norm_num)
  rw [← quantumLinkPolynomial_unknot, h, quantumLinkPolynomial_unknot, h3] at h2
  have h1 := congrArg (eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero)) h2
  simp only [map_sub, eval₂_two_T] at h1
  norm_num at h1

end Homfly.QuantumLinkPolynomialSanity
