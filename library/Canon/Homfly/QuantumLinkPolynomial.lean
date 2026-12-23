/-
The quantum `sl(n)` link polynomial `P_n`, a specialisation of the HOMFLY polynomial.
-/
import Canon.Homfly.Polynomial
import Canon.Lemmas.Homfly.QuantumSpecialization
import Canon.QuantumGroup.QNumber

/-!
# The quantum `sl(n)` link polynomial

The HOMFLY polynomial `P_L(l, m)` of an oriented link `L` of the 3-sphere is an element of
`ℤ[l, l⁻¹, m, m⁻¹]`.  For an integer `n`, giving `l` the value `q ^ (-n)` and `m` the value
`q - q⁻¹` turns it into a rational function of one variable `q`, and the product of that function
with the value prescribed for the unknot is a Laurent polynomial in `q`: the quantum `sl(n)` link
polynomial `P_n(L)`.

## Main definitions

* `Homfly.quantumLinkPolynomial n L`: the polynomial `P_n(L)`, an element of `ℤ[q, q⁻¹]`.

## Main results

* `Homfly.exists_algebraMap_eq_quantumSpecialization`: the product of the value of the unknot
  with the image of `P_L(l, m)` under the substitution is the image of a Laurent polynomial in
  `q`.

## Implementation notes

The difference `q - q⁻¹` has no inverse in `ℤ[q, q⁻¹]`, while `m` has one in
`ℤ[l, l⁻¹, m, m⁻¹]`, so the substitution is a ring homomorphism `Homfly.quantumSubstitution n`
into the field of fractions of `ℤ[q, q⁻¹]`.  The definition takes, by `Classical.choose`, the
Laurent polynomial whose image in that field is the product of the value of the unknot with the
image of `P_L(l, m)`; there is only one, the map to the field of fractions being injective.
-/

open scoped Manifold

namespace Homfly

open LaurentPolynomial

/-- The substitution `l = q ^ (-n)`, `m = q - q⁻¹`: the ring homomorphism from
`ℤ[l, l⁻¹, m, m⁻¹]` to the field of fractions of `ℤ[q, q⁻¹]` that sends `l` to `q ^ (-n)` and `m`
to `q - q⁻¹`.  Here `ℤ[l, l⁻¹, m, m⁻¹]` is the ring of Laurent polynomials in `m` over the
Laurent polynomials in `l`, as for `Homfly.polynomial`. -/
noncomputable def quantumSubstitution (n : ℤ) :
    LaurentPolynomial (LaurentPolynomial ℤ) →+* FractionRing (LaurentPolynomial ℤ) :=
  eval₂
    ((algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))).comp
      (eval₂ (Int.castRingHom (LaurentPolynomial ℤ)) ((isUnit_T (1 : ℤ)).unit ^ (-n))))
    (Units.mk0
      (algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ)) (T 1 - T (-1)))
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 T_sub_T_neg_ne_zero))

/-- The value of the quantum `sl(n)` link polynomial on the unknot, an element of `ℤ[q, q⁻¹]`:
the quantum integer `[n] = (q ^ n - q ^ (-n)) / (q - q⁻¹)` for `n > 0`, the number `1` for
`n = 0`, and the quantum integer `[-n]` for `n < 0`. -/
noncomputable def quantumUnknotValue (n : ℤ) : LaurentPolynomial ℤ :=
  if n = 0 then 1 else QuantumGroup.qInt (isUnit_T (1 : ℤ)).unit |n|

/-- The rational function of `q` obtained from the HOMFLY polynomial `P_L(l, m)` of an oriented
link `L` by the substitution and the normalisation: the product, in the field of fractions of
`ℤ[q, q⁻¹]`, of the value prescribed for the unknot with `P_L(q ^ (-n), q - q⁻¹)`. -/
noncomputable def quantumSpecialization (n : ℤ) {k : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ) :
    FractionRing (LaurentPolynomial ℤ) :=
  algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ)) (quantumUnknotValue n) *
    quantumSubstitution n (polynomial L)

/-- For every integer `n` and every oriented link `L` of the 3-sphere with at least one component
the rational function `Homfly.quantumSpecialization n L` is the image of a Laurent polynomial in
`q` with integer coefficients. -/
theorem exists_algebraMap_eq_quantumSpecialization (n : ℤ) {k : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ) :
    ∃ p : LaurentPolynomial ℤ,
      algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ)) p =
        quantumSpecialization n L := by
  obtain ⟨Q, hQ⟩ := exists_isHomflyPolynomial_T_zpow n
  refine ⟨quantumUnknotValue n * Q k L, ?_⟩
  rw [quantumSpecialization, map_mul, map_polynomial_eq_of_isHomflyPolynomial
    (quantumSubstitution n) (algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ)))
    ?_ ?_ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 T_sub_T_neg_ne_zero) hQ L]
  · rw [quantumSubstitution, eval₂_C, RingHom.comp_apply, eval₂_T, ← zpow_mul, neg_mul_neg,
      mul_one]
  · rw [quantumSubstitution, eval₂_T, zpow_one, Units.val_mk0]

/-- The quantum `sl(n)` link polynomial `P_n(L)` of an oriented link `L` of the 3-sphere with at
least one component, for an integer `n`: the Laurent polynomial in `q` with integer coefficients
that is obtained from the HOMFLY polynomial `P_L(l, m)` by the substitution `l⁻¹ = q ^ n`,
`m = q - q⁻¹` and the normalisation by the value on the unknot.  For `n > 0` the unknot has the
value `[n] = (q ^ n - q ^ (-n)) / (q - q⁻¹)` and `P_n(L) = [n] * P_L(q ^ (-n), q - q⁻¹)`; for
`n = 0` the unknot has the value `1` and `P_0(L) = P_L(1, q - q⁻¹)`.

The substitution takes place in the field of fractions of `ℤ[q, q⁻¹]`, in which `q - q⁻¹` has an
inverse, and `P_n(L)` is the Laurent polynomial whose image there is the product
`Homfly.quantumSpecialization n L` of the value of the unknot with the image of `P_L(l, m)`.
There is such a Laurent polynomial (`Homfly.exists_algebraMap_eq_quantumSpecialization`), and
only one, since `ℤ[q, q⁻¹]` is a subring of its field of fractions.

See more: khovanov-rozansky-matrix-factorizations-i p.2
See more: khovanov-rozansky-matrix-factorizations-i p.2
Convention: in `Homfly.polynomial L` the outer variable is `m` and the variable of the coefficients is `l`; `q` is `LaurentPolynomial.T 1`; links lie in the 3-sphere; for `n < 0`, where the source names no value on the unknot, the unknot has the value for `sl(-n)`, the quantum integer of `-n`. -/
noncomputable def quantumLinkPolynomial (n : ℤ) {k : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ) :
    LaurentPolynomial ℤ :=
  Classical.choose (exists_algebraMap_eq_quantumSpecialization n L)

end Homfly
