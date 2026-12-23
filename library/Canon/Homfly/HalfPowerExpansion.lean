import Canon.Homfly.TwoVariableField
import Canon.Lemmas.DAHA.TypeA.Stable.Orders

/-!
# Expansion of rational functions in `a` and `q` in powers of `q ^ (1/2)`

Coloured HOMFLY-PT invariants are rational functions in `a` and `q`; their Euler characteristics
are Laurent series in `q ^ (1/2)`.  The two are compared after expanding at `q = 0`.

## Main definitions

* `Homfly.halfPowerExpansion`: the expansion `ℚ(a, q) → ℚ(a)((q ^ (1/2)))`.
* `Homfly.IsMonomialSubstitution`: a substitution of signed monomials in `q ^ (1/2)` and `a` in a
  Laurent series in `q` over Laurent polynomials in `t`.
-/

noncomputable section

namespace Homfly

/-- Doubling of exponents. -/
def doubleExponent : ℤ →+ ℤ := AddMonoidHom.mulLeft 2

/-- The expansion of an element of `ℚ(a, q)` as a Laurent series in `v = q ^ (1/2)` with
coefficients in `ℚ(a)`: the expansion at `q = 0`, with `q = v ^ 2`.

See more: webster-williamson-geometric-construction-colored p.27
Convention: the indeterminate of the series is `v = q ^ (1/2)`, so odd powers have coefficient zero; `a` of `ℚ(a)` is `RatFunc.X`. -/
def halfPowerExpansion : AQField →+* LaurentSeries (RatFunc ℚ) :=
  (HahnSeries.embDomainRingHom doubleExponent
    (fun x y h => mul_left_cancel₀ two_ne_zero h)
    (fun x y => by simp [doubleExponent])).comp DAHA.TypeA.rightOrderHom

/-- The series `S` in `v = q ^ (1/2)` is the result of substituting in the series `χ` in `q` over
the Laurent polynomials in `t` the signed monomial `σ a ^ α v ^ β` for `q` and `τ a ^ γ v ^ δ` for
`t`: for every exponent `e` only finitely many monomials `q ^ j t ^ l` of `χ` go to the power
`v ^ e`, and their images add up to the coefficient of `v ^ e` in `S`.

See more: webster-williamson-geometric-construction-colored p.27
Convention: the two images are given as triples (sign, exponent of `a`, exponent of `v`), `v ^ 2` being the `q` of `Homfly.halfPowerExpansion`; a relation, which holds for no `S` when the substitution is not defined on `χ`. -/
def IsMonomialSubstitution (qImage tImage : ℤˣ × ℤ × ℤ)
    (χ : LaurentSeries (LaurentPolynomial ℤ)) (S : LaurentSeries (RatFunc ℚ)) : Prop :=
  ∀ e : ℤ,
    {p : ℤ × ℤ | qImage.2.2 * p.1 + tImage.2.2 * p.2 = e ∧ (χ.coeff p.1).coeff p.2 ≠ 0}.Finite ∧
      S.coeff e = ∑ᶠ (p : ℤ × ℤ) (_ : qImage.2.2 * p.1 + tImage.2.2 * p.2 = e),
        (((χ.coeff p.1).coeff p.2 * ((qImage.1 ^ p.1 * tImage.1 ^ p.2 : ℤˣ) : ℤ) : ℤ) : RatFunc ℚ)
          * RatFunc.X ^ (qImage.2.1 * p.1 + tImage.2.1 * p.2)

end Homfly
