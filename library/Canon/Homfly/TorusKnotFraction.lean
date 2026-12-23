/-
Invariants that are rational functions of `q^(1/2)` and `λ^(1/2)`.
-/
import Canon.Homfly.TorusKnotExpansion
import Canon.Homfly.TwoVariableField

/-!
# Elements of `ℚ(q^(1/2), λ^(1/2))` as families of series

The field `ℚ(q^(1/2), λ^(1/2))` is `Homfly.AQField`, with `a = λ^(1/2)` and `q` in the place of
`q^(1/2)`.  An invariant given for every number `l = λ^(1/2)` as a series in the coupling `g`,
`q^(1/2) = exp (g / 2)`, belongs to the field if one fraction gives all these series.

## Main definitions

* `Homfly.TorusKnot.IsExpansionFamily f W`: the series `W l` are the values of `f`.
* `Homfly.TorusKnot.IsRegularAtRank N f`: `f` can be specialised at `λ^(1/2) = q^(N/2)`.
-/

noncomputable section

namespace Homfly.TorusKnot

open MvPolynomial

/-- The point `(λ^(1/2), q^(1/2)) = (l, exp (g / 2))`. -/
def fieldPoint (l : ℂˣ) : Fin 2 → LaurentSeries ℂ :=
  ![HahnSeries.C (l : ℂ), qPow (1 / 2)]

/-- The family `W` is the element `f` of `ℚ(q^(1/2), λ^(1/2))`: `f` is a fraction of polynomials
whose denominator vanishes at no point `(l, exp (g / 2))`, and `W l` is its value there.

See more: bem-torus-knots-mirror p.4
See more: standard textbooks
Convention: the field is `ℚ(a, q)` with `a = λ^(1/2) = l` and `q` standing for `q^(1/2) = exp (g / 2)`; a fraction with a pole at some `l`, whatever the coupling, gives no family. -/
def IsExpansionFamily (f : AQField) (W : ℂˣ → LaurentSeries ℂ) : Prop :=
  ∃ num den : MvPolynomial (Fin 2) ℚ,
    f * algebraMap (MvPolynomial (Fin 2) ℚ) AQField den = algebraMap _ _ num ∧
      ∀ l : ℂˣ, aeval (fieldPoint l) den ≠ 0 ∧
        W l * aeval (fieldPoint l) den = aeval (fieldPoint l) num

/-- The element `f` of `ℚ(q^(1/2), λ^(1/2))` can be specialised at `λ^(1/2) = q^(N/2)`, the
parameters of rank `N`: it is a fraction whose denominator stays non-zero there.

See more: bem-torus-knots-mirror p.4
See more: standard textbooks
Convention: with `q` standing for `q^(1/2)` the substitution is `a ↦ q ^ N`; `N = 2` is `λ = q²`, that of the coloured Jones polynomials. -/
def IsRegularAtRank (N : ℕ) (f : AQField) : Prop :=
  ∃ num den : MvPolynomial (Fin 2) ℚ,
    aeval ![Polynomial.X ^ N, (Polynomial.X : Polynomial ℚ)] den ≠ 0 ∧
      f * algebraMap (MvPolynomial (Fin 2) ℚ) AQField den = algebraMap _ _ num

end Homfly.TorusKnot
