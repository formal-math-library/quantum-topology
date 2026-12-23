/-
The genus two Macdonald polynomials of Arthamonov and Shakirov, by their Pieri rule.
-/
import Canon.DAHA.GenusTwo.Operators

/-!
# Genus two Macdonald polynomials

A genus two Macdonald family is a family of rational functions indexed by triples of integers,
zero off the admissible triples, one at the zero triple and satisfying the three Pieri rules with
the coefficients of Arthamonov and Shakirov.  With `u = q^{1/4}` and `w = t^{1/4}` the bracket
`[n, m]` is evaluated at doubled arguments, so that all exponents are integers.

## Main definitions

* `GenusTwoDAHA.IsAdmissible j`: the admissible triples.
* `GenusTwoDAHA.bracket u w N M`: the bracket `[N/2, M/2]`.
* `GenusTwoDAHA.pieriCoefficient u w a b j₁ j₂ j₃`: the coefficient `C_{a,b}(j₁, j₂, j₃)`.
* `GenusTwoDAHA.pieriRightSide u w Ψ j k`: the right side of one Pieri rule.
* `GenusTwoDAHA.IsMacdonaldFamily u w Ψ`: the defining recursion.
-/

noncomputable section

namespace GenusTwoDAHA

/-- A triple of integers is **admissible** when its entries are non-negative, satisfy the three
triangle inequalities and have even sum.

See more: arthamonov-shakirov-genus-two-generalization p.2 -/
def IsAdmissible (j : Fin 3 → ℤ) : Prop :=
  (∀ k, 0 ≤ j k) ∧ (∀ k, j k ≤ j (k + 1) + j (k + 2)) ∧ Even (j 0 + j 1 + j 2)

variable {K : Type*} [Field K]

/-- The bracket `[N/2, M/2]`, that is
`(q^{N/4} t^{M/4} - q^{-N/4} t^{-M/4}) / (q^{1/2} - q^{-1/2})`. -/
def bracket (u w : Kˣ) (N M : ℤ) : K :=
  ((u : K) ^ N * (w : K) ^ M - (u : K) ^ (-N) * (w : K) ^ (-M)) /
    ((u : K) ^ (2 : ℤ) - (u : K) ^ (-2 : ℤ))

/-- The **Pieri coefficient** `C_{a,b}(j₁, j₂, j₃)` of Arthamonov and Shakirov.

See more: cooke-samuelson-genus-two-skein p.22
Convention: any two units stand for the fourth roots; a zero denominator gives `0`, outside the source's domain, where parameters are generic; the brackets of `j₂` in the denominator have `(b + 3)/2`, as Cooke and Samuelson print; the first paper prints `(a + 3)/2`, which looks like a misprint, as with it the Pieri rules, as we formalise them, fail to commute. -/
def pieriCoefficient (u w : Kˣ) (a b j₁ j₂ j₃ : ℤ) : K :=
  ((a * b : ℤ) : K) * (bracket u w (a * j₁ + b * j₂ + j₃) (a + b + 2) *
      bracket u w (a * j₁ + b * j₂ - j₃) (a + b) *
      bracket u w (2 * (j₁ - 1)) 4 * bracket u w (2 * (j₂ - 1)) 4) /
    (bracket u w (2 * j₁) (a + 3) * bracket u w (2 * (j₁ - 1)) (a + 3) *
      bracket u w (2 * j₂) (b + 3) * bracket u w (2 * (j₂ - 1)) (b + 3))

/-- The right side of the Pieri rule that leaves out the entry `k` of the triple `j`: the sum
over `a, b ∈ {1, -1}` of the coefficient times the value at the neighbour `j + a eᵢ + b eₗ`,
where `i = k + 1` and `l = k + 2` are the other two entries. -/
def pieriRightSide (u w : Kˣ) (Ψ : (Fin 3 → ℤ) → RatFun K) (j : Fin 3 → ℤ) (k : Fin 3) :
    RatFun K :=
  ∑ a ∈ ({1, -1} : Finset ℤ), ∑ b ∈ ({1, -1} : Finset ℤ),
    pieriCoefficient u w a b (j (k + 1)) (j (k + 2)) (j k) •
      Ψ (j + Pi.single (k + 1) a + Pi.single (k + 2) b)

/-- A family `Ψ` of rational functions in the three variables is a family of **genus two
Macdonald polynomials**: its members are Laurent polynomials, it is zero off the admissible
triples, its value at `(0, 0, 0)` is `1`, and multiplication by `x_{ij} + x_{ij}⁻¹` changes the
entries `i` and `j` by one each with the Pieri coefficients.

See more: arthamonov-shakirov-genus-two-generalization p.2
See more: cooke-samuelson-genus-two-skein p.22
Convention: the three rules are one rule indexed by the entry `k` left out, the other two being read in the cyclic order `k + 1`, `k + 2`; the coefficient is symmetric in these two, so this is the order of the source. -/
def IsMacdonaldFamily (u w : Kˣ) (Ψ : (Fin 3 → ℤ) → RatFun K) : Prop :=
  (∀ j, ¬ IsAdmissible j → Ψ j = 0) ∧ Ψ 0 = 1 ∧
    (∀ j, IsAdmissible j → ∀ k : Fin 3,
      (X k + (X k)⁻¹) * Ψ j = pieriRightSide u w Ψ j k) ∧
    ∀ j, Ψ j ∈ Set.range (AddMonoidAlgebra.lift K (RatFun K) (Fin 3 → ℤ) monomialHom)

end GenusTwoDAHA
