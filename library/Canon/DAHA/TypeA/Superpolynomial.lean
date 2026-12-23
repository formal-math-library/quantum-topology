/-
Tilde-normalised DAHA-Jones polynomials and the superpolynomial that gives all ranks.
-/
import Canon.DAHA.TypeA.JonesPolynomial
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Normalised values and superpolynomials

Polynomials in `q`, `t` have the variables `0`, `1`.  A superpolynomial is a polynomial in `a`
over `ℤ[q][t, t⁻¹]`.

## Main definitions

* `DAHA.TypeA.IsTildeNormalization u v d F p`: for independent `u`, `v` and `d > 0`, `F` is a
  monomial in `u`, `v` times `p(q, t)`, with `q = u^d`, `t = v^2`, and `p` has non-zero constant
  term.
* `Supplements.IsTildeJonesPolynomial n r s b p`: `p` is the tilde-normalised DAHA-Jones
  polynomial of type `A_n` of the torus knot of type `(r, s)` in the colour `b`.
* `DAHA.TypeA.IsSuperpolynomial n₀ J HD`: `HD` is the DAHA superpolynomial of a torus knot in a
  colour, and `J n = HD(q, t, -t^(n+1))` their tilde-normalised DAHA-Jones polynomial of type `A_n`.
-/

noncomputable section

open MvPolynomial LaurentPolynomial

namespace DAHA.TypeA

/-- The tilde-normalisation of `F` for algebraically independent roots `u = q^(1/d)`, `v = t^(1/2)`
with `d > 0`: a polynomial `p` in `q = u^d` and `t = v^2` with integer coefficients and a constant
term that is not zero, such that `F` is a monomial `u^a v^b`, a product of fractional powers of
`q` and `t`, times `p(q, t)`.  The monomial is then the lowest one of `F` and `p` is the quotient
of `F` by it (`DAHA.TypeA.isTildeNormalization_iff_lowest`); there is at most one such `p`.

See more: cherednik-jones-polynomials-torus p.9
See more: cherednik-jones-polynomials-torus p.12
Convention: u = q^(1/d), v = t^(1/2) are independent and d > 0, as q, t are indeterminates; the lowest monomial has no coefficient (2 q gives 2; constant term 1 is a claim, not assumed); without a lowest monomial, or with a quotient not in ℤ[q, t] in integral powers, there is none. -/
def IsTildeNormalization {K : Type*} [Field K] (u v : Kˣ) (d : ℕ) (F : K)
    (p : MvPolynomial (Fin 2) ℤ) : Prop :=
  0 < d ∧ AlgebraicIndependent ℤ ![(u : K), (v : K)] ∧ coeff 0 p ≠ 0 ∧
    ∃ a b : ℤ, F = ((u ^ a * v ^ b : Kˣ) : K) *
      eval₂ (Int.castRingHom K) ![((u ^ d : Kˣ) : K), (v : K) ^ 2] p

/-- The inclusion of `ℤ[q, t]` in `ℤ[q][t, t⁻¹]`. -/
def qtToLaurent : MvPolynomial (Fin 2) ℤ →+* LaurentPolynomial (Polynomial ℤ) :=
  eval₂Hom (Int.castRingHom _) ![LaurentPolynomial.C Polynomial.X, T 1]

end DAHA.TypeA

namespace Supplements

open DAHA.TypeA

/-- `p` is the tilde-normalised DAHA-Jones polynomial of type `A_n` of the torus knot of type
`(r, s)` in the colour `b`, a partition.  The roots `u = q^(1/(2N))`, `N = n + 1`, and
`v = t^(1/2)` are the variables of the field of rational functions. -/
def IsTildeJonesPolynomial (n : ℕ) (r s : ℤ) (b : YoungDiagram)
    (p : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∃ (u v : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) (F : FractionRing (MvPolynomial (Fin 2) ℚ)),
    u.1 = algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0) ∧
      v.1 = algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1) ∧
        IsWeightJonesPolynomial n u v r s b F ∧ IsTildeNormalization u v (2 * (n + 1)) F p

end Supplements

namespace DAHA.TypeA

open Supplements

/-- `HD` is the DAHA superpolynomial `HD_(r,s)(b; q, t, a)` of a torus knot, of type `(r, s)`, in a
colour, the partition `b`, and `J n` is its value in the rank `n`, for every `n ≥ n₀`: the
substitution `a ↦ -t^(n+1)` carries `HD`, a polynomial in `a` over `ℤ[q][t, t⁻¹]`, to `J n`, and
`J n` is the tilde-normalised DAHA-Jones polynomial of type `A_n` of this torus knot in this colour.
Every torus knot has in every colour exactly one such `HD`, and at `t = q`, `a ↦ -a` this is the
HOMFLYPT invariant of the torus knot in this colour, divided by that of the unknot, up to a
monomial: `Supplements.exists_isSuperpolynomial_iff_eq`.

See more: cherednik-jones-polynomials-torus p.12
See more: gorsky-negut-refined-knot-invariants p.8
Convention: (r, s), b are given through J, their tilde-normalised DAHA-Jones polynomials in type A_n, n ≥ n₀. These determine HD: HOMFLYPT at t = q and constant term 1 at a = 0 are properties for r, s > 0, not part of this. Ranks below n₀ carry no condition; for ω_1, n₀ is 1. Gorsky and Neguț's u is -a.
Convention: HD has non-negative powers of a, q and integral, possibly negative, powers of t; a ↦ -t^(m+1) in rank m, as in the conjecture. n₀ = 0 adds the rank 0, that of GL_1, where all values are 1. Gorsky and Neguț's reduced polynomial is HD up to a monomial in q, t, u and their roots. -/
def IsSuperpolynomial (n₀ : ℕ) (J : ℕ → MvPolynomial (Fin 2) ℤ)
    (HD : Polynomial (LaurentPolynomial (Polynomial ℤ))) : Prop :=
  ∃ (r s : ℤ) (b : YoungDiagram), ∀ n : ℕ, n₀ ≤ n →
    HD.eval (-T ((n : ℤ) + 1)) = qtToLaurent (J n) ∧
      IsTildeJonesPolynomial n r s b (J n)

end DAHA.TypeA

end
