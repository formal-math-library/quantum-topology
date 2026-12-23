/-
Topological invariance and rank stabilisation of DAHA-Jones polynomials of torus knots.
-/
import Canon.DAHA.TypeA.JonesPolynomial
import Canon.DAHA.TypeA.Macdonald
import Canon.DAHA.TypeA.Superpolynomial
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# DAHA-Jones polynomials and superpolynomials of torus knots in type A

Over the field of rational functions in a root of `q` and in `t^(1/2)`.
-/

noncomputable section

open MvPolynomial Matrix

namespace DAHA.TypeA

/-- Topological invariance of the DAHA-Jones polynomials and superpolynomials of torus knots on
the weight lattice of `A_n`, for the colour `ω_1`; the field has `u = q^(1/(2N))`, `N = n + 1`,
and `v = t^(1/2)`.

Words in `τ₊`, `τ₋` map onto `PSL(2, ℤ)`, compatibly with their automorphisms, and `P_(ω_1)`
exists and is unique.  For coprime `r, s ≥ 1` there are values `J n`, each the one DAHA-Jones
polynomial of both `(r, s)` and `(s, r)`, by any of their words; `J n` has exactly one
tilde-normalisation `J' n` in `q = u^(2N)` and `t`, of constant term `1`, and `J' n = 1` for all
the pairs with an entry `1`, whose torus knots are the unknot; this family has exactly one
superpolynomial `HD(q, t, a)`, which gives all `J' n` at `a = -t^(n+1)` and is a polynomial in `t`
as well as in `q` and `a`.

First proved or stated (we believe): Cherednik (2014), DAHA-Jones polynomials of torus knots [word independence and symmetry]; Gorsky, Neguț (2013), Refined knot invariants and Hilbert schemes [existence of superpolynomials]; Cherednik (2011), Jones polynomials of torus knots via DAHA [conjectures].
See more: gorsky-negut-refined-knot-invariants p.8
Catalogue: qt-thm-w-topological-invariance-of-cherednik-s-daha-jones -/
theorem weightJonesValue_torusKnot_invariant :
    ∀ (u v : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ),
    (u : FractionRing (MvPolynomial (Fin 2) ℚ)) = algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0) →
    (v : FractionRing (MvPolynomial (Fin 2) ℚ)) = algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1) →
    let K := FractionRing (MvPolynomial (Fin 2) ℚ)
    let q : ℕ → Kˣ := fun n => u ^ (2 * (n + 1))
    let box := YoungDiagram.ofRowLens [1]
      (List.sortedGE_iff_pairwise.mpr (List.pairwise_singleton _ _))
    Function.Surjective modularImage ∧
    (∀ n, 1 ≤ n → ∀ g, weightTauWord n u v g = 1 → modularImage g = 1 ∨ modularImage g = -1) ∧
    (∀ n, 1 ≤ n → ∃! P, IsMacdonaldPolynomial (n := n) (q n) v box P) ∧
    ∀ r s : ℕ, 0 < r → 0 < s → r.Coprime s →
      ∃ (J : ℕ → K) (J' : ℕ → MvPolynomial (Fin 2) ℤ),
        (∀ n, 1 ≤ n → (∀ P, IsMacdonaldPolynomial (n := n) (q n) v box P → evalRho v P ≠ 0) ∧
          ∀ F, (IsWeightJonesPolynomial n u v r s box F ↔ F = J n) ∧
            (IsWeightJonesPolynomial n u v s r box F ↔ F = J n)) ∧
        (∀ n, 1 ≤ n → coeff 0 (J' n) = 1) ∧
        (r = 1 ∨ s = 1 → ∀ n, 1 ≤ n → J' n = 1) ∧
        (∀ n, 1 ≤ n → ∀ p, IsTildeNormalization u v (2 * (n + 1)) (J n) p ↔ p = J' n) ∧
        (∃! HD, IsSuperpolynomial 1 J' HD) ∧
        ∀ HD, IsSuperpolynomial 1 J' HD → ∀ (l : ℕ) (k : ℤ), k < 0 → (HD.coeff l).coeff k = 0 := by
  sorry

/-- Rank stabilisation of the DAHA-Jones polynomials of torus knots in the form of `GL_N`,
`N = n + 1`, over the field with `r = q^(1/2)` and `v = t^(1/2)`.

The polynomial representation is faithful, and words in `τ₊`, `τ₋` map onto `SL(2, ℤ)`, compatibly
with their automorphisms.  For coprime positive `m`, `k` and every partition `λ` there is one
superpolynomial `HD(q, t, a)` in `ℤ[q, t, t⁻¹, a]` for all ranks, whose value at `a = 0` is a
polynomial in `q`, `t` with constant term `1`: whenever `λ` has at most `N` parts, `P_λ` exists and
is unique, and the DAHA-Jones polynomial of `(m, k)` and `λ`, which all words with first column
`(m, k)` give, is `q^(c/2) t^(d/2) HD(q, t, -t^N)` for some integers `c`, `d`.

First proved or stated (we believe): Gorsky, Neguț (2013), Refined knot invariants and Hilbert schemes [proof of stabilisation]; Cherednik (2011), Jones polynomials of torus knots via DAHA [conjecture, announced proof]; Cherednik (2014), DAHA-Jones polynomials of torus knots [polynomiality, normalised form].
See more: cherednik-jones-polynomials-torus p.12
See more: cherednik-jones-polynomials-torus p.2
Convention: HD is an integer polynomial in q, a, t and t⁻¹ whose a⁰ part is in q, t with constant term 1, as in Cherednik's conjecture (p.12). With HD a polynomial also in t the claim, as we formalise it, fails in Lean (`not_exists_polynomial_superpolynomial`): at T(3,2), b = ω_2 the HD on p.61 has a term a q/t.
Catalogue: qt-thm-w-rank-stabilisation-of-type-a-daha-jones-polynomi -/
theorem exists_superpolynomial_jonesValue :
    ∀ (r v : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ),
    (r : FractionRing (MvPolynomial (Fin 2) ℚ)) = algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0) →
    (v : FractionRing (MvPolynomial (Fin 2) ℚ)) = algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1) →
    let K := FractionRing (MvPolynomial (Fin 2) ℚ)
    (∀ n, Function.Injective (polynomialRep n (r ^ 2) v)) ∧
    Function.Surjective modularImage ∧
    (∀ n g, tauWord n r v g = 1 → modularImage g = 1) ∧
    ∀ m k : ℕ, 0 < m → 0 < k → m.Coprime k → ∀ μ : YoungDiagram,
      ∃ HD : Polynomial (LaurentPolynomial (Polynomial ℤ)),
        (∃ HD₀ : Polynomial (Polynomial ℤ),
          HD.eval 0 = HD₀.toLaurent ∧ (HD₀.coeff 0).coeff 0 = 1) ∧
        ∀ n, μ.colLen 0 ≤ n + 1 →
          (∃! P, IsMacdonaldPolynomial (n := n) (r ^ 2) v μ P) ∧
          ∃ c d : ℤ, ∀ F, IsJonesPolynomial n r v m k μ F ↔
            F = ((r ^ c * v ^ d : Kˣ) : K) * HD.eval₂
              (LaurentPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) ((r : K) ^ 2))
                (v ^ 2)) (-((v : K) ^ 2) ^ (n + 1)) := by
  sorry

end DAHA.TypeA
