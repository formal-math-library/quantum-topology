/-
The DAHA superpolynomial, refined Chern–Simons theory and the Hilbert scheme: the statement.
-/
import Canon.DAHA.TypeA.RefinedChernSimons
import Canon.DAHA.TypeA.Superpolynomial
import Canon.EllipticHall.HilbertInvariant
import Canon.SymmetricFunction.Ring
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Refined invariants of torus knots and the Hilbert scheme of the plane

The statement that Cherednik's superpolynomial, the refined Chern–Simons invariant and the
Hilbert-scheme invariant of a torus knot are one function.
-/

noncomputable section

namespace EllipticHall.HallAlgebra

open MvPolynomial SymmetricFunction DAHA.TypeA

/-- Cherednik's superpolynomial and the refined Chern–Simons invariant of a torus knot equal the
Hilbert-scheme invariant of Gorsky, Oblomkov, Rasmussen and Shende, over `ℚ(q^(1/2), t^(1/2))`.

The localised K-theory of the Hilbert schemes is the ring `Λ` of symmetric functions, by exactly one
isomorphism, under which the classes of the fixed points are the modified Macdonald functions.  The
elliptic Hall algebra acts on `Λ` in one way.

For coprime `m, n ≥ 1` and all ranks `N = l + 1 ≥ 2` one rational function `x_l` is both the
reduced refined Chern–Simons invariant and the DAHA-Jones value of `T(m, n)` in the colour of one
box; the superpolynomial of their tilde-normalisations is a `D(q, t, a)` in `ℤ[q, t, a]` with
constant term `1`; exactly one polynomial `R(q, t, a)` in `a` has in every rank at `a = t^N` the
value `(q^(1/2) t^((N - 1)/2))^(m n) x_l`, the refined invariant in the framing zero, and
`R(q, t, a) = (a / t)^((m - 1)(n - 1)/2) D(q, t, -a)`; and
`(1 - t⁻¹) HS(q, t, a) = ± q^α t^β a^γ (1 - a) D(q⁻¹, t, -a⁻¹)`.  In the framing of the torus, that
of `x_l`, the exponents of `q` and `t` are half-integers if `m n` is odd.

Catalogue: qt-thm-w-gorskynegut-refined-torus-knot-invariants-equal
First proved or stated (we believe): Gorsky, Neguț (2013), Refined knot invariants and Hilbert schemes [relation to the superpolynomial]; Schiffmann, Vasserot (2009), The elliptic Hall algebra and the K-theory of the Hilbert scheme of A² [action on K-theory]; Feigin, Tsymbaliuk (2009), Heisenberg action in the equivariant K-theory of Hilbert schemes via shuffle algebra [action on K-theory].
See more: gorsky-negut-refined-knot-invariants p.16
See more: cherednik-jones-polynomials-torus p.17
Convention: D and R are reduced, HS is not, so HS is divided by its unknot value (1 - a)/(1 - t⁻¹); else our formalisation of the text fails in Lean at n = 1. D is taken at (q⁻¹, t, -a⁻¹), R at (q⁻¹, t, a⁻¹). R has framing 0; a unit of framing is the factor q^(1/2) t^((N - 1)/2), the ratio of T-matrix entries without its power of q^(1/N). -/
theorem superpolynomial_eq_hilbertSchemeInvariant :
    ∀ (r v : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ),
    (r : FractionRing (MvPolynomial (Fin 2) ℚ)) = algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0) →
    (v : FractionRing (MvPolynomial (Fin 2) ℚ)) = algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1) →
    let K := FractionRing (MvPolynomial (Fin 2) ℚ)
    let q : K := (r : K) ^ 2
    let t : K := (v : K) ^ 2
    let box := YoungDiagram.ofRowLens [1]
      (List.sortedGE_iff_pairwise.mpr (List.pairwise_singleton _ _))
    (∀ μ, ∃! H, IsModifiedMacdonald q t μ H) ∧
    (∃! Φ : (YoungDiagram →₀ K) ≃ₗ[K] SymmetricFunctionRing K,
      ∀ f c, IsFixedPointExpansion q t f c ↔ Φ c = SymmetricFunctionRing.ofComplete K f) ∧
    (∀ μ f, IsFixedPointExpansion q t f (Finsupp.single μ 1) ↔ IsModifiedMacdonald q t μ f) ∧
    (∃! ρ, IsMacdonaldRepresentation q⁻¹ t ρ) ∧
    ∀ (m n : ℕ) (_ : 0 < m) (hn : 0 < n), m.Coprime n →
      ∃ (x : ℕ → K) (J : ℕ → MvPolynomial (Fin 2) ℤ) (D : MvPolynomial (Fin 3) ℤ) (s : ℤˣ)
        (α β γ : ℤ),
        (∀ l, 1 ≤ l → (∀ y, IsRefinedInvariant l box m n y ↔ y = x l) ∧
          (∃! P, IsMacdonaldPolynomial (n := l) (r ^ 2) v box P) ∧
          ∀ y, IsJonesPolynomial l r v m n box y ↔ y = x l) ∧
        (∀ l, 1 ≤ l → ∀ p, IsTildeNormalization r v 2 (x l) p ↔ p = J l) ∧
        coeff 0 D = 1 ∧
        (∀ HD, IsSuperpolynomial 1 J HD ↔ HD = aeval (R := ℤ)
          (![Polynomial.C (LaurentPolynomial.C Polynomial.X),
              Polynomial.C (LaurentPolynomial.T 1), Polynomial.X] :
            Fin 3 → Polynomial (LaurentPolynomial (Polynomial ℤ))) D) ∧
        (∀ R : Polynomial K, (∀ l : ℕ, 1 ≤ l →
            R.eval (t ^ (l + 1)) = (((r * v ^ l) ^ (m * n) : Kˣ) : K) * x l) ↔
          R = (Polynomial.C t⁻¹ * Polynomial.X) ^ ((m - 1) * (n - 1) / 2) *
            eval₂ (Int.castRingHom (Polynomial K))
              ![Polynomial.C q, Polynomial.C t, -Polynomial.X] D) ∧
        ∀ ρ, IsMacdonaldRepresentation q⁻¹ t ρ →
          ∃ HS, (∀ HS', IsHilbertSchemeInvariant q t ρ n m hn HS' ↔ HS' = HS) ∧
            RatFunc.C (1 - t⁻¹) * algebraMap (Polynomial K) (RatFunc K) HS =
              RatFunc.C ((s : ℤ) * q ^ α * t ^ β) * RatFunc.X ^ γ * (1 - RatFunc.X) *
                eval₂ (Int.castRingHom (RatFunc K))
                  ![RatFunc.C q⁻¹, RatFunc.C t, -RatFunc.X⁻¹] D := by
  sorry

end EllipticHall.HallAlgebra

end
