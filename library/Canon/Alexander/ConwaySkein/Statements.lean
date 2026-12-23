/-
The Conway polynomial of oriented links and the Alexander polynomial of a knot: statement.
-/
import Canon.Alexander.Module
import Canon.Homfly.Invariant
import Canon.Knot.Complement
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The Conway polynomial and the Alexander polynomial

The Conway polynomial is the invariant of oriented links with values in `ℤ[z]` that is `1` on the
unknot and satisfies `∇(L₊) - ∇(L₋) = z ∇(L₀)` on skein triples.  It is the HOMFLY polynomial with
the parameter `a = 1`, so the conditions are those of `Homfly.IsHomflyPolynomial 1 z`.

The half-integer powers of the variable `t` of the Alexander polynomial are avoided by writing
`T` for `t^{1/2}`: the substitution `z = t^{1/2} - t^{-1/2}` is `z = T - T⁻¹`, and `Δ(t)` becomes
`Δ(T²)`, the Laurent polynomial `Δ` with all exponents doubled.
-/

open scoped Manifold LaurentPolynomial

namespace Alexander

/-- There is exactly one function `∇` on the oriented links with at least one component in the
3-sphere, with values in `ℤ[z]`, that takes the same value on equivalent links, is `1` on the
unknot and satisfies `∇(L₊) - ∇(L₋) = z ∇(L₀)` for every skein triple.  Moreover every knot `K`
has an Alexander polynomial, and for every Alexander polynomial `Δ` of `K` the substitution
`z = t^{1/2} - t^{-1/2}` in `∇(K)` gives `Δ(t)` or `-Δ(t)` times a power of `t`.

Catalogue: qt-thm-newst-001

Convention: `t^{1/2}` is the variable `T` of the Laurent polynomials, so that `t = T²`, the polynomial `Δ(t)` is `Δ` with all exponents doubled and the unit `±t^k` is `±T^(2k)`.
First proved or stated (we believe): Alexander (1928), Topological invariants of knots and links [skein relation]; Conway (1970), An enumeration of knots and links, and some of their algebraic properties; Kauffman (1981), The Conway polynomial. -/
theorem existsUnique_conwayPolynomial :
    ∃ C : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) →
        Polynomial ℤ,
      Homfly.IsHomflyPolynomial (1 : (Polynomial ℤ)ˣ) Polynomial.X C ∧
      (∀ C', Homfly.IsHomflyPolynomial (1 : (Polynomial ℤ)ˣ) Polynomial.X C' → C' = C) ∧
      ∀ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        (∃ Δ : ℤ[T;T⁻¹], IsAlexanderPolynomial ↥K.complement Δ) ∧
        ∀ Δ : ℤ[T;T⁻¹], IsAlexanderPolynomial ↥K.complement Δ →
          ∃ k : ℤ,
            Polynomial.aeval (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) : ℤ[T;T⁻¹])
                (C 0 K) =
              LaurentPolynomial.T (2 * k) * AddMonoidAlgebra.mapDomain (fun j : ℤ => 2 * j) Δ ∨
            Polynomial.aeval (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) : ℤ[T;T⁻¹])
                (C 0 K) =
              -(LaurentPolynomial.T (2 * k) *
                AddMonoidAlgebra.mapDomain (fun j : ℤ => 2 * j) Δ) := sorry

end Alexander
