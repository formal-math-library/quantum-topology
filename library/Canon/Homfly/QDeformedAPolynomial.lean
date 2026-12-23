/-
The Q-deformed A-polynomial of a sequence of coloured HOMFLY-PT invariants.
-/
import Canon.Homfly.TwoVariableField
import Canon.QHolonomic.RecursionPolynomial
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Content

/-!
# Q-deformed A-polynomials

* `Homfly.IsQDeformedAPolynomial f A`: `A` is the value at `q = 1` of the normalised recursion of
  least order of the sequence `f`.
-/

noncomputable section

namespace Homfly

open Polynomial
open scoped LaurentPolynomial

/-- The map of `ℤ[a^±1, q^±1]` into `ℚ(a, q)`. -/
def laurentToAQField : ℤ[T;T⁻¹][T;T⁻¹] →+* AQField :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (Int.castRingHom AQField) AQField.a) AQField.q

/-- The polynomial `A ∈ ℤ[a^±1][x][y]` is the Q-deformed A-polynomial of the sequence
`f : ℕ → ℚ(a, q)`, `Q = a²`: for the operators `(x̂ f) n = q ^ (2 n) f n` and `(ŷ f) n = f (n+1)`
some operator `∑ c_j(x̂) ŷ ^ j` with coefficients in `ℤ[a^±1, q^±1][x]` that have no common factor
other than units kills `f` and has the least degree in `ŷ` of a non-zero annihilator over
`ℚ(a, q)[x̂]`, and `A` is its value at `q = 1`. It is determined up to `± a ^ k`.

See more: aganagic-vafa-large-n-duality p.10
See more: aganagic-vafa-large-n-duality p.12
Convention: `q` here is `q ^ (1/2)` of the source and `a²` its `Q`; the outer variable is `y`, the shift, the inner one `x`; integer coefficients, the normalisation over `ℚ` differing by a rational factor. -/
def IsQDeformedAPolynomial (f : ℕ → AQField) (A : ℤ[T;T⁻¹][X][X]) : Prop :=
  ∃ γ : ℤ[T;T⁻¹][T;T⁻¹][X][X], Polynomial.IsPrimitive (R := ℤ[T;T⁻¹][T;T⁻¹][X]) γ ∧
    QHolonomic.IsRecursion ((AQField.q : AQField) ^ 2) f
      (γ.map (mapRingHom laurentToAQField)) ∧
    (∀ β : AQField[X][X], β ≠ 0 → QHolonomic.IsRecursion ((AQField.q : AQField) ^ 2) f β →
      γ.natDegree ≤ β.natDegree) ∧
    A = γ.map (mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℤ[T;T⁻¹]) 1))

end Homfly
