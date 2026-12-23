/-
The Q-deformed A-polynomial of the trefoil and the mirror curve.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.TrefoilAPolynomial
import Canon.Lemmas.Homfly.SymmetricColoured.TrefoilValue
import Mathlib.Algebra.Polynomial.Bivariate

/-!
# The curve of the trefoil

The mirror curve of the trefoil, in the holonomies `α` and `β` and the parameter `Q`, comes from the
leading order of the coloured HOMFLY-PT invariants.  It is the Q-deformed A-polynomial of the
trefoil, up to a factor without `y` and a change of the framing and of the orientation of space.

## Main results

* `Checks.exists_evalEval_eq_trefoilCurve`: the Q-deformed A-polynomial by the mirror curve.
-/

open Homfly Homfly.SymColour Polynomial
open scoped LaurentPolynomial

noncomputable section

namespace Checks

/-- The polynomial of the mirror curve of the trefoil. -/
def trefoilCurve {K : Type*} [Field K] (α β Q : K) : K :=
  1 - Q * β + (β ^ 3 - β ^ 4 + 2 * β ^ 5 - 2 * Q * β ^ 5 - Q * β ^ 6 + Q ^ 2 * β ^ 7) * α +
    (-β ^ 9 + β ^ 10) * α ^ 2

/-- **The mirror curve of the trefoil**: the Q-deformed A-polynomial of the right-handed trefoil has
the value `a ^ 3 x (a ^ 2 x ^ 2 - 1) F (a x ^ 6 y, x⁻¹, a⁻²)` at `x` and `y`, up to a unit of
`ℤ[a^±1]`. -/
theorem exists_evalEval_eq_trefoilCurve {P : ℕ → AQField}
    (hP : IsSymmetricColouredHomfly Knot.rightTrefoil P) {A : ℤ[T;T⁻¹][X][X]}
    (hA : IsQDeformedAPolynomial P A) :
    ∃ r : ℤ[T;T⁻¹]ˣ, ∀ {K : Type*} [Field K] (a : Kˣ) {x : K} (y : K), x ≠ 0 →
      (A.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom K) a))).evalEval x y =
        LaurentPolynomial.eval₂ (Int.castRingHom K) a r * (a ^ 3 * x * (a ^ 2 * x ^ 2 - 1) *
          trefoilCurve (a * x ^ 6 * y) x⁻¹ ((a : K) ^ 2)⁻¹) := by
  rw [eq_trefoilSeq hP] at hA
  obtain ⟨r, hr, rfl⟩ := eq_of_isQDeformedAPolynomial_trefoilSeq hA
  refine ⟨hr.unit, fun {K} _ a x y hx => ?_⟩
  have ha := a.ne_zero
  rw [Polynomial.map_mul, trefoilA, map_trefoilOp, evalEval_mul]
  congr 1
  · simp [evalEval]
  · simp [trefoilOp, trefoilCurve, trefoilC₀, trefoilC₁, trefoilC₂, evalEval]
    field_simp
    ring

end Checks
