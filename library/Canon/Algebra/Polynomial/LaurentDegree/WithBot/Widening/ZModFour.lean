import Canon.Algebra.Polynomial.LaurentDegree.WithBot
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Ring

namespace LaurentPolynomial.SpanDegreeWideningProbe

open scoped LaurentPolynomial

/-- `ℤ/4` is not a domain: `2 ≠ 0` and `2 * 2 = 0`. -/
theorem zmod_four_not_domain : (2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) * 2 = 0 := by
  decide

/-- Over `ℤ/4`, outside the source's regime, the degree of `(2 + 2t)²` is `⊥`. -/
theorem spanDegree_sq_zmod_four :
    spanDegree ((C 2 + C 2 * T 1) * (C 2 + C 2 * T 1) : (ZMod 4)[T;T⁻¹]) = ⊥ := by
  have h0 : ((C 2 + C 2 * T 1) * (C 2 + C 2 * T 1) : (ZMod 4)[T;T⁻¹]) =
      C (2 * 2) * ((1 + T 1) * (1 + T 1)) := by
    rw [map_mul]
    ring
  rw [h0, zmod_four_not_domain.2, map_zero, zero_mul]
  unfold spanDegree
  exact if_pos rfl

end LaurentPolynomial.SpanDegreeWideningProbe
