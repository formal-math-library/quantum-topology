import Canon.Lemmas.ComplementaryLemmas.PeriodRing.Coordinate
import Mathlib.Algebra.Polynomial.Div

/-!
# The coordinate of a ring of polynomials

For every `a` in a ring `B`, `T - a` is a coordinate of the ring `B[T]` of polynomials over `B`.
-/

open Polynomial

namespace ComplementaryLemmas.PeriodRing

variable {B : Type*} [CommRing B]

/-- `T - a` is a coordinate of the ring of polynomials in `T`. -/
theorem isCoordinate_X_sub_C (a : B) : IsCoordinate Polynomial.C (X - Polynomial.C a) where
  exists_eq f := ⟨f.eval a, f /ₘ (X - Polynomial.C a), by
    rw [← modByMonic_X_sub_C_eq_C_eval, modByMonic_add_div]⟩
  eq_zero {b f} h := by
    have hb : b = 0 := by simpa using congrArg (Polynomial.eval a) h
    rw [hb, map_zero, zero_add] at h
    exact ⟨hb, (monic_X_sub_C a).mul_right_eq_zero_iff.1 h⟩

end ComplementaryLemmas.PeriodRing
