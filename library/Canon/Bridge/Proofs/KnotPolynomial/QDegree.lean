/-
Degrees in q of Laurent polynomials in A: the two parts of the library agree.
-/
import Canon.Lemmas.LinkPoly.ColoredJonesDegree
import Canon.Other.Proofs.KnotPolynomial.ColoredJones

/-!
# The degrees in `q` of the two parts of the library

The other part of the library takes the powers of `q = A ^ (-4)` in a Laurent polynomial, ours in its image
among the rational functions of `A`. Both give the same numbers, the zero polynomial included,
and the two maps to rational functions are one map.

## Main results

* `LinkPoly.intLaurentToRatFunc_eq_toRatFunc`: the two maps to rational functions agree.
* `LinkPoly.maxQDegree_toRatFunc_eq`, `LinkPoly.minQDegree_toRatFunc_eq`: the degrees agree.
-/

open LaurentPolynomial

namespace LinkPoly

/-- The other part of the library's reading of a Laurent polynomial in `A` as a rational function is ours. -/
theorem intLaurentToRatFunc_eq_toRatFunc : Canon.intLaurentToRatFunc = toRatFunc := by
  unfold Canon.intLaurentToRatFunc toRatFunc
  congr 1
  exact RingHom.ext_int _ _

/-- The greatest exponent of a Laurent polynomial is its degree. -/
theorem degree_eq_of_extremes {f : ℤ[T;T⁻¹]} {a b : ℤ} (h : StateSum.Extremes f a b) :
    f.degree = (b : WithBot ℤ) := by
  refine le_antisymm (Finset.max_le fun k hk => ?_)
    (Finset.le_max (Finsupp.mem_support_iff.2 h.2.1))
  exact WithBot.coe_le_coe.2 (h.2.2 k (Finsupp.mem_support_iff.1 hk)).2

/-- Inverting the variable negates and exchanges the least and the greatest exponent. -/
theorem extremes_invert {f : ℤ[T;T⁻¹]} {a b : ℤ} (h : StateSum.Extremes f a b) :
    StateSum.Extremes (invert f) (-b) (-a) := by
  refine ⟨by simpa using h.2.1, by simpa using h.1, fun k hk => ?_⟩
  rw [invert_apply] at hk
  have := h.2.2 _ hk
  omega

/-- The highest power of `q` in a Laurent polynomial is the same in both parts of the library. -/
theorem maxQDegree_toRatFunc_eq (f : ℤ[T;T⁻¹]) :
    maxQDegree (toRatFunc f) = Canon.maxQDegree f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp [maxQDegree_zero, Canon.maxQDegree]
  · obtain ⟨a, b, h⟩ := StateSum.exists_extremes_of_ne_zero hf
    rw [(qDegree_toRatFunc h).2.1, Canon.maxQDegree, degree_eq_of_extremes (extremes_invert h)]
    simp

/-- The lowest power of `q` in a Laurent polynomial is the same in both parts of the library. -/
theorem minQDegree_toRatFunc_eq (f : ℤ[T;T⁻¹]) :
    minQDegree (toRatFunc f) = Canon.minQDegree f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp [minQDegree_zero, Canon.minQDegree]
  · obtain ⟨a, b, h⟩ := StateSum.exists_extremes_of_ne_zero hf
    rw [(qDegree_toRatFunc h).2.2, Canon.minQDegree, degree_eq_of_extremes h]
    simp

end LinkPoly
