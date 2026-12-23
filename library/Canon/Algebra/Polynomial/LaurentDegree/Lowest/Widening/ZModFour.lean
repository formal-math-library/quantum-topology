import Canon.Algebra.Polynomial.LaurentDegree.Lowest
import Mathlib.Data.ZMod.Defs


open LaurentPolynomial

namespace LaurentPolynomial.LowestDegreeWidening

theorem lowestDegree_C_two_mul_T_one :
    lowestDegree (C 2 * T 1 : (ZMod 4)[T;T⁻¹]) = ((1 : ℤ) : WithTop ℤ) := by
  rw [lowestDegree, support_coeff_C_mul_T_of_ne_zero (by decide), Finset.min_singleton]

theorem C_two_mul_T_one_mul_self :
    (C 2 * T 1 : (ZMod 4)[T;T⁻¹]) * (C 2 * T 1) = 0 := by
  rw [mul_mul_mul_comm, ← map_mul, show (2 : ZMod 4) * 2 = 0 by decide, map_zero, zero_mul]

theorem lowestDegree_mul_ne_add :
    lowestDegree ((C 2 * T 1 : (ZMod 4)[T;T⁻¹]) * (C 2 * T 1)) ≠
      lowestDegree (C 2 * T 1 : (ZMod 4)[T;T⁻¹]) + lowestDegree (C 2 * T 1 : (ZMod 4)[T;T⁻¹]) := by
  rw [C_two_mul_T_one_mul_self, lowestDegree_C_two_mul_T_one, lowestDegree,
    AddMonoidAlgebra.coeff_zero, Finsupp.support_zero, Finset.min_empty]
  exact WithTop.top_ne_coe

end LaurentPolynomial.LowestDegreeWidening
