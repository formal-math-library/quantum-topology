import Canon.Algebra.Homology.MatrixFactorization.Arc
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.Tactic.LinearCombination

namespace KhovanovRozansky

variable {A : Type*} [CommRing A]

/-- The printed fraction `π_xy = (x^{n+1} − y^{n+1})/(x − y)` in the product form, over any
commutative ring: `π_xy · (x − y) = x^{n+1} − y^{n+1}` for the module's
`Canon.Algebra.Homology.MatrixFactorization.Arc` value `divDiffPow x y n`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, p. 34, unnumbered.
Catalogue: qt-def-the-arc-factorization-l-x-y-factorization-of-the-identity-fu. -/
theorem divDiffPow_mul_sub_eq_pow_sub_pow (x y : A) (n : ℕ) :
    divDiffPow x y n * (x - y) = x ^ (n + 1) - y ^ (n + 1) := by
  induction n with
  | zero => simp only [divDiffPow, one_mul, zero_add, pow_one]
  | succ n ih => simp only [divDiffPow]; linear_combination x * ih

end KhovanovRozansky
