import Canon.Complexity.Basic
import Canon.Complexity.Encoding
import Mathlib.Analysis.Complex.Basic

/-!
# Efficiently computable complex numbers

A complex number is efficiently (polynomial-time) computable when its Gaussian rational
approximations to within `2⁻ⁿ` can be computed in time polynomial in `n`.
-/

namespace Complexity

/-- The complex number `z` is efficiently computable: some function `f` from natural numbers to
pairs of rational numbers with `‖z - (a + b i)‖ ≤ 2⁻ⁿ` for `f n = (a, b)` lies in FP, where `n` is
given in unary (the word of `n` letters `true`, so that its size is `n`) and the pair `(a, b)` is
written as the list of the numerator and the denominator of `a` and the numerator and the
denominator of `b`, in lowest terms and in binary.

See more: standard textbooks
Convention: the notion of Ko and Friedman for real numbers, applied to the real and imaginary parts at once, with rational rather than dyadic approximations; the accuracy `n` is given in unary. -/
def IsEfficientlyComputable (z : ℂ) : Prop :=
  ∃ f : ℕ → ℚ × ℚ,
    InFP (fun n : ℕ => List.replicate n true)
      (fun q : ℚ × ℚ => intListCode [q.1.num, q.1.den, q.2.num, q.2.den]) f ∧
    ∀ n : ℕ, ‖z - ((f n).1 + (f n).2 * Complex.I)‖ ≤ 2⁻¹ ^ n

end Complexity
