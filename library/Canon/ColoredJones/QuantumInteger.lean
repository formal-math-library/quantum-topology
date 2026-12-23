import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Complex.Basic

/-!
# Quantum integers of a chosen square root

The `R`-matrix of the coloured Jones polynomial is written with the numbers
`{m} = q^{m/2} - q^{-m/2}` and their products `{m}! = {1}{2}⋯{m}`, where `q` is a non-zero complex
parameter.  A half-integer power of `q` needs a square root of `q`; here the square root `s` is
the argument, `q` is `s ^ 2`, and `q^{m/2}` is the integer power `s ^ m`.

## Main definitions

* `ColoredJones.quantumInteger s m`: the number `{m} = s ^ m - s ^ (-m)`, for an integer `m`.
* `ColoredJones.quantumFactorial s m`: the product `{1}{2}⋯{m}`, for a natural number `m`.
-/

namespace ColoredJones

/-- The quantum integer `{m} = q^{m/2} - q^{-m/2}` of an integer `m`, for a non-zero complex
number `q` with a chosen square root `s`: the number `s ^ m - s ^ (-m)`, in which `q^{m/2}` is
the `m`-th integer power of `s`.

See more: murakami-intro-volume-conjecture p.8
See more: murakami-intro-volume-conjecture p.8
Convention: the argument is the chosen square root `s` of `q`, so that `q = s ^ 2`; for `s = 0`, outside the source's domain, the value is `0`. -/
noncomputable def quantumInteger (s : ℂ) (m : ℤ) : ℂ :=
  s ^ m - s ^ (-m)

/-- The quantum factorial `{m}! = {1}{2}⋯{m}` of a natural number `m`: the product of the quantum
integers `ColoredJones.quantumInteger s j` for `j` from `1` to `m`, which is `1` for `m = 0`.

See more: murakami-intro-volume-conjecture p.8
Convention: the argument is the chosen square root `s` of `q`, as in `ColoredJones.quantumInteger`; for `s = 0`, outside the source's domain, the value is `0` when `m ≥ 1`. -/
noncomputable def quantumFactorial (s : ℂ) (m : ℕ) : ℂ :=
  ∏ j ∈ Finset.Icc 1 m, quantumInteger s j

end ColoredJones
