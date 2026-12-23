/-
Scalars of the unrolled quantum group of `sl(2)` at the root of unity `q = e^{iπ/r}`.
-/
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Powers of `q = e^{iπ/r}` and the symbols `{x}`

For an integer `r ≥ 2` the unrolled quantum group of `sl(2)` is taken at `q = e^{iπ/r}`, and
complex powers of `q` are read through a fixed logarithm.

* `CGP.qPow r x`: the number `q ^ x = e^{iπx/r}`, for complex `x`.
* `CGP.qBrace r x`: the number `{x} = q ^ x - q ^ (-x)`.
* `CGP.qBraceFactorial r n`: the number `{n}! = {1}{2}⋯{n}`.
-/

namespace CGP

/-- The power `q ^ x` of `q = e^{iπ/r}` with a complex exponent `x`: the number `e^{iπx/r}`.

See more: bcgp-non-semisimple-tqft p.6
See more: costantino-geer-patureau-surgery-non-semisimple p.7
Convention: for `r = 0`, outside the sources' range, the value is `1`. -/
noncomputable def qPow (r : ℕ) (x : ℂ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * x / r)

/-- The symbol `{x} = q ^ x - q ^ (-x)` for `q = e^{iπ/r}` and complex `x`.

See more: bcgp-non-semisimple-tqft p.6
See more: costantino-geer-patureau-surgery-non-semisimple p.7
Convention: for `r = 0`, outside the sources' range `r ≥ 2`, the value is `0`, as `q ^ x` is then `1`. -/
noncomputable def qBrace (r : ℕ) (x : ℂ) : ℂ :=
  qPow r x - qPow r (-x)

/-- The factorial `{n}! = {1}{2}⋯{n}` of the symbols `{j}`, with `{0}! = 1`. -/
noncomputable def qBraceFactorial (r n : ℕ) : ℂ :=
  ∏ j ∈ Finset.Icc 1 n, qBrace r j

end CGP
