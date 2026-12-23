import Canon.ColoredJones.Braid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The coloured Jones invariant at the root of unity

Murakami and Murakami write `J_N` for the invariant of links that the coloured Jones polynomial of
the `N`-dimensional representation of quantum `sl₂` gives at the `N`-th root of unity.  There the
polynomial of every link vanishes, the polynomial of the unknot included, so that one first
normalises it to the value `1` on the unknot, by cutting a strand open, and evaluates afterwards.
The invariant is computed from a braid whose closure is the link.

## Main definitions

* `ColoredJones.jonesValueAtRoot N m w`: the complex number `J_N` of the closure of the braid
  word `w` on `m` strands: the value of the normalised coloured Jones polynomial
  `ColoredJones.normalized N m w` at `T = exp (-πi/(2N))`.
-/

open LaurentPolynomial

open scoped Real

namespace ColoredJones

/-- The number `J_N(ξ)` of a braid word `ξ`, given as a word `w` on `m` strands, for the colour
`N`: the value at the `N`-th root of unity of the normalised coloured Jones polynomial of the
link that is the closure of the braid.  Write `s = exp (πi/N)`.  Every component of the closure
carries the `N`-dimensional irreducible representation of quantum `sl₂`, and the coloured Jones
polynomial of the closure is normalised to the value `1` on the unknot by cutting one strand of
the braid open: this is the Laurent polynomial `ColoredJones.normalized N m w` in the variable
`T`, the `X = v^{1/2}` of Garoufalidis and Lê.  The number `J_N(ξ)` is its value at
`T = s^{-1/2} = exp (-πi/(2N))`, that is at `v = s⁻¹`, where `t = v⁻² = s² = exp (2πi/N)`.
The point `T = s^{1/2}` would give the number of the mirror image instead.  One has to normalise
before evaluating: for `N ≥ 2` the quantum integer `[N]`, the polynomial of the unknot before
it is normalised, vanishes at this point, and with it the polynomial of every closed braid
before it is normalised.  For `N ≥ 1` and a word on at least one strand the polynomial that is
evaluated is the broken quantum trace `ColoredJones.brokenQuantumTrace` of the word with all
colours equal to `N`, times `T ^ ((N² - 1) e)` for the framing, where `e` is the exponent sum
of the word, and times `T ^ (2 (N - 1))`, the inverse of the factor that the broken quantum
trace has on the strand that is cut open.

See more: murakami-murakami-colored-jones-volume p.4
See more: murakami-murakami-colored-jones-volume p.3
See more: murakami-murakami-colored-jones-volume p.5
See more: murakami-murakami-colored-jones-volume p.4
Convention: the source has `N ≥ 2` and a word on `m ≥ 1` strands, letter `(i, true)` for `σ_{i+1}` and `(i, false)` for its inverse; `T` is `X = v^{1/2}`, so `X = s^{-1/2}` is `T = exp(-πi/(2N))` and `t = T⁻⁴`; the framing of a link is taken off by the exponent sum, as in `ColoredJones.unnormalized`; `N = 1` gives 1; `N = 0` gives 0 on `m ≥ 1` strands; on no strand the value is 1 for `N = 1` and 0 otherwise, as `ColoredJones.normalized`. -/
noncomputable def jonesValueAtRoot (N m : ℕ) (w : List (Fin (m - 1) × Bool)) : ℂ :=
  eval₂ (Int.castRingHom ℂ)
    (Units.mk0 (Complex.exp (-(π * Complex.I) / (2 * N))) (Complex.exp_ne_zero _))
    (normalized N m w)

end ColoredJones
