/-
The functions `H(u)` and `v` of the figure-eight knot.
-/
import Canon.ColoredJones.DeformedLimit
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The functions `H(u)` and `v` of the figure-eight knot

For the figure-eight knot `E` the `N`-dimensional coloured Jones polynomial is given by a formula
of Habiro and Le.  Its values `J_N(E; exp ((u + 2πi)/N))` grow exponentially with `N` when the
complex number `u` is small, and the limit
`L(u) = lim log J_N(E; exp ((u + 2πi)/N)) / N` is studied as a function of `u`, the parameter of
the incomplete hyperbolic structures of the complement of the knot.  The function
`H(u) = (u + 2πi) L(u)` takes the value `i Vol(S³ ∖ E)` at `u = 0`, by the volume conjecture
for this knot, and its derivative gives the number `v = 2 dH/du - 2πi`, which belongs to the
longitude of the knot as `u` belongs to the meridian.

The values of `J_N` at `u` and at its mirror image `-ū` in the imaginary axis are complex conjugate.
So the function `H` is holomorphic near `0` on either side of this axis and not across it: at
`u = 0` it has the derivative `πi` from the right and `-πi` from the left.  The derivative at `0` is
taken from the right, which gives `v = 0` for the complete hyperbolic structure.

## Main definitions

* `ColoredJones.figureEightPotential u`: the pair `(H(u), v)` at the complex number `u`.

## Helpers

* `ColoredJones.figureEightPotential.value N q`: the value `J_N(E; q)`, by the formula of Habiro
  and Le.
* `ColoredJones.figureEightPotential.deformedValue u N`: the value `J_N(E; exp ((u + 2πi)/N))`.
* `ColoredJones.figureEightPotential.HasLimit u L`: the number `L` is the limit `L(u)`.
* `ColoredJones.figureEightPotential.limit u`: the limit `L(u)` as a function of `u`.
* `ColoredJones.figureEightPotential.domain u`: the open half-plane, to the right or to the left of
  the imaginary axis, along which `H` is differentiated at `u`.
-/

namespace ColoredJones

/-- The value `J_N(E; q)` at a complex number `q` of the `N`-dimensional coloured Jones polynomial
of the figure-eight knot `E`, with the value `1` on the unknot, by the formula of Habiro and Le:
the sum over `j = 0, …, N - 1` of `q^{jN} ∏_{k = 1}^{j} (1 - q^{-N-k}) (1 - q^{-N+k})`.  For
`N = 0` the sum is empty and the value is `0`; for `q = 0`, where the negative powers have no
meaning, Lean's `0⁻¹ = 0` gives the value `1` when `N ≥ 1`. -/
noncomputable def figureEightPotential.value (N : ℕ) (q : ℂ) : ℂ :=
  ∑ j ∈ Finset.range N, q ^ (j * N) *
    ∏ k ∈ Finset.Icc 1 j, (1 - q ^ (-(N : ℤ) - k)) * (1 - q ^ (-(N : ℤ) + k))

/-- The value `J_N(E; exp ((u + 2πi)/N))` of the `N`-dimensional coloured Jones polynomial of the
figure-eight knot `E` at `q = exp ((u + 2πi)/N)`, for a complex number `u`. -/
noncomputable def figureEightPotential.deformedValue (u : ℂ) (N : ℕ) : ℂ :=
  figureEightPotential.value N (Complex.exp ((u + 2 * Real.pi * Complex.I) / N))

/-- The number `L` is the limit `L(u) = lim log J_N(E; exp ((u + 2πi)/N)) / N` of the
figure-eight knot `E`, for a complex number `u`: the values `J_N(E; exp ((u + 2πi)/N))` are not
zero for all large `N`, and their logarithms divided by `N` tend to `L` as `N → ∞`
(`ColoredJones.IsDeformedLimit.IsLogLimit`).  The logarithm of `J_N` is followed along `N`
(`ColoredJones.IsDeformedLimit.logAlong`): it is the sum of the principal logarithms of the
quotients `J_{M+1}/J_M` for `M < N`, so that its imaginary part records how fast the argument of
`J_N` turns with `N`; with one fixed branch of the logarithm the imaginary part would be bounded
and every limit real. -/
def figureEightPotential.HasLimit (u L : ℂ) : Prop :=
  IsDeformedLimit.IsLogLimit (figureEightPotential.deformedValue u) L

open Classical in
/-- The limit `L(u) = lim log J_N(E; exp ((u + 2πi)/N)) / N` of the figure-eight knot `E`, as a
function of the complex number `u`: the number `L` with
`ColoredJones.figureEightPotential.HasLimit u L`, and `0` when there is none. -/
noncomputable def figureEightPotential.limit (u : ℂ) : ℂ :=
  if h : ∃ L : ℂ, figureEightPotential.HasLimit u L then h.choose else 0

/-- The open half-plane along which `H` is differentiated at `u`: the numbers off the imaginary axis
that lie on the side of `u`.  The numbers `iy` of the axis count to the right for `y ≥ 0`, among
them `0`, and to the left for `y < 0`.  For `u` off the axis the half-plane is a neighbourhood of
`u`, so that the derivative along it is the derivative at `u`. -/
def figureEightPotential.domain (u : ℂ) : Set ℂ :=
  {w : ℂ | w.re ≠ 0 ∧ (0 < w.re ↔ 0 < u.re ∨ u.re = 0 ∧ 0 ≤ u.im)}

/-- **The functions `H(u)` and `v` of the figure-eight knot** `E`: the pair `(H(u), v)` at the
complex number `u`.  Here `H(u) = (u + 2πi) L(u)`, where
`L(u) = lim log J_N(E; exp ((u + 2πi)/N)) / N` is the limit of the logarithms of the values of
the coloured Jones polynomials
`J_N(E; q) = ∑_{j < N} q^{jN} ∏_{k = 1}^{j} (1 - q^{-N-k}) (1 - q^{-N+k})` of `E`, and
`v = 2 dH/du - 2πi`, where `dH/du` is the derivative at `u` of the function `H` of the complex
variable `u`.  The function `H` is given on the `u` that are `0` or outside `πiℚ` and have a
limit, and the derivative is taken along this set.  For `u = 0` the limit is that of the volume
conjecture,
and `H(0) = i Vol(S³ ∖ E)`.

See more: murakami-intro-volume-conjecture p.29
See more: murakami-intro-volume-conjecture p.30
See more: murakami-intro-volume-conjecture p.29
Convention: the pair `(H(u), v)`, for every complex `u`: `H(u) = 0` where the limit does not exist; `dH/du` is taken along the `u` with a limit that are `0` or outside `πiℚ` and is `0` where `H` has no derivative. `log J_N` is followed along `N`: the sum of the principal logarithms of the quotients `J_{M+1}/J_M`, not one branch. -/
noncomputable def figureEightPotential (u : ℂ) : ℂ × ℂ :=
  ((u + 2 * Real.pi * Complex.I) * figureEightPotential.limit u,
    2 * derivWithin (fun w : ℂ => (w + 2 * Real.pi * Complex.I) * figureEightPotential.limit w)
      (figureEightPotential.domain u) u - 2 * Real.pi * Complex.I)

end ColoredJones
