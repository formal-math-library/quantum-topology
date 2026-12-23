/-
The function `H(K; u)` of a knot.
-/
import Canon.ColoredJones.DeformedLimit
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The function `H(K; u)` of a knot

The generalized volume conjecture deforms the parameter `2πi` of the volume conjecture to
`u + 2πi`: for a knot `K` of the 3-sphere and a complex number `u` it considers the limit of
`log J_N(K; exp ((u + 2πi)/N)) / N` as `N → ∞`, where `J_N(K; q)` is the `N`-dimensional
coloured Jones polynomial of `K`, and the function `H(K; u)`, which is `u + 2πi` times this
limit, on an open set of parameters `u`.  There it puts `v = 2 dH/du - 2πi`,
and says that `Im H(K; u) - π Re u - ½ Re u Im v` is the volume function of a representation.  For
`u = 0` and a hyperbolic knot `K` the volume conjecture says that `H(K; 0) = i Vol(S³ ∖ K)`.

## Main definitions

* `ColoredJones.IsDeformedPotential K u h`: the number `h` is the value `H(K; u)`.
* `ColoredJones.volumeFunction K u`: the number `Im H(K; u) - π Re u - ½ Re u Im v`.
-/

open scoped Manifold

namespace ColoredJones

/-- **The function `H(K; u)`** of a knot `K` of the 3-sphere, for a complex number `u`: the
number `h` is the value `H(K; u)` when `log J_N(K; exp ((u + 2πi)/N)) / N` has a limit `L` as
`N → ∞`, the `u`-deformed limit of the coloured Jones polynomials `J_N(K; q)` of `K`, and
`h = (u + 2πi) L`.  The polynomial `J_N(K; q)` is `ColoredJones.ofLink K N`, with the value `1`
on the unknot.  The limit is a complex number: the logarithm of `J_N` is followed along `N`,
so that the imaginary part of the limit is the rate at which the argument of `J_N` turns.

See more: murakami-intro-volume-conjecture p.37
See more: murakami-intro-volume-conjecture p.37
Convention: a relation: `h` is the value `H(K; u)`, and there is no such `h` when `K` has no `u`-deformed limit. `log J_N` is followed along `N`: the sum of the principal logarithms of the quotients `J_{M+1}/J_M`, not one branch. `K` is a smooth oriented knot in `S³ ⊂ ℝ⁴`; `u` is any complex number. -/
def IsDeformedPotential
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (u h : ℂ) : Prop :=
  ∃ L : ℂ, IsDeformedLimit K u L ∧ h = (u + 2 * Real.pi * Complex.I) * L

/-- The number `Im H(u) - π Re u - ½ Re u Im v` with `v = 2 H'(u) - 2πi`, for a function `H` of
a complex variable. -/
noncomputable def volumeFunction.ofPotential (H : ℂ → ℂ) (u : ℂ) : ℝ :=
  (H u).im - Real.pi * u.re - 1 / 2 * u.re * (2 * deriv H u - 2 * Real.pi * Complex.I).im

open Classical in
/-- The value `H(K; u)` as a function of `u`, and `0` where there is none. -/
noncomputable def volumeFunction.potential
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (u : ℂ) : ℂ :=
  if h : ∃ h, IsDeformedPotential K u h then h.choose else 0

open Classical in
/-- The number `Im H(u) - π Re u - ½ Re u Im v` of a knot `K` of the 3-sphere, with `H` the
function `H(K; ·)` on an open set of parameters around `u` on which it is defined and
`v = 2 dH/du - 2πi` at `u`: the right-hand side of the generalised volume conjecture, which
identifies it with the volume function `Vol(K; u)` of a representation of the knot group.

See more: murakami-intro-volume-conjecture p.37
See more: murakami-intro-volume-conjecture p.37
Convention: `Vol(K; u)` is the right-hand side of the generalised volume conjecture; that it is the volume function of a representation with eigenvalues `exp (±u/2)`, `exp (±v/2)` on meridian, longitude is the conjecture, not part of this; `0` unless `H(K; ·)` is defined near `u` and differentiable at `u`. -/
noncomputable def volumeFunction
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (u : ℂ) : ℝ :=
  if (∃ h, IsDeformedPotential K u h) ∧ (u.re ≠ 0 →
      u ∈ interior {w | ∃ h, IsDeformedPotential K w h} ∧
        DifferentiableAt ℂ (volumeFunction.potential K) u) then
    volumeFunction.ofPotential (volumeFunction.potential K) u
  else 0

end ColoredJones
