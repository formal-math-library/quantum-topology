/-
The fixed plane models of the punctured spheres.
-/
import Mathlib.Analysis.Complex.Basic

/-!
# The standard punctured spheres

For each `n ≥ 1` one compact planar surface with `n` boundary circles is fixed once and for all:
the closed unit disc for `n = 1`, the round annulus with radii `1` and `2` for `n = 2`, and for
the other `n` the closed unit disc from which `n - 1` open discs of one radius, centred on the
real axis at equal distances, are taken out.

## Main definitions

* `ModularFunctor.puncturedSphere n`: this fixed subset of `ℂ`.
-/

namespace ModularFunctor

/-- The standard `n`-punctured sphere `Q_n`, as a fixed subset of the plane with its induced
topology and orientation.

* For `n = 2` it is the annulus `1 ≤ ‖z‖ ≤ 2`.
* For every other `n` it is the closed unit disc without the open discs of radius `1 / (2 n)`
  about the points `(2 j - n) / n`, `j = 1, …, n - 1`. So `Q_1` is the closed unit disc and `Q_3`
  is the unit disc without the open discs of radius `1 / 6` about `-1 / 3` and `1 / 3`.

The topological sphere is cut open at the disc round infinity, whose boundary is the outer
circle.

See more: standard textbooks
Convention: the models are planar: `Q_1` is the closed unit disc and the pair of pants `Q_3` has holes of radius 1/6 at ±1/3. The source has n ≥ 1; at n = 0 the value is the unit disc. -/
def puncturedSphere (n : ℕ) : Set ℂ :=
  if n = 2 then {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}
  else {z | ‖z‖ ≤ 1 ∧
    ∀ j : Fin n, (j : ℕ) ≠ 0 → 1 / (2 * n) ≤ ‖z - ((2 * (j : ℕ) - n) / n : ℝ)‖}

end ModularFunctor
