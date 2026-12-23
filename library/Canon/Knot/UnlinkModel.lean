/-
The standard model of the unlink with a given number of components.
-/
import Canon.Knot.Standard

/-!
# The unlink `U_n`

The unlink with `n` components has a standard model in `ℝ³`, made of small round circles in a
plane, centred at lattice points of a line.  Its sublinks are again unlinks, and the model fixes
how they are identified with the standard ones.

## Main definition

* `Knot.unlinkModel n`: the unlink `U_n`, as a parametrized link of `ℝ³` with `n` numbered and
  oriented components.
-/

open scoped Manifold

namespace Knot

/-- The *unlink* `U_n` with `n` components, for every `n ≥ 0`, in its standard model: the link of
`ℝ³` whose components are the `n` round circles of diameter `1/2` in the plane `z = 0` with
centres the first `n` integer lattice points of the `x`-axis, each oriented as the boundary of the
flat disc that it bounds.  This is the link `Knot.trivialLink n`: the component `i`, counted from
`0`, is `t ↦ (i + cos t / 4, sin t / 4, 0)`.

See more: kronheimer-mrowka-unknot-detector p.112
See more: kronheimer-mrowka-unknot-detector p.112
Convention: the lattice points are counted from the origin, the component `i` (from `0`) having centre `(i, 0, 0)`; the plane `z = 0` is oriented by its first two coordinates, so that the boundary of a disc is run counterclockwise. -/
noncomputable def unlinkModel (n : ℕ) : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
  trivialLink n

end Knot
