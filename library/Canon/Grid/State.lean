/-
Grid states: the generators of the grid complex of a toroidal grid diagram.
-/
import Mathlib.Algebra.Group.End

/-!
# Grid states

The torus of a grid diagram of grid number `n` carries `n` vertical circles and `n` horizontal
circles.  A grid state matches the vertical circles with the horizontal circles one to one; it
is drawn as `n` crossing points of the circles, one on every vertical circle and one on every
horizontal circle.  The grid states generate the grid complex, and they are the initial and the
final states of the rectangles that its differential counts.

## Main definitions

* `Grid.State n`: the grid states of the toroidal grid of size `n`.
-/

namespace Grid

/-- A grid state of a toroidal grid diagram of grid number `n`, also called a generator of its
grid complex: a bijection from the set of the `n` vertical circles of the torus to the set of
its `n` horizontal circles.  Both families of circles are numbered by `Fin n`, so a state is a
permutation `x` of `Fin n`, which matches the vertical circle `i` with the horizontal circle
`x i`.  Drawn on the torus, the state is the set of the `n` points in which each vertical circle
crosses the horizontal circle matched with it; no circle contains two of them.  The states
depend on the grid number alone, not on the decorations of the diagram.

See more: most-combinatorial-link-floer p.2
See more: manolescu-ozsvath-sarkar-combinatorial p.2
See more: most-combinatorial-link-floer p.2
See more: manolescu-ozsvath-sarkar-combinatorial p.2
Convention: the states depend on the grid number n of the diagram alone; the vertical circles are numbered 0 to n - 1 from the left, the horizontal ones from the bottom, and a state is recorded as the permutation x taking the vertical circle i to the horizontal circle x i matched with it; n = 0 is allowed. -/
abbrev State (n : ℕ) : Type := Equiv.Perm (Fin n)

end Grid
