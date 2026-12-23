/-
The Maslov and Alexander functions on the states of a grid diagram.
-/
import Canon.Grid.Diagram
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Rat.Defs

/-!
# The Maslov and Alexander functions of a grid diagram

A grid state of a grid diagram of grid number `n` is a one-to-one correspondence between the
vertical and the horizontal circles of the toroidal grid, that is, a permutation `x` of `Fin n`:
the state consists of the `n` points `(i, x i)`.  The functions `M` and `A` that grade and filter
the grid complex are defined by counting pairs of points in the fundamental domain
`[0, n) × [0, n)`, in which the points of a state have integer coordinates and the decorations
have half-integer coordinates.

To stay within the natural numbers all coordinates are doubled: the point of `x` on the vertical
circle `i` is recorded as `(2 i, 2 x i)` and the decoration of column `i` in row `j` as
`(2 i + 1, 2 j + 1)`.  The counts below compare coordinates only, so they are not affected.

## Main definitions

* `Grid.pairCount`: the auxiliary number `I(A, B)` of pairs of points, one in `A` and one in `B`,
  with the second above and to the right of the first.
* `Grid.Diagram.maslov`: the Maslov function `M`.
* `Grid.Diagram.alexander`: the Alexander function `A`, one rational number for every component.
-/

namespace Grid

/-- `I(A, B)`: the number of pairs `(a, b)` with `a ∈ A`, `b ∈ B`, `a.1 < b.1` and `a.2 < b.2`,
for two finite sets of points of the plane. -/
def pairCount (A B : Finset (ℕ × ℕ)) : ℕ :=
  ((A ×ˢ B).filter fun p => p.1.1 < p.2.1 ∧ p.1.2 < p.2.2).card

/-- `I(A, B) + I(B, A)`, which is twice the symmetrised count `J(A, B)` of the source. -/
def symPairCount (A B : Finset (ℕ × ℕ)) : ℤ := (pairCount A B : ℤ) + pairCount B A

variable {n : ℕ}

/-- The points of a grid state `x`, with doubled coordinates: the point on the vertical circle `i`
has coordinates `(i, x i)`. -/
def statePointsB (x : Equiv.Perm (Fin n)) : Finset (ℕ × ℕ) :=
  Finset.univ.image fun i : Fin n => (2 * (i : ℕ), 2 * (x i : ℕ))

/-- The decorations in the columns `s` of the kind recorded by `σ` (column `i` decorated in row
`σ i`), with doubled coordinates: that decoration is the point `(i + 1/2, σ i + 1/2)`. -/
def markPoints (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) : Finset (ℕ × ℕ) :=
  s.image fun i : Fin n => (2 * (i : ℕ) + 1, 2 * (σ i : ℕ) + 1)

namespace Diagram

/-- The Maslov function of a grid diagram on its grid states:
`M(x) = J(x, x) - 2 J(x, O) + J(O, O) + 1`, where `J(A, B) = (I(A, B) + I(B, A)) / 2`, the state
`x` is the set of its `n` points and `O` is the set of the `n` decorations `O`, all drawn in the
fundamental domain `[0, n) × [0, n)`.  Here `J(x, x) = I(x, x)`, `J(O, O) = I(O, O)` and
`2 J(x, O) = I(x, O) + I(O, x)`, so the value is an integer.

See more: most-combinatorial-link-floer p.2
Convention: coordinates are doubled, which changes no count I(A, B): the point of x on the vertical circle i is (2i, 2x(i)) and the O of column i, in row j, is (2i + 1, 2j + 1), for (i + 1/2, j + 1/2); J(x, x) = I(x, x), J(O, O) = I(O, O) and 2J(x, O) = I(x, O) + I(O, x). -/
def maslov (G : Diagram n) (x : Equiv.Perm (Fin n)) : ℤ :=
  (pairCount (statePointsB x) (statePointsB x) : ℤ)
    - symPairCount (statePointsB x) (markPoints G.O Finset.univ)
    + pairCount (markPoints G.O Finset.univ) (markPoints G.O Finset.univ) + 1

/-- The Alexander function of a grid diagram on its grid states, for the component `c` of its
link: `A_c(x) = J(x - (X + O)/2, X_c - O_c) - (n_c - 1)/2`, where `J` is extended bilinearly to
formal combinations of finite sets of points, `X` and `O` are the sets of all decorations of the
two kinds, `X_c` and `O_c` those on the component `c`, and `n_c` is the number of `O`s on `c`.
Expanding, four times this value is the integer
`2 (2J(x, X_c) - 2J(x, O_c)) - (2J(X, X_c) - 2J(X, O_c)) - (2J(O, X_c) - 2J(O, O_c)) - 2 (n_c - 1)`,
where `2J(A, B) = I(A, B) + I(B, A)`; the value is a half-integer.

See more: most-combinatorial-link-floer p.3
Convention: the value is a quarter of the integer 2 K(x, X_c - O_c) - K(X, X_c - O_c) - K(O, X_c - O_c) - 2 (n_c - 1), K(A, B) = I(A, B) + I(B, A) = 2J(A, B) extended linearly, which is the bilinear expansion of formula (2); coordinates are doubled as for M. -/
def alexander (G : Diagram n) (x : Equiv.Perm (Fin n)) (c : G.Component) : ℚ :=
  mkRat
    (2 * (symPairCount (statePointsB x) (markPoints G.X (G.columns c))
        - symPairCount (statePointsB x) (markPoints G.O (G.columns c)))
      - (symPairCount (markPoints G.X Finset.univ) (markPoints G.X (G.columns c))
        - symPairCount (markPoints G.X Finset.univ) (markPoints G.O (G.columns c)))
      - (symPairCount (markPoints G.O Finset.univ) (markPoints G.X (G.columns c))
        - symPairCount (markPoints G.O Finset.univ) (markPoints G.O (G.columns c)))
      - 2 * ((G.numO c : ℤ) - 1))
    4

end Diagram

end Grid
