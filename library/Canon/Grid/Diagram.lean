/-
Planar grid diagrams and the components of their links.
-/
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic.DeriveFintype

/-!
# Grid diagrams

A planar grid diagram of grid number `n` is an `n × n` grid of squares in which some squares carry
an `O` and some an `X`, with exactly one `O` and one `X` in every row and in every column.

Columns are numbered `0, …, n - 1` from left to right and rows from bottom to top, so the square
in column `i` and row `j` is `[i, i + 1] × [j, j + 1]`.  The decorations are recorded by the two
permutations sending a column to the row of its `O`, respectively of its `X`.

## Main definitions

* `Grid.Diagram n`: planar grid diagrams of grid number `n`.
* `Grid.Diagram.Component`: the components of the oriented link drawn by a grid diagram, described
  combinatorially as the cycles in which the link runs through the decorations.
* `Grid.Diagram.comp`: the component through the decorations of a column.
* `Grid.Diagram.numO`: the number of `O`s on a component.

The first lemmas about these notions are in `Canon.Lemmas.Grid.Diagram`.
-/

namespace Grid

/-- A planar grid diagram of grid number `n`: an `n × n` grid of squares, some decorated with an
`O` and some with an `X`, such that every row and every column contains exactly one `O` and exactly
one `X` and no square carries both.  The `O` of column `i` lies in row `O i` and its `X` in row
`X i`; that every row contains exactly one decoration of each kind says that `O` and `X` are
permutations.

See more: most-combinatorial-link-floer p.1
See more: manolescu-ozsvath-sarkar-combinatorial p.1
See more: manolescu-ozsvath-sarkar-combinatorial p.2
Convention: columns are numbered 0 to n - 1 from the left and rows from the bottom; the decorations are recorded by the permutations taking a column to the row of its O and to the row of its X (the white and the black dots); grid number 0, the empty diagram, is allowed. -/
structure Diagram (n : ℕ) where
  /-- The row of the `O` in each column. -/
  O : Equiv.Perm (Fin n)
  /-- The row of the `X` in each column. -/
  X : Equiv.Perm (Fin n)
  /-- No square carries both decorations. -/
  O_ne_X : ∀ i, O i ≠ X i
  deriving DecidableEq, Fintype

namespace Diagram

variable {n : ℕ}

/-- The column reached from column `i` by following the oriented link drawn by the diagram from
the `O` of column `i` to the next `O`: the link leaves this `O` along its row, reaches the `X` of
that row, and runs along the column of that `X` to the `O` of that column. -/
def next (G : Diagram n) : Equiv.Perm (Fin n) := G.X⁻¹ * G.O

/-- The components of the oriented link drawn by a grid diagram: the horizontal segments run from
the `O` to the `X` of each row and the vertical ones from the `X` to the `O` of each column, so the
link passes from the decorations of one column to those of the next one along `Grid.Diagram.next`,
and a component is a cycle of this permutation of the columns.

See more: most-combinatorial-link-floer p.1
See more: most-combinatorial-link-floer p.3
Convention: a component of the link is recorded by the set of columns whose O and X it passes through: a class of columns under the permutation taking a column to the column of the X that lies in the row of its O (the link runs from O to X along rows and from X to O along columns). -/
def Component (G : Diagram n) : Type := Quotient (Equiv.Perm.SameCycle.setoid G.next)

instance (G : Diagram n) : DecidableEq G.Component :=
  @Quotient.decidableEq _ (Equiv.Perm.SameCycle.setoid G.next)
    fun i j => Equiv.Perm.instDecidableRelSameCycle G.next i j

instance (G : Diagram n) : Fintype G.Component :=
  @Quotient.fintype _ _ (Equiv.Perm.SameCycle.setoid G.next)
    fun i j => Equiv.Perm.instDecidableRelSameCycle G.next i j

/-- The component of the link on which the `O` and the `X` of column `i` lie (they are joined by
the vertical segment of that column).

See more: most-combinatorial-link-floer p.3
Convention: decorations are indexed by their columns, so the O of column i and the X of column i, which are joined by a vertical segment of the link, lie on the component `comp i`. -/
def comp (G : Diagram n) (i : Fin n) : G.Component :=
  Quotient.mk (Equiv.Perm.SameCycle.setoid G.next) i

/-- The columns whose decorations lie on the component `c`. -/
def columns (G : Diagram n) (c : G.Component) : Finset (Fin n) :=
  Finset.univ.filter fun i => G.comp i = c

/-- The number of `O`s (equally, of `X`s, or of vertical segments) on the component `c`.

See more: most-combinatorial-link-floer p.50
See more: most-combinatorial-link-floer p.3 -/
def numO (G : Diagram n) (c : G.Component) : ℕ := (G.columns c).card

end Diagram

end Grid
