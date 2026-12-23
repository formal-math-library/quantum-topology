/-
The sum of the contents of a Young diagram.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Young.YoungDiagram

/-!
# The content sum

## Main definition

* `YoungDiagram.contentSum μ`: the sum of `j - i` over the cells `(i, j)`.
-/

/-- The integer `∑ c(x)`, summed over the cells `x` of a Young diagram, the content of the cell in
row `i` and column `j` being `c(x) = j - i`.  Twice this integer is the exponent `r` of `s` in the
eigenvalue `v ^ (-|λ|) s ^ r` of the framing change on the basis element of the diagram, and on
the hook `(a | b)` with `m` cells it is `m (a - b) / 2`.

See more: morton-manchon-geometrical-relations-plethysms p.16
See more: morton-manchon-geometrical-relations-plethysms p.19
See more: morton-manchon-geometrical-relations-plethysms p.12
Convention: the content of the cell in row i and column j is j - i; rows and columns are counted from 0, which does not change the difference. -/
def YoungDiagram.contentSum (μ : YoungDiagram) : ℤ :=
  ∑ c ∈ μ.cells, ((c.2 : ℤ) - c.1)
