/-
The number κ of a partition.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Algebra.Ring.Int.Defs

/-!
# The framing number of a partition

## Main definition

* `YoungDiagram.kappa μ`: the number `κ_μ = ∑ μ_i (μ_i - 2 i + 1)`, rows numbered from 1.
-/

/-- The number `κ_μ = ∑ μ_i (μ_i - 2 i + 1)` of a partition, the sum over the rows `i ≥ 1`.

See more: akmv-topological-vertex p.15
See more: lllz-mathematical-theory-topological p.10
Convention: rows are numbered from 0 here, so the row of index i gives μ_i (μ_i - 2 i - 1). -/
def YoungDiagram.kappa (μ : YoungDiagram) : ℤ :=
  ∑ i ∈ Finset.range (μ.colLen 0), (μ.rowLen i : ℤ) * ((μ.rowLen i : ℤ) - 2 * i - 1)
