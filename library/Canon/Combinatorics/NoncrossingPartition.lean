import Mathlib.Data.Setoid.Basic
import Mathlib.Order.Lattice
import Mathlib.Data.Fintype.Basic

/-!
# Noncrossing partitions

A partition of the corners `0, …, n - 1` of a convex polygon, numbered around the boundary, is
noncrossing when the convex hulls of its blocks are pairwise disjoint. Combinatorially: when two
corners of one block never separate two corners of another block.

## Main definitions

* `Setoid.IsNoncrossing r`: the partition given by the equivalence relation `r` is noncrossing.
* `NoncrossingPartition n`: the noncrossing partitions of `n` points, ordered by refinement.
-/

/-- A partition of `0, …, n - 1`, given as an equivalence relation, is noncrossing: there are no
`a < b < c < d` with `a`, `c` in one block and `b`, `d` in another one. For the corners of a regular
polygon, numbered in cyclic order, this says that the convex hulls of the blocks are pairwise
disjoint, by `Setoid.isNoncrossing_iff_convexHull`.

See more: brady-mccammond-braids-posets-orthoschemes p.26
Convention: the points are numbered from 0, and disjointness of convex hulls is taken in its combinatorial form. -/
def Setoid.IsNoncrossing {n : ℕ} (r : Setoid (Fin n)) : Prop :=
  ∀ a b c d : Fin n, a < b → b < c → c < d → r a c → r b d → r a b

/-- The noncrossing partitions of `n` points. Their order is refinement: one partition is at most
another when each block of the first is contained in a block of the second
(`NoncrossingPartition.le_iff_classes`); for `n > 0` it makes them a lattice
(`Braid.DualSimples.exists_partition_lattice_and_equiv`), isomorphic to its dual
(`Braid.DualSimples.exists_dual_noncrossingPartition`). By `NoncrossingPartition.bijOn_classes` they
are the partitions of the corners of a regular polygon into blocks with disjoint convex hulls.

See more: brady-mccammond-braids-posets-orthoschemes p.26
Convention: partitions are given as equivalence relations on `Fin n`, whose order is inclusion of relations. -/
abbrev NoncrossingPartition (n : ℕ) : Type :=
  {r : Setoid (Fin n) // r.IsNoncrossing}
