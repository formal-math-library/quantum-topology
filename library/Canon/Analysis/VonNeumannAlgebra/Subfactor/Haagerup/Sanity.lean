import Canon.Analysis.VonNeumannAlgebra.Subfactor.Haagerup
import Canon.PrincipalGraph.Haagerup
import Canon.PrincipalGraph.AsaedaHaagerup
import Canon.PrincipalGraph.Haagerup.Sanity
import Canon.PrincipalGraph.AsaedaHaagerup.Sanity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases

/-!
# Tests for the Haagerup pair and the Asaeda–Haagerup pair of graphs

For each of the four pointed trees: the neighbours of the base vertex, the number of edges, the
degree of every vertex, the distance of every vertex from a chosen vertex, the numbers of closed
walks at the base vertex, and a positive eigenvector of the adjacency matrix whose eigenvalue has
square `(5 + √13) / 2` or `(5 + √17) / 2`. For each pair: the two trees have equally many closed
walks at their base vertices and are not isomorphic. Each tree is also compared with the tree of
the same name under `PointedGraph`, which the statements on subfactors use.
-/

namespace SimpleGraph

/-- Two pointed graphs with the same edge counts and the same base vertex are equal. -/
theorem pointedGraph_eq_of_adj_of_base {V : Type*} {G H : PointedGraph V}
    (hadj : ∀ v w, G.adj v w = H.adj v w) (hbase : G.base = H.base) : G = H := by
  cases G
  cases H
  simp only [PointedGraph.mk.injEq]
  exact ⟨funext fun v => funext fun w => hadj v w, hbase⟩

/-! ### The first graph of the Haagerup pair -/

/-- The graph is the first graph of the Haagerup pair as the statements on subfactors use it. -/
theorem haagerupPrincipal_eq_haagerup : haagerupPrincipal = PointedGraph.haagerup :=
  pointedGraph_eq_of_adj_of_base (by decide) (by decide)

/-- The base vertex is a leaf: its only neighbour is the vertex `1`. -/
theorem haagerupPrincipal_adj_base :
    ∀ v, haagerupPrincipal.adj haagerupPrincipal.base v = if v = 1 then 1 else 0 := by
  decide

/-- The graph is simple: no vertex is joined to itself, and no two vertices are joined by more
than one edge. -/
theorem haagerupPrincipal_adj_self_and_adj_le_one :
    ∀ v w, haagerupPrincipal.adj v v = 0 ∧ haagerupPrincipal.adj v w ≤ 1 := by
  decide

/-- There are nine edges, each counted from both ends. -/
theorem haagerupPrincipal_sum_adj : ∑ v, ∑ w, haagerupPrincipal.adj v w = 18 := by
  decide

/-- The centre `3` is the only vertex of degree three, the far ends `0`, `6` and `9` of the arms
are the leaves, and every other vertex has degree two. -/
theorem haagerupPrincipal_degree : ∀ v, ∑ w, haagerupPrincipal.adj v w =
    if v = 3 then 3 else if v = 0 ∨ v = 6 ∨ v = 9 then 1 else 2 := by
  decide

/-- Each arm has three vertices besides the centre, at distances `1`, `2` and `3` from it: a walk
of length `k < 6` from the centre to `v` exists exactly when `k` is the distance of `v` from the
centre plus an even number. In particular every vertex is joined to the centre, so that the graph,
which has ten vertices and nine edges, is a tree. -/
theorem haagerupPrincipal_walk_centre_ne_zero_iff : ∀ (k : Fin 6) (v : Fin 10),
    (Matrix.of haagerupPrincipal.adj ^ k.val) 3 v ≠ 0 ↔
      ∃ j : Fin 3, k.val = ![3, 2, 1, 0, 1, 2, 3, 1, 2, 3] v + 2 * j.val := by
  decide

/-- The numbers of closed walks of length `0, 2, 4, …, 14` at the base vertex. The first four are
Catalan numbers; the fifth is `15` and not the Catalan number `14`, because two vertices lie at
distance `4` from the base vertex. -/
theorem haagerupPrincipal_closed_walks : ∀ k : Fin 8,
    (Matrix.of haagerupPrincipal.adj ^ (2 * k.val)) haagerupPrincipal.base haagerupPrincipal.base =
      ![1, 1, 2, 5, 15, 52, 199, 807] k := by
  decide

/-- The three arms are alike: pointed at the far end `6` of the second arm, the graph is
isomorphic to itself. -/
theorem haagerupPrincipal_isomorphic_base_six :
    haagerupPrincipal.Isomorphic { haagerupPrincipal with base := 6 } :=
  ⟨⟨![6, 5, 4, 3, 7, 8, 9, 2, 1, 0], ![9, 8, 7, 3, 2, 1, 0, 4, 5, 6], by decide, by decide⟩,
    by decide, by decide⟩

/-- The base vertex matters: pointed at the centre, the graph is not isomorphic to the graph
pointed at the end of an arm. -/
theorem not_haagerupPrincipal_isomorphic_base_three :
    ¬ haagerupPrincipal.Isomorphic { haagerupPrincipal with base := 3 } := by
  rw [haagerupPrincipal_eq_haagerup]
  exact PointedGraph.not_haagerup_isomorphic_base_three

/-- The graph is a centre with three arms of three edges each, pointed at the far end of an arm.
In the model graph the centre is `none`, the vertex `some (i, j)` is the one at distance `j + 1`
from the centre on the arm `i`, and the base vertex is `some (0, 2)`. -/
theorem haagerupPrincipal_isomorphic_three_arms :
    haagerupPrincipal.Isomorphic
      (PointedGraph.ofSimpleGraph
        (SimpleGraph.fromRel fun v w : Option (Fin 3 × Fin 3) =>
          v.elim false (fun p => w.elim (p.2 = 0) fun q => p.1 = q.1 ∧ p.2.val = q.2.val + 1)
            = true)
        (some (0, 2))) := by
  rw [haagerupPrincipal_eq_haagerup]
  exact PointedGraph.haagerup_isomorphic_three_arms

/-- If `l ^ 2 = (5 + √13) / 2`, the weights `1, l, l² - 1, l³ - 2l` along each arm, read from the
far end to the centre, form an eigenvector of the adjacency matrix for the eigenvalue `l`, with
the entry `1` at the base vertex, and for `l > 0` all entries are positive: `(5 + √13) / 2` is
the square of the norm of the graph. -/
theorem haagerupPrincipal_adj_mul_weight (l : ℝ) (h : l ^ 2 = (5 + √13) / 2) :
    (∀ v, ∑ w, (haagerupPrincipal.adj v w : ℝ) *
          ![1, l, l ^ 2 - 1, l ^ 3 - 2 * l, l ^ 2 - 1, l, 1, l ^ 2 - 1, l, 1] w =
        l * ![1, l, l ^ 2 - 1, l ^ 3 - 2 * l, l ^ 2 - 1, l, 1, l ^ 2 - 1, l, 1] v) ∧
      (0 < l → ∀ v : Fin 10,
        0 < ![1, l, l ^ 2 - 1, l ^ 3 - 2 * l, l ^ 2 - 1, l, 1, l ^ 2 - 1, l, 1] v) := by
  rw [haagerupPrincipal_eq_haagerup]
  exact PointedGraph.haagerup_adj_mul_weight l h

/-! ### The second graph of the Haagerup pair -/

/-- The graph is the second graph of the Haagerup pair as the statements on subfactors use
it. -/
theorem haagerupDual_eq_haagerupDual : haagerupDual = PointedGraph.haagerupDual :=
  pointedGraph_eq_of_adj_of_base (by decide) (by decide)

/-- The base vertex is a leaf: its only neighbour is the vertex `1`. -/
theorem haagerupDual_adj_base :
    ∀ v, haagerupDual.adj haagerupDual.base v = if v = 1 then 1 else 0 := by
  decide

/-- The graph is simple: no vertex is joined to itself, and no two vertices are joined by more
than one edge. -/
theorem haagerupDual_adj_self_and_adj_le_one :
    ∀ v w, haagerupDual.adj v v = 0 ∧ haagerupDual.adj v w ≤ 1 := by
  decide

/-- There are seven edges, each counted from both ends. -/
theorem haagerupDual_sum_adj : ∑ v, ∑ w, haagerupDual.adj v w = 14 := by
  decide

/-- The vertices `3` and `4` have degree three, the vertices `1` and `2` degree two, and the
base vertex and `5`, `6`, `7` are leaves. -/
theorem haagerupDual_degree : ∀ v, ∑ w, haagerupDual.adj v w =
    if v = 3 ∨ v = 4 then 3 else if v = 1 ∨ v = 2 then 2 else 1 := by
  decide

/-- The leaf `5` hangs on `3`, and the leaves `6` and `7` hang on `4`. -/
theorem haagerupDual_adj_leaves :
    haagerupDual.adj 5 3 = 1 ∧ haagerupDual.adj 6 4 = 1 ∧ haagerupDual.adj 7 4 = 1 := by
  decide

/-- The distances from the base vertex are `0, 1, 2, 3, 4` along the path, `4` for the leaf `5`
and `5` for the leaves `6` and `7`: a walk of length `k < 8` from the base vertex to `v` exists
exactly when `k` is the distance of `v` plus an even number. In particular every vertex is joined
to the base vertex, so that the graph, which has eight vertices and seven edges, is a tree. -/
theorem haagerupDual_walk_base_ne_zero_iff : ∀ (k : Fin 8) (v : Fin 8),
    (Matrix.of haagerupDual.adj ^ k.val) haagerupDual.base v ≠ 0 ↔
      ∃ j : Fin 4, k.val = ![0, 1, 2, 3, 4, 4, 5, 5] v + 2 * j.val := by
  decide

/-- The numbers of closed walks of length `0, 2, 4, …, 14` at the base vertex. -/
theorem haagerupDual_closed_walks : ∀ k : Fin 8,
    (Matrix.of haagerupDual.adj ^ (2 * k.val)) haagerupDual.base haagerupDual.base =
      ![1, 1, 2, 5, 15, 52, 199, 807] k := by
  decide

/-- If `l ^ 2 = (5 + √13) / 2`, the weights `1, l, l² - 1, l³ - 2l, l²` along the path, `l² - 2`
at the leaf `5` and `l` at the leaves `6` and `7` form an eigenvector of the adjacency matrix for
the eigenvalue `l`, with the entry `1` at the base vertex, and for `l > 0` all entries are
positive. The eigenvalue is that of the first graph. -/
theorem haagerupDual_adj_mul_weight (l : ℝ) (h : l ^ 2 = (5 + √13) / 2) :
    (∀ v, ∑ w, (haagerupDual.adj v w : ℝ) *
          ![1, l, l ^ 2 - 1, l ^ 3 - 2 * l, l ^ 2, l ^ 2 - 2, l, l] w =
        l * ![1, l, l ^ 2 - 1, l ^ 3 - 2 * l, l ^ 2, l ^ 2 - 2, l, l] v) ∧
      (0 < l → ∀ v : Fin 8, 0 < ![1, l, l ^ 2 - 1, l ^ 3 - 2 * l, l ^ 2, l ^ 2 - 2, l, l] v) := by
  rw [haagerupDual_eq_haagerupDual]
  exact PointedGraph.haagerupDual_adj_mul_weight l h

/-! ### The Haagerup pair -/

/-- At the two base vertices there are equally many closed walks of each length up to `14`, as
for the principal and the dual principal graph of one subfactor. -/
theorem haagerupPrincipal_closed_walks_eq_haagerupDual : ∀ k : Fin 8,
    (Matrix.of haagerupPrincipal.adj ^ (2 * k.val)) haagerupPrincipal.base
        haagerupPrincipal.base =
      (Matrix.of haagerupDual.adj ^ (2 * k.val)) haagerupDual.base haagerupDual.base := by
  decide

/-- The two graphs of the pair are not isomorphic: they have ten and eight vertices. -/
theorem not_haagerupPrincipal_isomorphic_haagerupDual :
    ¬ haagerupPrincipal.Isomorphic haagerupDual := by
  rintro ⟨e, -, -⟩
  exact absurd (Fintype.card_congr e) (by decide)

/-! ### The first graph of the Asaeda–Haagerup pair -/

/-- The graph is the first graph of the Asaeda–Haagerup pair as the statements on subfactors use
it. -/
theorem asaedaHaagerupPrincipal_eq_asaedaHaagerup :
    asaedaHaagerupPrincipal = PointedGraph.asaedaHaagerup :=
  pointedGraph_eq_of_adj_of_base (by decide) (by decide)

/-- The base vertex is a leaf: its only neighbour is the vertex `1`. -/
theorem asaedaHaagerupPrincipal_adj_base :
    ∀ v, asaedaHaagerupPrincipal.adj asaedaHaagerupPrincipal.base v =
      if v = 1 then 1 else 0 := by
  decide

/-- The graph is simple: no vertex is joined to itself, and no two vertices are joined by more
than one edge. -/
theorem asaedaHaagerupPrincipal_adj_self_and_adj_le_one :
    ∀ v w, asaedaHaagerupPrincipal.adj v v = 0 ∧ asaedaHaagerupPrincipal.adj v w ≤ 1 := by
  decide

/-- There are fourteen edges, each counted from both ends. -/
theorem asaedaHaagerupPrincipal_sum_adj :
    ∑ v, ∑ w, asaedaHaagerupPrincipal.adj v w = 28 := by
  decide

/-- The vertices `5` and `12` have degree three, the ends `0`, `10`, `13` and `14` are leaves,
and every other vertex has degree two. -/
theorem asaedaHaagerupPrincipal_degree : ∀ v, ∑ w, asaedaHaagerupPrincipal.adj v w =
    if v = 5 ∨ v = 12 then 3 else if v = 0 ∨ v = 10 ∨ v = 13 ∨ v = 14 then 1 else 2 := by
  decide

/-- The distances from the base vertex are `0, …, 10` along the path, `6` and `7` on the branch
and `8` for the two leaves at its end: a walk of length `k < 12` from the base vertex to `v`
exists exactly when `k` is the distance of `v` plus an even number. In particular every vertex
is joined to the base vertex, so that the graph, which has fifteen vertices and fourteen edges,
is a tree. -/
theorem asaedaHaagerupPrincipal_walk_base_ne_zero_iff : ∀ (k : Fin 12) (v : Fin 15),
    (Matrix.of asaedaHaagerupPrincipal.adj ^ k.val) asaedaHaagerupPrincipal.base v ≠ 0 ↔
      ∃ j : Fin 6, k.val = ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 6, 7, 8, 8] v + 2 * j.val := by
  decide

/-- The numbers of closed walks of length `0, 2, 4, …, 14` at the base vertex. The first six are
Catalan numbers; the seventh is `133` and not the Catalan number `132`, because two vertices lie
at distance `6` from the base vertex. -/
theorem asaedaHaagerupPrincipal_closed_walks : ∀ k : Fin 8,
    (Matrix.of asaedaHaagerupPrincipal.adj ^ (2 * k.val)) asaedaHaagerupPrincipal.base
        asaedaHaagerupPrincipal.base =
      ![1, 1, 2, 5, 14, 42, 133, 443] k := by
  decide

/-- The base vertex matters: pointed at the leaf `13`, the graph is not isomorphic to the graph
pointed at `0`. -/
theorem not_asaedaHaagerupPrincipal_isomorphic_base_thirteen :
    ¬ asaedaHaagerupPrincipal.Isomorphic { asaedaHaagerupPrincipal with base := 13 } := by
  rw [asaedaHaagerupPrincipal_eq_asaedaHaagerup]
  exact PointedGraph.not_asaedaHaagerup_isomorphic_base_thirteen

/-- If `l ^ 2 = (5 + √17) / 2`, the weights of `PointedGraph.asaedaHaagerupWeight` form an
eigenvector of the adjacency matrix for the eigenvalue `l`, and for `l > 0` all its entries are
positive: `(5 + √17) / 2` is the square of the norm of the graph. -/
theorem asaedaHaagerupPrincipal_adj_mul_weight (l : ℝ) (h : l ^ 2 = (5 + √17) / 2) :
    (∀ v, ∑ w, (asaedaHaagerupPrincipal.adj v w : ℝ) * PointedGraph.asaedaHaagerupWeight l w =
        l * PointedGraph.asaedaHaagerupWeight l v) ∧
      (0 < l → ∀ v, 0 < PointedGraph.asaedaHaagerupWeight l v) := by
  rw [asaedaHaagerupPrincipal_eq_asaedaHaagerup]
  exact PointedGraph.asaedaHaagerup_adj_mul_weight l h

/-! ### The second graph of the Asaeda–Haagerup pair -/

/-- The graph is the second graph of the Asaeda–Haagerup pair as the statements on subfactors
use it. -/
theorem asaedaHaagerupDual_eq_asaedaHaagerupDual :
    asaedaHaagerupDual = PointedGraph.asaedaHaagerupDual :=
  pointedGraph_eq_of_adj_of_base (by decide) (by decide)

/-- The base vertex is a leaf: its only neighbour is the vertex `1`. -/
theorem asaedaHaagerupDual_adj_base :
    ∀ v, asaedaHaagerupDual.adj asaedaHaagerupDual.base v = if v = 1 then 1 else 0 := by
  decide

/-- The graph is simple: no vertex is joined to itself, and no two vertices are joined by more
than one edge. -/
theorem asaedaHaagerupDual_adj_self_and_adj_le_one :
    ∀ v w, asaedaHaagerupDual.adj v v = 0 ∧ asaedaHaagerupDual.adj v w ≤ 1 := by
  decide

/-- There are eleven edges, each counted from both ends. -/
theorem asaedaHaagerupDual_sum_adj : ∑ v, ∑ w, asaedaHaagerupDual.adj v w = 22 := by
  decide

/-- The vertices `5` and `6` have degree three, the ends `0`, `9`, `10` and `11` are leaves, and
every other vertex has degree two. -/
theorem asaedaHaagerupDual_degree : ∀ v, ∑ w, asaedaHaagerupDual.adj v w =
    if v = 5 ∨ v = 6 then 3 else if v = 0 ∨ v = 9 ∨ v = 10 ∨ v = 11 then 1 else 2 := by
  decide

/-- The leaf `10` hangs on `5`, and the leaf `11` hangs on `6`. -/
theorem asaedaHaagerupDual_adj_leaves :
    asaedaHaagerupDual.adj 10 5 = 1 ∧ asaedaHaagerupDual.adj 11 6 = 1 := by
  decide

/-- The distances from the base vertex are `0, …, 9` along the path, `6` for the leaf `10` and
`7` for the leaf `11`: a walk of length `k < 12` from the base vertex to `v` exists exactly when
`k` is the distance of `v` plus an even number. In particular every vertex is joined to the base
vertex, so that the graph, which has twelve vertices and eleven edges, is a tree. -/
theorem asaedaHaagerupDual_walk_base_ne_zero_iff : ∀ (k : Fin 12) (v : Fin 12),
    (Matrix.of asaedaHaagerupDual.adj ^ k.val) asaedaHaagerupDual.base v ≠ 0 ↔
      ∃ j : Fin 6, k.val = ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 6, 7] v + 2 * j.val := by
  decide

/-- The numbers of closed walks of length `0, 2, 4, …, 14` at the base vertex. -/
theorem asaedaHaagerupDual_closed_walks : ∀ k : Fin 8,
    (Matrix.of asaedaHaagerupDual.adj ^ (2 * k.val)) asaedaHaagerupDual.base
        asaedaHaagerupDual.base =
      ![1, 1, 2, 5, 14, 42, 133, 443] k := by
  decide

/-- If `l ^ 2 = (5 + √17) / 2`, the weights of `PointedGraph.asaedaHaagerupDualWeight` form an
eigenvector of the adjacency matrix for the eigenvalue `l`, and for `l > 0` all its entries are
positive. The eigenvalue is that of the first graph. -/
theorem asaedaHaagerupDual_adj_mul_weight (l : ℝ) (h : l ^ 2 = (5 + √17) / 2) :
    (∀ v, ∑ w, (asaedaHaagerupDual.adj v w : ℝ) * PointedGraph.asaedaHaagerupDualWeight l w =
        l * PointedGraph.asaedaHaagerupDualWeight l v) ∧
      (0 < l → ∀ v, 0 < PointedGraph.asaedaHaagerupDualWeight l v) := by
  rw [asaedaHaagerupDual_eq_asaedaHaagerupDual]
  exact PointedGraph.asaedaHaagerupDual_adj_mul_weight l h

/-! ### The Asaeda–Haagerup pair -/

/-- At the two base vertices there are equally many closed walks of each length up to `14`, as
for the principal and the dual principal graph of one subfactor. -/
theorem asaedaHaagerupPrincipal_closed_walks_eq_asaedaHaagerupDual : ∀ k : Fin 8,
    (Matrix.of asaedaHaagerupPrincipal.adj ^ (2 * k.val)) asaedaHaagerupPrincipal.base
        asaedaHaagerupPrincipal.base =
      (Matrix.of asaedaHaagerupDual.adj ^ (2 * k.val)) asaedaHaagerupDual.base
        asaedaHaagerupDual.base := by
  decide

/-- The two graphs of the pair are not isomorphic: they have fifteen and twelve vertices. -/
theorem not_asaedaHaagerupPrincipal_isomorphic_asaedaHaagerupDual :
    ¬ asaedaHaagerupPrincipal.Isomorphic asaedaHaagerupDual := by
  rintro ⟨e, -, -⟩
  exact absurd (Fintype.card_congr e) (by decide)

/-- The two pairs are different: the first graphs have ten and fifteen vertices. -/
theorem not_haagerupPrincipal_isomorphic_asaedaHaagerupPrincipal :
    ¬ haagerupPrincipal.Isomorphic asaedaHaagerupPrincipal := by
  rintro ⟨e, -, -⟩
  exact absurd (Fintype.card_congr e) (by decide)

end SimpleGraph
