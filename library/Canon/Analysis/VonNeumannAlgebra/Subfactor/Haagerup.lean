import Canon.PrincipalGraph.Pointed

/-!
# The Haagerup pair and the Asaeda–Haagerup pair of graphs

Two ordered pairs of finite trees, each tree with a distinguished vertex. The first pair belongs
to index `(5 + √13) / 2`, the second to index `(5 + √17) / 2`; in each pair the first tree is
meant as a principal graph and the second as a dual principal graph.

Each tree is a `PointedGraph` on `Fin n`, given by its list of edges and its base vertex. The
vertices are numbered in the order in which the docstring names them, and the base vertex is `0`
in all four.

## Main definitions

* `SimpleGraph.haagerupPrincipal`, `SimpleGraph.haagerupDual`: the Haagerup pair, on ten and on
  eight vertices.
* `SimpleGraph.asaedaHaagerupPrincipal`, `SimpleGraph.asaedaHaagerupDual`: the Asaeda–Haagerup
  pair, on fifteen and on twelve vertices.
-/

namespace SimpleGraph

/-- The first graph of the Haagerup pair, with its base vertex. Its ten vertices are a centre,
numbered `3`, and three arms of three further vertices each: `2, 1, 0`, then `4, 5, 6`, then
`7, 8, 9`, read from the centre outwards, so that the nine edges are those of the three paths
`3 - 2 - 1 - 0`, `3 - 4 - 5 - 6` and `3 - 7 - 8 - 9`. The base vertex is `0`, the far end of the
first arm.

See more: asaeda-haagerup-exotic-subfactors p.3 -/
def haagerupPrincipal : PointedGraph (Fin 10) :=
  PointedGraph.ofSimpleGraph (SimpleGraph.fromRel fun i j : Fin 10 =>
    (i, j) ∈ [(3, 2), (2, 1), (1, 0), (3, 4), (4, 5), (5, 6), (3, 7), (7, 8), (8, 9)]) 0

/-- The second graph of the Haagerup pair, with its base vertex. Its eight vertices
`0, 1, 2, 3, 4, 5, 6, 7` stand for the labels `1, a, 2, c, 4, 3, a_σ, a_σ²`. The seven edges are
those of the path `0 - 1 - 2 - 3 - 4`, the edge `3 - 5`, and the two edges `4 - 6` and `4 - 7`.
The base vertex is `0`.

See more: asaeda-haagerup-exotic-subfactors p.3 -/
def haagerupDual : PointedGraph (Fin 8) :=
  PointedGraph.ofSimpleGraph (SimpleGraph.fromRel fun i j : Fin 8 =>
    (i, j) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (3, 5), (4, 6), (4, 7)]) 0

/-- The first graph of the Asaeda–Haagerup pair, with its base vertex. Its fifteen vertices
`0, …, 14` stand for the labels `∗, a, b, c, d, e, d̃, c̃, b̃, ã, ∗̃, f, g, h, h̃`. The fourteen
edges are those of the path `0 - 1 - ⋯ - 10`, the two edges `5 - 11` and `11 - 12` of the branch
at the middle vertex `5`, and the two edges `12 - 13` and `12 - 14`. The base vertex is `0`.

See more: asaeda-haagerup-exotic-subfactors p.4
See more: asaeda-haagerup-exotic-subfactors p.3
See more: asaeda-haagerup-exotic-subfactors p.2 -/
def asaedaHaagerupPrincipal : PointedGraph (Fin 15) :=
  PointedGraph.ofSimpleGraph (SimpleGraph.fromRel fun i j : Fin 15 =>
    (i, j) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10),
      (5, 11), (11, 12), (12, 13), (12, 14)]) 0

/-- The second graph of the Asaeda–Haagerup pair, with its base vertex. Its twelve vertices
`0, …, 11` stand for the labels `1, a, 2, c, 3, e, 5, g, 6, ã, 4, c̃`. The eleven edges are those
of the path `0 - 1 - ⋯ - 9`, the edge `5 - 10` and the edge `6 - 11`. The base vertex is `0`.

See more: asaeda-haagerup-exotic-subfactors p.4
See more: asaeda-haagerup-exotic-subfactors p.3
See more: asaeda-haagerup-exotic-subfactors p.2 -/
def asaedaHaagerupDual : PointedGraph (Fin 12) :=
  PointedGraph.ofSimpleGraph (SimpleGraph.fromRel fun i j : Fin 12 =>
    (i, j) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9),
      (5, 10), (6, 11)]) 0

end SimpleGraph
