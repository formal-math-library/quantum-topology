import Canon.Graph.EdgeList
import Canon.Graph.EdgeListCode
import Canon.Graph.Tutte
import Canon.Graph.TuttePlane

/-!
# The problem of evaluating the Tutte polynomial at a point, and its exceptional points

Fix a point `(a, b)` of the plane of pairs of complex numbers. The problem of evaluating the Tutte
polynomial at `(a, b)` asks, from the word that writes a finite multigraph `G`, for the number
`T(G; a, b)`. Jaeger, Vertigan and Welsh separate the points of the plane into the exceptional
ones, a hyperbola and eight further points, and all the others.

* `Graph.tutteEvaluation a b`: the problem at the point `(a, b)` together with the set of the
  exceptional points.
* `Graph.tutteEvaluation.problem a b`: the problem at the point `(a, b)`, the set of the pairs of
  an input word and its required output.
* `Graph.tutteEvaluation.exceptionalSet`: the set of the exceptional points.
-/

namespace Graph

/-- The problem of evaluating the Tutte polynomial at the point `(a, b)` of complex numbers,
given as the set of all pairs of an input word and the output required for it. An instance is a
finite multigraph `G` on the vertices `1, …, n`, in which loops and multiple edges may occur. It
is given by its edge-list code, and the required output is the number `T(G; a, b)`, the value of
the Tutte polynomial of `G` at `x = a`, `y = b`: the pairs are `(Graph.edgeListCode G, T(G; a, b))`,
one for each instance `G`. -/
noncomputable def tutteEvaluation.problem (a b : ℂ) : Set (List Bool × ℂ) :=
  Set.range fun G : Σ n : ℕ, List (Sym2 (Fin n)) =>
    (edgeListCode G, MvPolynomial.aeval ![a, b]
      (Code.toGraph (G.2.map fun e => (e.inf, e.sup))).tuttePolynomialB)

/-- The exceptional set of the plane of pairs of complex numbers, for the evaluation of the Tutte
polynomial. It has two parts: the hyperbola `H₁` of the points `(x, y)` with
`(x - 1) * (y - 1) = 1`, and the eight special points of `Graph.tutteSpecialPoints`. The
exceptional points are the elements of this set. -/
noncomputable def tutteEvaluation.exceptionalSet : Set (ℂ × ℂ) :=
  {p | (p.1 - 1) * (p.2 - 1) = 1} ∪ tutteSpecialPoints

/-- The problem of evaluating the Tutte polynomial at the point `(a, b)` of complex numbers,
together with the exceptional points of the plane. The first component is the problem at `(a, b)`:
an instance is a finite multigraph `G`, in which loops and multiple edges may occur, given by its
edge-list code, and the required output is the number `T(G; a, b)`. The second component is the
exceptional set, the union of the hyperbola `H₁` of the points `(x, y)` with
`(x - 1) * (y - 1) = 1` and of the eight special points `(1, 1)`, `(-1, -1)`, `(0, -1)`,
`(-1, 0)`, `(i, -i)`, `(-i, i)`, `(j, j²)`, `(j², j)`; a point is exceptional when it lies in
this set.

See more: ellis-monaghan-merino-tutte p.30
Convention: the value is the pair of the problem at (a, b), given as the set of its pairs (input word, required output), and of the set of the exceptional points, which is the same set for every point (a, b). -/
noncomputable def tutteEvaluation (a b : ℂ) : Set (List Bool × ℂ) × Set (ℂ × ℂ) :=
  (tutteEvaluation.problem a b, tutteEvaluation.exceptionalSet)

end Graph
