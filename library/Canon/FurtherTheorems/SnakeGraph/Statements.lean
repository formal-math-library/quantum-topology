/-
The snake graph expansion of a loop that encloses one puncture.
-/
import Canon.Cluster.TropicalSemifield
import Canon.MarkedSurface.SnakeGraph.ClusterArc
import Canon.MarkedSurface.SnakeGraph.Crossing
import Canon.MarkedSurface.SnakeGraph.Graph
import Canon.Surface.Basic
import Canon.Topology.Surface.MarkedSurface.Bordered

/-!
# The snake graph expansion of a loop around a puncture

The statement that the formula of Musiker, Schiffler and Williams for the cluster variable of a
plain arc also holds for a loop that encloses a single puncture. Its element is the product of two
cluster variables, those of the enclosed arc with plain ends and notched at the puncture.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SnakeGraph

open ClusterAlgebra Cluster MarkedSurface

universe u v

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- **The snake graph expansion of a loop around a puncture.** Let `(S, M)` be a bordered surface
with marked points and `T` an ideal triangulation, possibly with self-folded triangles, cut into
triangles `R`. Let `S₀` be a seed with principal coefficients whose exchange matrix is the signed
adjacency matrix of `T`, its labels standing for the tagged versions of the arcs of `T`. Let `φ`
name the cluster variables by tagged arcs, mutations being flips; such a `φ` exists. Let the arc `γ`
be a loop that encloses a single puncture `p`, and let `r` be the arc inside it that joins `p` to
its base point. Both `r` with plain ends and `r` notched at `p` name a cluster variable, `x` and
`x'`, and the element of `γ` is their product `x x'`. If `γ` is in `T`, this is the weight of `γ`.
Otherwise `γ` has a crossing sequence, and the snake graph of each of them has exactly one minimal
matching `P₋` and every perfect matching `Q` of it exactly one height set `J Q`. With `y(Q)` the
product of the tile coefficients over `J Q`, the element `x x'` is the sum of `x(Q) y(Q)` over all
perfect matchings `Q`, divided by the product of the weights of the crossed arcs.

Convention: the snake graph is built only for arcs outside `T` (pdf p. 16), so for a loop in `T` the expansion is its weight, the product of two initial variables.

Catalogue: qt-thm-w-part-msw-snake-graph-expansion-1 -/
theorem loop_eq_snakeGraph_sum {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S}
    (hS : IsBordered o M) {n : ℕ} (T : Fin n → Arc (𝓡∂ 2) M) (hT : Function.Injective T)
    (hTri : IsIdealTriangulation (Set.range T)) :
    Nonempty (Realisation o T) ∧
    ∀ (R : Realisation o T) {P : Type u} [CoefficientSemifield P] {F : Type v} [Field F]
      [Algebra (MonoidAlgebra ℤ P) F] (S₀ : SemifieldSeed P F (Fin n)), S₀.B = R.matrix →
      IsTropicalSemifield S₀.y →
      (∃ φ, IsClusterArcCorrespondence T S₀ φ) ∧
      ∀ φ, IsClusterArcCorrespondence T S₀ φ →
        ∀ (γ r : Arc (𝓡∂ 2) M) (p : S), γ.IsEnclosingLoop r p →
          ∃ x x' : {z : F // z ∈ S₀.clusterVariables},
            ((φ x).arc = r ∧ (φ x).notched = ∅) ∧ ((φ x').arc = r ∧ (φ x').notched = {p}) ∧
            (∀ i, T i = γ → x.1 * x'.1 = arcWeight T S₀.x i) ∧
            (γ ∉ Set.range T →
              (∃ (d : ℕ) (c : CrossingPath R.triangulation.side d), c.IsCrossingSequence γ) ∧
              ∀ (d : ℕ) (c : CrossingPath R.triangulation.side d), c.IsCrossingSequence γ →
                (∃! Pmin, c.IsMinimalMatching Pmin) ∧
                ∀ Pmin, c.IsMinimalMatching Pmin →
                  (∀ Q, c.IsPerfectMatching Q → ∃! J, c.IsHeightSet Pmin Q J) ∧
                  ∀ J : Finset c.SnakeEdge → Finset (Fin d),
                    (∀ Q, c.IsPerfectMatching Q → c.IsHeightSet Pmin Q (J Q)) →
                    x.1 * x'.1 =
                      (∑ Q ∈ c.perfectMatchings, c.matchingWeight (arcWeight T S₀.x) Q *
                        algebraMap (MonoidAlgebra ℤ P) F (MonoidAlgebra.of ℤ P
                          (∏ j ∈ J Q, arcCoefficient T S₀.y (c.label j)))) /
                      ∏ j, arcWeight T S₀.x (c.label j)) := sorry

end FurtherTheorems.SnakeGraph
