/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.SurfaceType.Statements
import Canon.Lemmas.Surface.DartPattern.SurfaceType
import Canon.Lemmas.Surface.IdealTriangulation.SkewAdjacency
import Canon.Lemmas.Surface.IdealVertex

/-!
# Quantum cluster algebras of surface type are upper cluster algebras: proof

The proof of Muller's theorem that a quantum cluster algebra of the exchange type of a
triangulated marked surface, with all marked points on the boundary and at least two of them in
every connected component, equals its quantum upper cluster algebra.
-/

open scoped LaurentPolynomial

namespace Cluster

/-- Muller's theorem: a quantum cluster algebra whose exchange type is that of an ideal
triangulation with all ideal vertices on the boundary and at least two of them in every
connected component equals its quantum upper cluster algebra.

Route: the inclusion of the cluster algebra in the upper cluster algebra is the quantum Laurent
phenomenon of Berenstein and Zelevinsky (Corollary 5.2),
`Cluster.QuantumSeed.clusterAlgebra_le_upperClusterAlgebra`, proved through their Theorem 5.1,
`Cluster.QuantumSeed.upperBound_eq_upperClusterAlgebra`; existence, uniqueness and involutivity
of mutations are `Cluster.QuantumSeed.isMutation_mutate`, `Cluster.QuantumSeed.IsMutation.unique`
and `Cluster.QuantumSeed.IsMutation.symm`.  The reverse inclusion is Muller's criterion
(Lemma 8.13), `Cluster.QuantumSeed.upperClusterAlgebra_le_clusterAlgebra_of_criterion`, an
induction on the number of exchangeable indices resting on the isolated case (Proposition 8.2),
`Cluster.QuantumSeed.upperClusterAlgebra_le_clusterAlgebra_of_isolated`, on freezing
(Proposition 8.5), `Cluster.QuantumSeed.upperClusterAlgebra_le_freeze` and
`Cluster.QuantumSeed.exists_pow_mul_mem_clusterAlgebra_of_mem_freeze`, on the relatively prime
pair of cluster variables at a sink or a source (Lemma 8.10),
`Cluster.QuantumSeed.exists_mul_add_mul_eq_one_of_sink`, and on Lemma 8.12,
`Cluster.mem_of_pow_mul_mem`.  The hypothesis of the criterion for surfaces is
`Surface.DartPattern.SurfaceType.exists_sink_or_source`: a triangulation with a suitable edge is
found by `Surface.DartPattern.NoPuncture.exists_flips_sink_or_source`, flips are mutations by
`Surface.DartPattern.NoPuncture.adj_flip` and `Surface.DartPattern.Flips.sameExchangeType`,
cutting along an edge is freezing and deleting by `Surface.DartPattern.sameExchangeType_cut`
(Proposition 9.3), and the sign condition (Lemma 9.6) is
`Surface.DartPattern.IsLabelling.adj_nonneg_of_sink` and
`Surface.DartPattern.IsLabelling.adj_pos_of_sink`.  The combinatorial statement is
`Surface.clusterAlgebra_eq_upperClusterAlgebra_of_side`, for the signed count of corners of the
labelling of the sides; this count is the skew-adjacency matrix of the triangulation by
`Surface.IdealTriangulation.skewAdjacency_eq`.  The hypotheses on the ideal vertices are
translated by `Surface.IdealTriangulation.exists_boundary_end_of_isBoundaryVertex`,
`Surface.IdealTriangulation.exists_vertex_ne_of_nontrivial_vertexSet`,
`Surface.DartPattern.noPuncture_ofSide` and `Surface.DartPattern.twoBdry_ofSide`.

Departures: the surfaces of the induction are replaced by the gluing patterns of their
triangulations, so that cutting is ungluing and no isotopy of arcs is needed; the isolated case
of Proposition 9.1 is the case of a zero exchange matrix inside the criterion; the edge found may
be a source instead of a sink; cutting along a loop at a marked point can leave a component with
a single marked point, so the triangulation is chosen by induction on the number of loops
instead; Proposition 8.2 is proved through the `2 ^ n` seeds of an isolated seed, and Lemma 8.12
by induction on the exponents; in Proposition 5.7 of Berenstein and Zelevinsky the first case is
proved by cancellation in the graded quantum torus, and a weaker form of their Lemma 5.8 is
used; the lemmas are proved over any commutative ring with a unit `v` in the place of
`q^{1/2}`, and the theorem is their case for Muller's ring of Laurent polynomials. -/
theorem clusterAlgebra_eq_upperClusterAlgebra_of_surfaceType_proved
    {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [DecidableEq E]
    (T : Surface.IdealTriangulation S F E)
    (hT : ∀ p : T.Vertex, T.IsBoundaryVertex p)
    (h2 : ∀ x : S, (T.vertexSet (connectedComponent x)).Nontrivial)
    {K : Type*} [DivisionRing K] [Algebra ℤ[T;T⁻¹] K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}
    (A : QuantumSeed (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit K ex)
    (hA : SameExchangeType (principalPart A.B) (principalPart T.exchangeMatrix)) :
    A.clusterAlgebra = A.upperClusterAlgebra := by
  have hA' : SameExchangeType (principalPart A.B)
      (principalPart ((Surface.skewAdjacency T.side).submatrix id
        (Subtype.val : {e : E // ¬ T.IsBoundaryEdge e} → E))) := by
    rw [← T.skewAdjacency_eq]
    exact hA
  refine Surface.clusterAlgebra_eq_upperClusterAlgebra_of_side T.side T.side_le_two
    (T.exists_boundary_end_of_isBoundaryVertex hT) (fun f => ?_) A hA'
  obtain ⟨g, g', k, l, hg, hg', hne⟩ := T.exists_vertex_ne_of_nontrivial_vertexSet h2 f
  exact ⟨g, g', k, l, hg, hg', fun h => hne (T.vertex_eq_vertex_iff.2 h)⟩

end Cluster
