import Canon.Cluster.QuantumSeed
import Canon.Surface.IdealTriangulation.ExchangeMatrix
import Canon.Surface.IdealTriangulation.Vertex
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Topology.Connected.Basic

/-!
# Quantum cluster algebras of surface type are upper cluster algebras

Muller's theorem that a quantum cluster algebra whose exchange type is that of a triangulated
marked surface, with all marked points on the boundary and at least two of them in every
connected component, equals its quantum upper cluster algebra.
-/

open scoped LaurentPolynomial

namespace Cluster

/-- **Muller's theorem** (Theorem 9.7). Let `T` be an ideal triangulation of a surface `S` all of
whose ideal vertices, the marked points, lie on the boundary, with at least two ideal vertices in
every connected component of `S`. The quantum cluster algebra of the surface has the seed of `T`,
whose exchange matrix is the exchange matrix of `T`. Let `A` be a quantum seed over Muller's
ground ring `ℤ[q^{1/2}, q^{-1/2}]`, the Laurent polynomials in the formal variable `q^{1/2}`, in
any skew field, whose exchange matrix has a principal part of the same exchange type as the
principal part of the exchange matrix of `T`. Then the quantum cluster algebra of `A` equals its
quantum upper cluster algebra.

Catalogue: qt-thm-muller-s-theorem-that-quantum-cluster-algebras-of-marked-sur
First proved or stated (we believe): Muller (2016), Skein and cluster algebras of marked surfaces. -/
theorem clusterAlgebra_eq_upperClusterAlgebra_of_surfaceType
    {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [DecidableEq E]
    (T : Surface.IdealTriangulation S F E)
    (hT : ∀ p : T.Vertex, T.IsBoundaryVertex p)
    (h2 : ∀ x : S, (T.vertexSet (connectedComponent x)).Nontrivial)
    {K : Type*} [DivisionRing K] [Algebra ℤ[T;T⁻¹] K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}
    (A : QuantumSeed (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit K ex)
    (hA : SameExchangeType (principalPart A.B) (principalPart T.exchangeMatrix)) :
    A.clusterAlgebra = A.upperClusterAlgebra := sorry

end Cluster
