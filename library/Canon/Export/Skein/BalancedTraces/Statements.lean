import Canon.Export.Skein.ShiftedEdgeExponent
import Canon.Skein.ChekhovFock
import Canon.Skein.MarkedSurface
import Canon.Skein.Muller.Cluster
import Canon.Skein.MullerAlgebra

/-!
# Quantum traces with balanced values

The statement that Muller's skein algebra of a surface marked on its boundary embeds, for each
triangulation, in the balanced Chekhov–Fock algebra.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- For a compact surface `S` marked at finitely many boundary points, the complement of `U`, a
commutative ring `k` and a unit `v`, each triangulation has an injective algebra map from
Muller's skein algebra at `q = v ^ 2` to its Chekhov–Fock algebra at `v`, with balanced values,
which sends the class of every edge to the generator of that edge: the monomial of the edge
pushed off the marked points.

Catalogue: qt-thm-w-export-boundarymarked-hasbalancedtraces
Convention: the parameter of the Chekhov–Fock algebra is v with no opposite, the skein algebra being at q = v ^ 2, and the generator of an edge in the balanced algebra is the monomial of the pushed edge, the unit weight of an edge being in general unbalanced. -/
theorem exists_balanced_quantumTrace {S : Type*} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (U : TopologicalSpace.Opens S)
    (MS : Skein.MarkedSurface S (U : Set S)ᶜ) {F E : Type*} [Fintype F] [Fintype E]
    (Δ : Surface.IdealTriangulation U F E)
    (hΔ : Skein.MullerSkein.IsTriangulation MS.orientation Δ)
    (k : Type*) [CommRing k] (v : kˣ) :
    ∃ μ : Skein.MullerSkein MS.orientation ((U : Set S)ᶜ) k (v ^ 2) →ₐ[k]
        Skein.ChekhovFock k v Δ.side,
      Function.Injective μ ∧ (∀ x, μ x ∈ Skein.ChekhovFock.balanced v Δ.side) ∧
      ∀ e x, Skein.MullerSkein.IsEdgeClass MS.orientation v Δ e x →
        μ x = Skein.ChekhovFock.monomial v Δ.side (shiftedEdgeExponent Δ e) :=
  sorry

end Export
