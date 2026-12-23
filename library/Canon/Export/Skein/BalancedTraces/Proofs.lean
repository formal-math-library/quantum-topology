import Canon.Bridge.Proofs.Export.Skein.BalancedTrace
import Canon.Export.Skein.BalancedTraces.Statements

/-!
# Quantum traces with balanced values

Proof of the embedding of Muller's skein algebra of a triangulated marked surface in the balanced
Chekhov–Fock algebra.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- Each triangulation of a surface marked on its boundary has an injective quantum trace with
balanced values, sending edges to the monomials of the pushed edges.

Route: `Export.exists_balancedEmbedding_of_isTriangulation`.  The surface is carried to a model
(`exists_model_triangulation`), where the embedding of Muller's algebra in the quantum torus of
the triangulation by expansion in edges (`exists_torusEmbedding`) is composed with the change of
variables to the Chekhov–Fock algebra of the sides (`exists_edgeTorusHom`,
`Export.exists_chekhovFockHom`). -/
theorem exists_balanced_quantumTrace_proved {S : Type*} [TopologicalSpace S] [T2Space S]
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
        μ x = Skein.ChekhovFock.monomial v Δ.side (shiftedEdgeExponent Δ e) := by
  exact exists_balancedEmbedding_of_isTriangulation MS Δ hΔ v

end Export
