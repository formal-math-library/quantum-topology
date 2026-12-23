/-
Claspers over star charts inside an open set.
-/
import Canon.Bridge.Proofs.Clasper.Assemble.Carried
import Canon.Bridge.Proofs.Manifold.ClosedOriented

/-!
# Claspers over star charts inside an open set

## Main results

* `Clasper.StarModel.exists_starClasper_subset`: a connected allowable clasper of
  `Canon.GraphClasper` with region in an open set gives one over star charts there, with a
  carried link.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Clasper.StarModel

open Canon.Clasper (Constituent)

variable {m : StarModel} {ψ : Constituent → SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)}

/-- A connected allowable clasper of the other part of the library in a closed manifold, with region in `V`,
gives one over star charts in `V` with a carried link. -/
theorem exists_starClasper_subset (h : m.IsCarrying ψ) (N : BordismB.ClosedOrientedManifold 3)
    (P : Canon.GraphClasper N.toOther.orientation) (V : Set N.carrier) (_ : IsOpen V)
    (hPV : P.region ⊆ V) (hc : P.IsConnected) (ha : P.IsAllowable) :
    ∃ (G : GraphClasper N.orientation (∅ : Set N.carrier)) (U : Set N.carrier)
      (τ : Fin G.numEdges × Bool → Circle × ℂ → N.carrier)
      (Φ : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier)
      (e : Fin G.numEdges × Bool ≃ Fin P.numEdges × Bool),
      IsConnected G.carrier ∧ G.IsAllowable ∧ G.numNodes = P.numNodes ∧ U ⊆ V ∧
        G.IsSurgeryTube U (fun i => Canon.solidTorusCover (τ i)) ∧
        (∀ i, range (τ i) ⊆ V) ∧ (∀ x ∉ V, Φ x = x) ∧
        Canon.IsOrientationPreserving N.toOther.orientation N.toOther.orientation Φ ∧
        P.IsCarriedLink Φ e τ := by
  obtain ⟨G, U, τ, D, e, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    m.exists_starClasper h (o := N.orientation) P hc ha
  exact ⟨G, U, τ, D, e, h1, h2, h3, h4.trans hPV, h5, fun i => ((h6 i).trans h4).trans hPV,
    fun x hx => h7 x fun hP => hx (hPV hP), h8, h9⟩

end Clasper.StarModel
