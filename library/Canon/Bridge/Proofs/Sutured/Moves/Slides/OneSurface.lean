/-
Two diagrams with one surface are joined by isotopies and handleslides.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Slides.Descent
import Canon.Bridge.Proofs.Sutured.Moves.Slides.Mirror
import Canon.Lemmas.Sutured.FloerDataExists
import Canon.Lemmas.Sutured.Slides.DiagramSystems
import Canon.Lemmas.Sutured.Slides.Realise.Step

/-!
# Diagrams on one surface

Two balanced diagrams with the same surface have complete systems of circles that kill each
other, so the systems are joined; as single steps between systems are realised by diagrams, a
chain of isotopies and handleslides leads from the first diagram to the second with its circles
renumbered.

## Main results

* `Sutured.BalancedDiagram.exists_joined_of_range_eq`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Sutured

namespace BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- **Diagrams with one surface are joined** by isotopies and handleslides up to a diffeomorphism,
when every step between systems of circles is realised in either family. -/
theorem exists_joined_of_range_eq
    {D D' : BalancedDiagram γ} (h : range D'.inclusion = range D.inclusion) :
    ∃ D'' : BalancedDiagram γ,
      Relation.ReflTransGen (fun A B : BalancedDiagram γ => A.IsIsotopy B ∨ A.IsHandleslide B)
        D D'' ∧ range D''.inclusion = range D'.inclusion ∧
        ∃ σ τ : Fin D''.size ≃ Fin D'.size, ∀ i,
          D''.lowerInM i = D'.lowerInM (σ i) ∧ D''.upperInM i = D'.upperInM (τ i) := by
  have hjoin : ∀ (E : BalancedDiagram γ) {n m : ℕ} {a : Fin n → Circle → E.Surface}
      {b : Fin m → Circle → E.Surface}, Slides.IsCompleteSystem a → Slides.IsCompleteSystem b →
      (∀ j, Slides.IsKilledBy (fun i => range (a i)) (range (b j))) →
      (∀ i, Slides.IsKilledBy (fun j => range (b j)) (range (a i))) →
      Slides.SystemsJoined a b := fun E n m a b ha hb hk hk' => by
    have := E.t2Space_surface
    have := E.secondCountableTopology_surface
    exact Slides.systemsJoined_of_killed ha hb hk hk'
  have hlow := fun (E : BalancedDiagram γ) (δ : Fin E.size → Circle → E.Surface)
    (hs : Slides.IsSystemStep E.lower δ) => E.realises_lower_of_isSystemStep hs
  have hupp := realises_upper_of_lower (γ := γ)
    fun E δ hs => E.realises_lower_of_isSystemStep hs
  obtain ⟨δ, hδ, hδc, hk, hk'⟩ := D.exists_lower_system D' h
  refine exists_joined_of_realises hδ hδc
    (realises_of_systemsJoined (fun E => E.isCompleteSystem_lower) hlow
      (hjoin D D.isCompleteSystem_lower hδc hk hk')) (fun E hE => ?_) h
  obtain ⟨ε, hε, hεc, hεk, hεk'⟩ := E.exists_upper_system D' (h.trans hE.symm)
  exact ⟨ε, hε, hεc, realises_of_systemsJoined (fun E => E.isCompleteSystem_upper) hupp
    (hjoin E E.isCompleteSystem_upper hεc hεk hεk')⟩

end BalancedDiagram

end Sutured

end
