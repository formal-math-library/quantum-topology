/-
Existence of smooth Heegaard splittings of closed orientable smooth three-manifolds.
-/
import Canon.Bridge.Proofs.Heegaard.NodeHandlebodies
import Canon.Bridge.Proofs.Heegaard.SmoothSides
import Canon.Bridge.Proofs.Heegaard.SmallModel
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.CancelIteration
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.MiddleExistence
import Canon.Lemmas.Manifold3.StabilisationImage
import Canon.Manifold3.HeegaardGenus

/-!
# Smooth Heegaard splittings exist

A flow with one source and one sink has a middle surface, whose closed sides are smooth
handlebodies.  So the Heegaard genus of a closed connected oriented smooth three-manifold is a
natural number, and some smooth splitting has this genus.

## Main results

* `Bridge.exists_isSmoothHeegaardSplitting`: a smooth splitting exists.
* `Bridge.exists_smoothHeegaardGenus_eq`: one of them realises the genus.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Bridge

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A closed connected oriented smooth three-manifold has a smooth Heegaard splitting. -/
theorem exists_isSmoothHeegaardSplitting (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (g : ℕ) (H₁ H₂ : Set M), Manifold3.IsSmoothHeegaardSplitting g H₁ H₂ := by
  obtain ⟨N, ⟨Φ⟩⟩ := exists_closedOrientedManifold_diffeomorph o
  have : ConnectedSpace N.carrier :=
    Φ.toHomeomorph.symm.surjective.connectedSpace Φ.toHomeomorph.symm.continuous
  obtain ⟨H⟩ := Canon.exists_heegaardFlow N
  obtain ⟨m⟩ := H.nonempty_middleSurface
  exact ⟨_, _, _, (isSmoothHeegaardSplitting_node ⟨H, m⟩).image Φ⟩

/-- The Heegaard genus is a natural number and is the genus of a smooth splitting. -/
theorem exists_smoothHeegaardGenus_eq (o : Manifold.Orientation (𝓡 3) M) :
    ∃ g : ℕ, Manifold3.smoothHeegaardGenus M = g ∧
      ∃ H₁ H₂ : Set M, Manifold3.IsSmoothHeegaardSplitting g H₁ H₂ := by
  classical
  have hex : ∃ g : ℕ, ∃ H₁ H₂ : Set M, Manifold3.IsSmoothHeegaardSplitting g H₁ H₂ :=
    exists_isSmoothHeegaardSplitting o
  refine ⟨Nat.find hex, le_antisymm (iInf₂_le (Nat.find hex) (Nat.find_spec hex)) (le_iInf₂ fun g hg => ?_),
    Nat.find_spec hex⟩
  exact_mod_cast Nat.find_min' hex hg

end Bridge
