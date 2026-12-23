/-
Two surfaces placed at one side differ by an orientation preserving diffeomorphism.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlacedMove
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlacedPair
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Assembly

/-!
# Surfaces placed at one side

A side is the image of the low side of a node under an orientation preserving diffeomorphism, so
two parametrisations of its frontier by placed surfaces differ by an orientation preserving
diffeomorphism.

## Main results

* `FloerAnalysis.Link.exists_identification_of_isSide`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open Canon MOV

variable {M : Canon.ClosedOrientedManifold 3}

/-- **Identification.**  Two placements at one side differ by an orientation preserving
diffeomorphism of the surfaces. -/
theorem exists_identification_of_isSide {U : Set M.carrier} (hU : IsSide U) {D D' : PointedDiagram}
    {K K' : Set M.carrier} {e : D.Surface → M.carrier} {e' : D'.Surface → M.carrier}
    (h : IsPlaced D K U e) (h' : IsPlaced D' K' U e') :
    ∃ φ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface,
      IsOrientationPreservingOn φ univ ∧ ∀ x, e' (φ x) = e x := by
  obtain ⟨N, hN⟩ := hU
  obtain ⟨F, hF, hFU⟩ := (IsFlowMovable.symm hN).exists_diffeomorph
  obtain ⟨φ, hφ, hφe⟩ := exists_diffeomorph_of_isPlaced N (hFU ▸ h.map F hF) (hFU ▸ h'.map F hF)
  exact ⟨φ, hφ, fun x => F.injective (hφe x)⟩

end FloerAnalysis.Link

end
