/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique
import Canon.FieldTheoryResults.SurgeryHQFT.RibbonGraph

/-!
# Box embeddings as charts

## Main results

* `ShortProofs.SurgeryHQFT.IsBoxEmbedding.exists_localDiffeomorph`: a box embedding is a chart
  about the box.
-/

open Set Filter FieldTheoryResults.SurgeryHQFT RibbonGraphB DefectTQFT HQFT
open scoped Manifold ContDiff Topology

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {W : HQFT.Cobordism.{0} 2}

/-- A box embedding parametrises an open set about the box and preserves orientations there. -/
theorem IsBoxEmbedding.exists_localDiffeomorph {e : ℝ × ℝ × ℝ → W.W} (he : IsBoxEmbedding W e) :
    ∃ U : Set (ℝ × ℝ × ℝ), IsOpen U ∧ box ⊆ U ∧ InjOn e U ∧ ∀ p ∈ U,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ e p ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        W.orientation.toOrientation e p := by
  obtain ⟨U, hU, hbU, hs, hi, -, ho⟩ := he
  exact ⟨U, hU, hbU, hi, fun p hp => ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (hU.mem_nhds hp) fun z hz => hs.contMDiffAt (hU.mem_nhds hz))
    (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (ho p hp)), ho p hp⟩⟩

end ShortProofs.SurgeryHQFT

end
