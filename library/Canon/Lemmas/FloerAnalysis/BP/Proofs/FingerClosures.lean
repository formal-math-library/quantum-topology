/-
The closed half moon and the closed finger of a finger disc.
-/
import Canon.Lemmas.FloerAnalysis.BP.FingerDisc
import Canon.Lemmas.FloerAnalysis.BP.FingerPlane
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.RectangleCharts

/-!
# The closed pieces of a finger disc

The half moon and the finger of a finger disc have closures in one chart of the surface, and these
have only the common points of the two circles in common.

## Main results

* `FloerAnalysis.BP.IsFingerDisc.exists_chart`: the chart.
* `FloerAnalysis.BP.IsFingerDisc.closure_inter_subset`: the common points.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP.IsFingerDisc

variable {D : PointedDiagram} {R : Set D.Surface} {φ : ℂ → D.Surface} {O : Set ℂ}

/-- The closure of a piece of the disc between two round circles. -/
theorem closure_image_subset (h : IsFingerDisc D R φ O) {c c' : ℂ} (hc : ‖c‖ = 1 / 2) :
    closure (φ '' (ball c 1 \ closedBall c' 1)) ⊆ φ '' (closedBall c 1 \ ball c' 1) := by
  have hO := (ball_half_subset hc).2.2.trans h.subset
  exact closure_minimal
    (image_mono (sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall))
    (((isCompact_closedBall c 1).diff isOpen_ball).image_of_continuousOn
      (h.isDisc.contMDiffOn.continuousOn.mono (sdiff_subset.trans hO))).isClosed

/-- **The chart.** -/
theorem exists_chart (h : IsFingerDisc D R φ O) :
    ∃ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface,
      closure (φ '' halfMoon) ∪ closure (φ '' fingerTip) ⊆ χ.source := by
  have : PreconnectedSpace D.Surface := D.isOfType.connectedSpace.toPreconnectedSpace
  set T := Complex.equivRealProdCLM.symm.toHomeomorph
  have hin : ball (0 : ℂ) 2 ⊆ interior (closedBall 0 2) := isOpen_ball.subset_interior_iff.2
    ball_subset_closedBall
  obtain ⟨χ, hχ, hK⟩ := Isotopy.exists_chart_of_injOn (G := φ ∘ T) (K := T ⁻¹' closedBall 0 2)
    (T.isCompact_preimage.2 (isCompact_closedBall 0 2))
    ((convex_closedBall 0 2).linear_preimage Complex.equivRealProdCLM.symm.toLinearMap)
    (by
      rw [← T.preimage_interior]
      exact ⟨0, hin (by simp [T])⟩)
    ((h.isDisc.contMDiffOn.continuousOn.mono h.subset).comp T.continuous.continuousOn
      (mapsTo_preimage _ _))
    ((h.isDisc.injOn.mono h.subset).comp T.injective.injOn (mapsTo_preimage _ _))
  have hball : ∀ {c c' : ℂ}, ‖c‖ = 1 / 2 →
      closure (φ '' (ball c 1 \ closedBall c' 1)) ⊆ χ.source := fun {c c'} hc q hq => by
    obtain ⟨z, hz, rfl⟩ := h.closure_image_subset hc hq
    refine hK ⟨T.symm z, ?_, by simp⟩
    rw [← T.preimage_interior, mem_preimage, T.apply_symm_apply]
    refine hin (mem_ball_zero_iff.2 ?_)
    have h1 := norm_le_norm_add_norm_sub c z
    have h2 := mem_closedBall_iff_norm'.1 hz.1
    linarith
  exact ⟨χ, hχ, union_subset (hball (by simp)) (hball (by simp))⟩

/-- **The common points** of the closed half moon and the closed finger. -/
theorem closure_inter_subset (h : IsFingerDisc D R φ O) :
    closure (φ '' halfMoon) ∩ closure (φ '' fingerTip) ⊆
      range h.pairData.a ∩ range h.pairData.b := by
  rintro q ⟨hq, hq'⟩
  obtain ⟨z, hz, rfl⟩ := h.closure_image_subset (by simp) hq
  obtain ⟨z', hz', he⟩ := h.closure_image_subset (by simp) hq'
  have hsub : ∀ {c : ℂ}, ‖c‖ = 1 / 2 → closedBall c 1 ⊆ O := fun hc =>
    (ball_half_subset hc).2.2.trans h.subset
  obtain rfl := h.isDisc.injOn (hsub (by simp) hz'.1) (hsub (by simp) hz.1) he
  constructor
  · show φ z' ∈ range (discCircle φ (-(1 / 2)))
    rw [range_discCircle]
    exact ⟨z', le_antisymm hz.1 (not_lt.1 hz'.2), rfl⟩
  · show φ z' ∈ range (discCircle φ (1 / 2))
    rw [range_discCircle]
    exact ⟨z', le_antisymm hz'.1 (not_lt.1 hz.2), rfl⟩

end FloerAnalysis.BP.IsFingerDisc

end
