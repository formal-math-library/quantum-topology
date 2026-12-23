/-
Turns of frames in four-manifolds with universal covers that are not spin.
-/
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Manifold.FrameBundlePoint
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.BoundingTurn
import Canon.FurtherTheorems.NonspinCover

/-!
# Turns bound where the universal cover is not spin

* `FurtherTheorems.NonspinCover.turnBounds`: a turn of a frame is contractible among the frames of a
  closed four-manifold whose universal cover has no spin structure.
-/

open Set Function Manifold
open HandleCalculus.Wall
open scoped ContDiff

noncomputable section

namespace FurtherTheorems.NonspinCover

/-- **Turns bound** in a connected closed four-manifold whose universal cover is not spin. -/
theorem turnBounds {Z : ClosedFour} [ConnectedSpace Z.carrier] {x : Z.carrier}
    (h : ¬ HasSpinUniversalCover (𝓡∂ 4) x) : TurnBounds univ x := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 4) Z.carrier
  have := pathConnectedSpace_iff_connectedSpace.2 ‹ConnectedSpace Z.carrier›
  obtain ⟨X, _, p, hp, hs, hX⟩ := (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners
    (𝓡∂ 4) Z.carrier).exists_isCoveringMap_simplyConnectedSpace
  obtain ⟨y, rfl⟩ := hs x
  let _ := hp.isLocalHomeomorph.pullbackChartedSpace (H := EuclideanHalfSpace 4)
  have hm := hp.isLocalHomeomorph.isManifold_pullbackChartedSpace (𝓡∂ 4) ∞
  have hm1 : IsManifold (𝓡∂ 4) 1 X := .of_le (n := ∞) (by simp)
  have hl := hp.isLocalHomeomorph.isLocalDiffeomorph_pullbackChartedSpace (𝓡∂ 4) ∞
  have hc : ContMDiff (𝓡∂ 4) (𝓡∂ 4) 1 p := hl.contMDiff.of_le (by simp)
  have hb : ∀ z, Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) p z) := fun z =>
    ((hl z).mfderivToContinuousLinearEquiv (by simp)).bijective
  obtain ⟨b, rfl⟩ := OrientedFrameBundle.exists_proj_eq (Z.orientation.comap p hc hb) (by simp) y
  have : IsEmpty (SpinStructureB (Z.orientation.comap p hc hb) b) := not_nonempty_iff.1 fun hb' =>
    h ⟨X, _, _, hm, inferInstance, p, _, _, b, ⟨hp, hX, rfl⟩, hl, hb'⟩
  exact StableTheory.turnBounds_of_isEmpty_spinStructure (by simp) b hc
    (Manifold.Orientation.preserves_comap _ _ _ _)

end FurtherTheorems.NonspinCover

end
