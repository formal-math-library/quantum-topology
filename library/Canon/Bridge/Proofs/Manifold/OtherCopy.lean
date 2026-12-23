import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Skein.Transfer
import Canon.Manifold.OrientedDiffeomorphic
import Canon.Other.Proofs.Manifold.Oriented

/-!
# Bundled copies of closed oriented 3-manifolds

A closed oriented 3-manifold over any model is oriented diffeomorphic to the orientation read
from a bundled closed oriented 3-manifold of the other part of the library.

## Main results

* `Manifold.Orientation.exists_otherCopy`
-/

open scoped Manifold ContDiff

/-- A closed oriented 3-manifold over any model has a bundled copy of the other part of the library. -/
theorem Manifold.Orientation.exists_otherCopy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]
    [BoundarylessManifold I M] [T2Space M] [CompactSpace M] (hE : Module.finrank ℝ E = 3)
    (o : Orientation I M) :
    ∃ T : Canon.ClosedOrientedManifold 3, o.Diffeomorphic (ofOther T.orientation) := by
  obtain ⟨N, _, _, _, _, _, o', Φ, hΦ⟩ := Skein.OtherBridge.exists_euclidean_model hE o
  refine ⟨{ carrier := N, orientation := o'.toOther }, Φ, ?_⟩
  change o.Preserves (ofOther o'.toOther) Φ
  rwa [ofOther_toOther]
