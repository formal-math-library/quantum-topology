/-
The connection of the bundle of frames and the bundle maps of isometries.
-/
import Canon.Lemmas.ChernSimons.Universal.Bundle
import Canon.Lemmas.ChernSimons.Universal.Connection

/-!
# The connection of the bundle of frames and its bundle maps

The form of the frames is a connection of the bundle of frames.  An isometry of Hilbert spaces
gives a bundle map that pulls this connection back to itself, over a smooth map of the bases.

## Main definitions and results

* `isConnection_frameConnection`: the connection of the bundle of frames.
* `frameBaseMap R j hj`: the map of bases of an isometry, `contMDiff_frameBaseMap`.
* `frameConnection_comp_mfderiv_map`: the bundle map preserves the connection.
-/

open ContinuousLinearMap MulOpposite Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.Universal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  (R : FrameRep I G) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {K' : Type} [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']

/-- The form of the frames is a connection of their bundle. -/
theorem isConnection_frameConnection [FiniteDimensional ℝ E] [CompactSpace G] :
    (frameBundle R K).IsConnection I 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K)
      (frameBundle_isSmooth R K) (frameConnection R K) where
  contMDiff := contMDiff_frameConnection R K
  equivariant := frameConnection_equivariant R K
  vertical := frameConnection_vertical R K

variable {K} (j : K →L[ℂ] K') (hj : adjoint j ∘L j = 1)

/-- The map of orbit spaces of an isometry of Hilbert spaces. -/
def frameBaseMap : frameBase R K → frameBase R K' :=
  Quotient.lift (fun F => frameProj R K' (FrameSpace.map j hj F)) fun F F' h => by
    obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 h
    show frameProj R K' (FrameSpace.map j hj (g • F')) = _
    rw [FrameSpace.map_smul, frameProj_smul]

/-- The map of frames lies over the map of orbit spaces. -/
theorem frameProj_map (F : FrameSpace R K) :
    frameProj R K' (FrameSpace.map j hj F) = frameBaseMap R j hj (frameProj R K F) :=
  rfl

/-- The map of orbit spaces is smooth. -/
theorem contMDiff_frameBaseMap [FiniteDimensional ℝ E] [CompactSpace G] :
    ContMDiff 𝓘(ℝ, frameModel R K) 𝓘(ℝ, frameModel R K') ∞ (frameBaseMap R j hj) :=
  contMDiff_frameBase_iff.2 (contMDiff_frameProj.comp (FrameSpace.contMDiff_map j hj))

/-- The bundle map of an isometry pulls the connection back to the connection. -/
theorem frameConnection_comp_mfderiv_map (F : FrameSpace R K) :
    frameConnection R K' (FrameSpace.map j hj F) ∘L
        mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K)
          𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K') (FrameSpace.map j hj) F =
      frameConnection R K F :=
  ContinuousLinearMap.ext fun v => frameConnection_map j hj F v

end ChernSimons.Universal
