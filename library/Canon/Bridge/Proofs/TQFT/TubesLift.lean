/-
Open sets off the closed unit tubes carried into the exterior of the tubes.
-/
import Canon.Bridge.Proofs.TQFT.ClosedTubes

/-!
# Open sets carried into the exterior of tubes

An open set of a closed manifold off the closed unit tubes is carried into the interior of the
exterior of the tubes by the inverse of the stretching.

## Main definitions

* `Canon.TubeExterior.tubesLift`
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Canon.TubeExterior

variable {M : ClosedOrientedManifold 3} {k : ℕ} {t : Fin k → Circle × ℂ → M.carrier}
  [Nonempty (Fin k)] (h : IsFramedLinkTubes M.orientation t) {U : Opens M.carrier}
  (hU : ∀ z ∈ U, ∀ i, z ∉ t i '' {p | ‖p.2‖ ≤ 1})

/-- An open set off the closed unit tubes carried into the exterior. -/
def tubesLift (z : U) : (closedTubesExterior h).carrier :=
  (mem_image_interior_tubesStretching h (hU z.1 z.2)).choose

theorem tubesLift_mem_interior (z : U) :
    tubesLift h hU z ∈ (collarModel 2).interior (closedTubesExterior h).carrier :=
  (mem_image_interior_tubesStretching h (hU z.1 z.2)).choose_spec.1

@[simp]
theorem tubesStretching_tubesLift (z : U) : tubesStretching h (tubesLift h hU z) = z.1 :=
  (mem_image_interior_tubesStretching h (hU z.1 z.2)).choose_spec.2

theorem tubesLift_injective : Injective (tubesLift h hU) := fun z z' e =>
  Subtype.ext (by rw [← tubesStretching_tubesLift h hU z, e, tubesStretching_tubesLift h hU z'])

theorem isLocalDiffeomorph_tubesLift :
    IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ (tubesLift h hU) := fun z => by
  have hs := (isLocalDiffeomorphAt_and_preservesOrientationAt_tubesStretching h
    (tubesLift_mem_interior h hU z)).1
  have hz : tubesStretching h (tubesLift h hU z) = z.1 := tubesStretching_tubesLift h hU z
  have hi : IsLocalDiffeomorphAt (𝓡 3) (collarModel 2) ∞ hs.localInverse z.1 :=
    hz ▸ hs.localInverse_isLocalDiffeomorphAt
  refine ((U.isLocalDiffeomorph_val (n := ∞) z).comp _ _ hi).congr_of_eventuallyEq ?_
  have hev : ∀ᶠ y in 𝓝 z.1, tubesStretching h (hs.localInverse y) = y :=
    hz ▸ hs.localInverse_eventuallyEq_right
  filter_upwards [(continuous_subtype_val.tendsto z).eventually hev] with y hy
  exact injective_tubesStretching h ((tubesStretching_tubesLift h hU y).trans hy.symm)

theorem isOrientationPreserving_tubesLift :
    IsOrientationPreserving (M.orientation.restrict U) (closedTubesExterior h).orientation
      (tubesLift h hU) := fun z => by
  obtain ⟨hs, ho⟩ := isLocalDiffeomorphAt_and_preservesOrientationAt_tubesStretching h
    (tubesLift_mem_interior h hU z)
  refine ho.of_comp_left ?_ (hs.mdifferentiableAt (by simp))
    ((isLocalDiffeomorph_tubesLift h hU z).mdifferentiableAt (by simp))
  rw [show tubesStretching h ∘ tubesLift h hU = Subtype.val from
    funext (tubesStretching_tubesLift h hU)]
  exact M.orientation.isOrientationPreserving_restrict U z

/-- Read through the stretching and a further map, a lifted link is the link under that map. -/
theorem image_support_map_tubesLift {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {f : M.carrier → N}
    (hf : ∀ z ∈ U, MDifferentiableAt (𝓡 3) (𝓡 3) f z) (L : FramedLink (𝓡 3) U) :
    tangentMap (collarModel 2) (𝓡 3) (f ∘ tubesStretching h) ''
        (L.map (isLocalDiffeomorph_tubesLift h hU).contMDiff (tubesLift_injective h hU)
          (isOrientationPreserving_tubesLift h hU).injective_mfderiv).support =
      tangentMap (𝓡 3) (𝓡 3) (f ∘ Subtype.val : U → N) '' L.support := by
  have e : (f ∘ tubesStretching h) ∘ tubesLift h hU = f ∘ Subtype.val :=
    funext fun z => congrArg f (tubesStretching_tubesLift h hU z)
  refine ((congrArg (image _) (FramedLink.support_map ..)).trans (image_image ..)).trans
    (image_congr fun v _ => ?_)
  have hs := (isLocalDiffeomorphAt_and_preservesOrientationAt_tubesStretching h
    (tubesLift_mem_interior h hU v.proj)).1
  have hfd : MDifferentiableAt (𝓡 3) (𝓡 3) f (tubesStretching h (tubesLift h hU v.proj)) := by
    rw [tubesStretching_tubesLift]
    exact hf _ v.proj.2
  exact (tangentMap_comp_at v (hfd.comp _ (hs.mdifferentiableAt (by simp)))
    ((isLocalDiffeomorph_tubesLift h hU v.proj).mdifferentiableAt (by simp))).symm.trans
    (congrArg (fun φ => tangentMap (𝓡 3) (𝓡 3) φ v) e)

end Canon.TubeExterior

end
