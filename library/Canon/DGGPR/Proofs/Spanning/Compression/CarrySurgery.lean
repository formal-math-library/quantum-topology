/-
The surgered cylinder as surgery on the cylinder of this library.
-/
import Canon.Bridge.Proofs.Bordism.SurgeryGluing
import Canon.DGGPR.Proofs.Spanning.Compression.Surgery

/-!
# The surgered cylinder as surgery on the cylinder

Read in this library, the surgered cylinder is surgery on the cylinder along the tube of the band,
by the gluing map `DGGPR.Spanning.BandSurgery.carry`, which thus preserves orientations.

## Main results

* `DGGPR.Spanning.BandSurgery.isSurgeryAlong_carry`.
* `DGGPR.Spanning.BandSurgery.preservesAt_carry`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter BordismB

noncomputable section

universe u

namespace DGGPR.Spanning

/-- A map that preserves the orientations read in the other part of the library preserves them. -/
theorem preservesAt_of_toOther {A B A' B' : ClosedOrientedManifold 2} {W : BordismB A B}
    {Z : BordismB A' B'} {f : W.carrier → Z.carrier} {w : W.carrier}
    (hd : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f w)
    (hf : Canon.PreservesOrientationAt W.toOther.orientation Z.toOther.orientation
      (Z.toOtherPoint ∘ f ∘ W.toOtherPoint.symm) (W.toOtherPoint w)) :
    W.orientation.PreservesAt Z.orientation f w := by
  have h := (Manifold.Orientation.preservesAt_iff_other
    (OverCollarModel.orientation W.carrier W.orientation)
    (OverCollarModel.orientation Z.carrier Z.orientation) _ _).2 hf
  refine (Manifold.ModelChange.preservesAt_equiv_comp_iff (oX := W.orientation)
    (o := Z.orientation) (h := chartAt_mem_collarHomeomorph_source Z.carrier)
    (contMDiffOn_collarHomeomorph_symm 1) (contMDiffOn_collarHomeomorph_symm_symm 1) hd).1 ?_
  have hW := Manifold.ModelChange.preserves_equiv (contMDiffOn_collarHomeomorph_symm 1)
    (contMDiffOn_collarHomeomorph_symm_symm 1) W.orientation w
  have hc : MDifferentiableAt (Canon.collarModel 2) (Canon.collarModel 2)
      (Z.toOtherPoint ∘ f ∘ W.toOtherPoint.symm) (W.toOtherPoint w) :=
    ((Z.toOtherDiffeomorph.mdifferentiable (by simp) _).comp _
      (show MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f
        (W.toOtherPoint.symm (W.toOtherPoint w)) by rwa [Equiv.symm_apply_apply])).comp _
      (W.toOtherDiffeomorph.symm.mdifferentiable (by simp) _)
  exact h.comp hW hc (W.toOtherDiffeomorph.mdifferentiable (by simp) _)

namespace BandSurgery

variable {C : Type u} {S : DecoratedSurface C} (B : BandSurgery S)

/-- **The surgered cylinder is surgery on the cylinder**, read in the other part of the library. -/
theorem isSurgeryAlong_carry :
    (cylinder S.surface).toOther.IsSurgeryAlong B.manifold.toOther
      (fun _ : Fin 1 => fun p => (cylinder S.surface).toOtherPoint (B.knotTube p))
      (fun i p => roundTrip B.surgered (B.newTube i p))
      (fun x => B.manifold.toOtherPoint
        (B.carry ((cylinder S.surface).toOtherPoint.symm x))) := by
  have hnear : ∀ x : S.surface.carrier, ∀ᶠ p in 𝓝 (x, (0 : EuclideanHalfSpace 1)),
      Manifold.halfLineCoord p.2 ≤ 1 / 16 := fun x =>
    ((Canon.Manifold.continuous_halfLineCoord.comp continuous_snd).continuousAt.eventually_lt
      continuousAt_const (show (0 : ℝ) < 1 / 16 by norm_num)).mono fun _ h => h.le
  exact B.isSurgery.map (cylinderPair S.surface) (roundTrip B.surgered)
    (isOrientationPreserving_cylinderPair S.surface)
    (isOrientationPreserving_roundTrip B.surgered)
    (fun x => (hnear x).mono fun p hp => cylinderPair_inCollar S.surface p hp)
    (fun x => (hnear x).mono fun p hp => cylinderPair_outCollar S.surface p hp)
    (fun _ => Eventually.of_forall fun _ => roundTrip_inCollar B.surgered _)
    (fun _ => Eventually.of_forall fun _ => roundTrip_outCollar B.surgered _)

/-- The gluing map keeps the orientation off the knot. -/
theorem preservesAt_carry {x : (cylinder S.surface).carrier} (hx : x ∈ B.exterior) :
    (cylinder S.surface).orientation.PreservesAt B.manifold.orientation B.carry x := by
  refine preservesAt_of_toOther ((B.isLocalDiffeomorphAt_carry hx).mdifferentiableAt (by simp))
    (B.isSurgeryAlong_carry.gluing.orientation _ fun i hi => ?_)
  obtain ⟨z, hz⟩ := hi
  exact hx ⟨z, (cylinder S.surface).toOtherPoint.injective hz⟩

end BandSurgery

end DGGPR.Spanning

end
