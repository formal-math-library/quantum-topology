/-
The coevaluation as a filling whose structures are known from its first part.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Evaluation
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.OfSpinBordism
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Transfer.Junction

/-!
# The coevaluation and its first part

The complement of the empty link of an extended bordism is the bordism, so frames and spin
structures pass both ways.  The first part of the end of a bent cylinder is the end of the
cylinder at the time one, which determines a spin structure up to marks.

## Main results

* `BordismB.ExtendedSpinBordism.connectedSpace_toLinked_coevaluation`
* `BordismB.ExtendedSpinBordism.exists_eq_gauge_of_comap_inl_coevaluation`
-/

open scoped Manifold ContDiff
open Module Set Function Manifold.OrientedFrameBundle

noncomputable section

namespace BordismB

namespace ExtendedBordismB

variable {M N : ExtendedSurface} (W : ExtendedBordismB M N)

/-- A point of the bordism as a point outside the empty link. -/
def freeFront (y : W.toBordismB.carrier) : W.toLinkedEmpty.linkFree :=
  ⟨W.toBordismB.toOtherDiffeomorph y, W.linkFree_toLinkedEmpty _⟩

theorem freeBack_freeFront (y : W.toBordismB.carrier) : W.freeBack (W.freeFront y) = y :=
  W.toBordismB.toOtherDiffeomorph.symm_apply_apply y

theorem freeFront_freeBack (x : W.toLinkedEmpty.linkFree) : W.freeFront (W.freeBack x) = x :=
  Subtype.ext (W.toBordismB.toOtherDiffeomorph.apply_symm_apply _)

theorem contMDiff_freeFront : ContMDiff (𝓡∂ (2 + 1)) (Canon.collarModel 2) 1 W.freeFront :=
  fun x => (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
    (P := ContDiffWithinAtProp (𝓡∂ (2 + 1)) (Canon.collarModel 2) 1) W.freeFront ..).1
    ((W.toBordismB.toOtherDiffeomorph.contMDiff.of_le (by simp)).contMDiffAt (x := x))

theorem preserves_freeFront :
    W.toBordismB.orientation.Preserves W.toLinkedEmpty.freeOrientation W.freeFront := fun y => by
  have h : W.toLinkedEmpty.freeOrientation.PreservesAt W.toLinkedEmpty.freeOrientation
      (W.freeFront ∘ W.freeBack) (W.freeFront y) := by
    rw [show W.freeFront ∘ W.freeBack = id from funext W.freeFront_freeBack]
    exact W.toLinkedEmpty.freeOrientation.preservesAt_id _
  exact W.freeBack_freeFront y ▸ Manifold.Orientation.PreservesAt.of_comp_right
    (W.preserves_freeBack (W.freeFront y)) h
    (W.contMDiff_freeFront.mdifferentiable one_ne_zero _)
    (W.contMDiff_freeBack.mdifferentiable one_ne_zero _)

/-- The frames of the bordism outside the empty link. -/
abbrev frontFrame : C(Manifold.OrientedFrameBundle W.toBordismB.orientation,
    Manifold.OrientedFrameBundle W.toLinkedEmpty.freeOrientation) :=
  pushMap W.preserves_freeFront W.contMDiff_freeFront finrank_collarModel.symm

theorem frontFrame_backFrame
    (a : Manifold.OrientedFrameBundle W.toLinkedEmpty.freeOrientation) :
    W.frontFrame (W.backFrame a) = a := by
  refine Subtype.ext (Prod.ext (W.freeFront_freeBack a.1.1) (funext fun k => ?_))
  show tangentMap _ _ W.freeFront (tangentMap _ _ W.freeBack (a.1.2 _)) = _
  rw [← tangentMap_comp_at _ (W.contMDiff_freeFront.mdifferentiable one_ne_zero _)
      (W.contMDiff_freeBack.mdifferentiable one_ne_zero _),
    show W.freeFront ∘ W.freeBack = id from funext W.freeFront_freeBack, tangentMap_id]
  rfl

end ExtendedBordismB

/-- Structures with one restriction to the surface at the time one agree on loops. -/
theorem toFun_loop_eq_of_comap_timeFrame_one {M : ClosedOrientedManifold 2}
    {σ : Manifold.RigidSpinStructure M.orientation}
    {q q' : Manifold.RigidSpinStructure (cylinder M).orientation}
    (h : q.transport.comap (timeFrame M ⟨1, by simp⟩) = σ.transport)
    (h' : q'.transport.comap (timeFrame M ⟨1, by simp⟩) = σ.transport)
    {z : Manifold.OrientedFrameBundle (cylinder M).orientation} (ℓ : Path z z) :
    q.transport.toFun ℓ = q'.transport.toFun ℓ := by
  obtain ⟨u, -, e⟩ := (isProductSpin_gauge_cylinderMark h).exists_gauge two_pos
    (isProductSpin_gauge_cylinderMark h')
  refine (PathTransport.gauge_toFun_loop q.transport (cylinderMark q) ℓ).symm.trans
    (Eq.trans ?_ (PathTransport.gauge_toFun_loop q'.transport (cylinderMark q') ℓ))
  refine (PathTransport.gauge_toFun_loop _ u _).symm.trans ?_
  exact (congrArg (fun τ : PathTransport _ ℤˣ => τ.toFun ℓ) e).symm

namespace ExtendedSpinBordism

variable {S : ExtendedSpinSurface}
  {q : Manifold.RigidSpinStructure (cylinder S.toExtendedSurface.surface).orientation}
  (h : IsBentProduct S.spin q)

/-- The coevaluation of a connected surface is connected. -/
theorem connectedSpace_toLinked_coevaluation
    [ConnectedSpace S.toExtendedSurface.surface.carrier] :
    ConnectedSpace (coevaluation h).toLinked.bordism.carrier := by
  let M := S.toExtendedSurface.surface
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have : ConnectedSpace (Icc (0 : ℝ) 1) := ⟨⟨⟨0, by simp⟩⟩⟩
  exact ((cylinder M).toOtherDiffeomorph.surjective.comp
      (cylinderDiffeomorph M).symm.surjective).connectedSpace
    ((cylinder M).toOtherDiffeomorph.continuous.comp (cylinderDiffeomorph M).symm.continuous)

/-- The frames of the first part of the end are the adapted frames at the time one. -/
theorem backFrame_outFreeFrame_inl
    (p : Manifold.OrientedFrameBundle S.toExtendedSurface.surface.orientation) :
    (coevaluation h).toExtendedBordismB.backFrame
        ((coevaluation h).toExtendedBordismB.toLinkedEmpty.outFreeFrame
          (push (Manifold.Orientation.preserves_inl S.toExtendedSurface.surface.orientation
            S.reverse.toExtendedSurface.surface.orientation) ContMDiff.inl p)) =
      timeFrame S.toExtendedSurface.surface ⟨1, by simp⟩ p :=
  ((coevaluation h).toExtendedBordismB.isEndFrame_backFrame_out _).eq
    ((isEndFrame_cylinderFrame_one p).elimCollar_inl
      ((cylinder S.toExtendedSurface.surface).bendIn.isLocalDiffeomorph_outCollar.contMDiff.of_le
        (by simp)))

/-- **Structures on the coevaluation known from the first part of its end differ by marks.** -/
theorem exists_eq_gauge_of_comap_inl_coevaluation
    (r r' : Manifold.RigidSpinStructure (coevaluation h).toLinked.freeOrientation)
    (hr : r.transport.comap ((coevaluation h).toLinked.outFreeFrame.comp
      (push (Manifold.Orientation.preserves_inl S.toExtendedSurface.surface.orientation
        S.reverse.toExtendedSurface.surface.orientation) ContMDiff.inl)) = S.spin.transport)
    (hr' : r'.transport.comap ((coevaluation h).toLinked.outFreeFrame.comp
      (push (Manifold.Orientation.preserves_inl S.toExtendedSurface.surface.orientation
        S.reverse.toExtendedSurface.surface.orientation) ContMDiff.inl)) = S.spin.transport) :
    ∃ k, r' = r.gauge k := by
  let E := (coevaluation h).toExtendedBordismB
  let C : Manifold.RigidSpinStructure E.toLinkedEmpty.freeOrientation →
      Manifold.RigidSpinStructure E.toBordismB.orientation := fun s =>
    Manifold.RigidSpinStructure.comapMap E.preserves_freeFront E.contMDiff_freeFront
      finrank_collarModel.symm s
  have hC : ∀ s : Manifold.RigidSpinStructure E.toLinkedEmpty.freeOrientation,
      s.transport.comap ((coevaluation h).toLinked.outFreeFrame.comp
        (push (Manifold.Orientation.preserves_inl S.toExtendedSurface.surface.orientation
          S.reverse.toExtendedSurface.surface.orientation) ContMDiff.inl)) = S.spin.transport →
      (C s).transport.comap (timeFrame S.toExtendedSurface.surface ⟨1, by simp⟩) =
        S.spin.transport := by
    intro s hs
    refine (PathTransport.comap_comp s.transport E.frontFrame
      (timeFrame S.toExtendedSurface.surface ⟨1, by simp⟩)).symm.trans (Eq.trans ?_ hs)
    refine congrArg s.transport.comap (ContinuousMap.ext fun p => ?_)
    exact (congrArg E.frontFrame (backFrame_outFreeFrame_inl h p)).symm.trans
      (E.frontFrame_backFrame _)
  refine Manifold.RigidSpinStructure.exists_eq_gauge_of_forall_loop r r' fun z ℓ => ?_
  have hback : ∀ s : Manifold.RigidSpinStructure E.toLinkedEmpty.freeOrientation,
      (C s).transport.toFun (ℓ.map E.backFrame.continuous) = s.toFun ℓ := fun s =>
    s.transport.toFun_congr _ ℓ fun t => E.frontFrame_backFrame (ℓ t)
  exact (hback r).symm.trans
    ((toFun_loop_eq_of_comap_timeFrame_one (hC r hr) (hC r' hr') _).trans (hback r'))

end ExtendedSpinBordism

end BordismB

end
