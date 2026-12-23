import Canon.HigherFusion.Ribbon.Proofs.EndExcision
import Canon.HigherFusion.Ribbon.Proofs.PathFrames

/-!
# Framings by paths to rotations are not seen by Segal spaces

An oriented tangle with, at every parameter, a rotation and paths of frames from its trivialisation
to the rotation forgets to an oriented tangle.  Up to weak equivalences this is forgetting the
point where all labels at a parameter end, so transformations into a Segal space of Kan complexes
with contractible zeroth level do not see it.

## Main definitions

* `HigherFusion.framesForget`: forgetting rotations and paths.

## Main results

* `HigherFusion.isWeakEquivalence_precomp_framesForget`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord
open TangleGeneral TangleGeneral.Continuous
open TangleGeneral.Labels (Labelled PathSpace pathStart labelModel)
open TangleGeneral.Local (Sub)
open scoped unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace HigherFusion

/-- The frame at the start of a path has its starting plane. -/
theorem normalPlane_startFrame (z : FrameTrack) : normalPlane 2 1 (startFrame z) = framePlane z :=
  rfl

/-- **Forgetting rotations and paths of frames.** -/
def framesForget : (endLabelled framePlane frameRot).toDiagram ⟶ OrientedTang :=
  endLabelledFst framePlane frameRot ≫
    Labelled.map (a' := normalPlane 2 1) startFrame normalPlane_startFrame ≫ orientedTangIso.inv

/-- The starting plane of a time and a path. -/
def cylinderPlane : C(I × FrameTrack, Plane 2 1) :=
  framePlane.comp .snd

/-- The rotation of a time and a path. -/
def cylinderRot : C(I × FrameTrack, Matrix.rotationGroup 3) :=
  frameRot.comp .snd

/-- The label at a time: the frame there and the planes up to it. -/
def partialLabel : C(I × FrameTrack, PathSpace (normalPlane 2 1)) where
  toFun w := ⟨(frameOfPair (timePair (w.2, w.1)),
      (pathPlanes w.2).comp ⟨fun t => t * w.1, continuous_id.mul continuous_const⟩), by
    change pathPlanes w.2 (1 * w.1) = _
    rw [one_mul]
    rfl⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((frameOfPair.continuous.comp
      (timePair.continuous.comp continuous_swap)).prodMk ?_) _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact continuous_eval.comp (((pathPlanes.continuous.comp continuous_snd).comp
      continuous_fst).prodMk (continuous_snd.mul (continuous_fst.comp continuous_fst)))

/-- The label at a time starts at the starting plane. -/
theorem pathStart_partialLabel (w : I × FrameTrack) :
    pathStart (normalPlane 2 1) (partialLabel w) = cylinderPlane w := by
  change pathPlanes w.2 (0 * w.1) = framePlane w.2
  rw [zero_mul]
  rfl

/-- A point of the cylinder. -/
def timePoint (u : I) : C(FrameTrack, I × FrameTrack) :=
  ⟨fun z => (u, z), continuous_const.prodMk continuous_id⟩

/-- Its starting plane. -/
theorem cylinderPlane_timePoint (u : I) (z : FrameTrack) :
    cylinderPlane (timePoint u z) = framePlane z :=
  rfl

/-- Its rotation. -/
theorem cylinderRot_timePoint (u : I) (z : FrameTrack) :
    cylinderRot (timePoint u z) = (ContinuousMap.id _) (frameRot z) :=
  rfl

/-- A time of the cylinder, on labelled tangles with paths of frames. -/
def cylinderAt (u : I) : (endLabelled framePlane frameRot).toDiagram ⟶
    (endLabelled cylinderPlane cylinderRot).toDiagram :=
  endLabelledMap (timePoint u) (cylinderPlane_timePoint u) (.id _) (cylinderRot_timePoint u)

/-- The homotopy to a time of the cylinder. -/
def timeTo (u : I) : C(I × (I × FrameTrack), I × FrameTrack) where
  toFun w := (betweenTimes (u, w.2.1, w.1), w.2.2)
  continuous_toFun := (betweenTimes.continuous.comp (continuous_const.prodMk
    ((continuous_fst.comp continuous_snd).prodMk continuous_fst))).prodMk
      (continuous_snd.comp continuous_snd)

/-- Each time of the cylinder is a levelwise weak equivalence. -/
theorem isWeakEquivalence_cylinderAt (u : I) (d : (Fin (2 + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((cylinderAt u).app d) := by
  refine isWeakEquivalence_endLabelledMap_app (timePoint u) (cylinderPlane_timePoint u) (.id _)
    (cylinderRot_timePoint u) (.snd : C(I × FrameTrack, FrameTrack)) (fun _ => rfl) (.id _)
    (fun _ => rfl) d ?_ ?_
  · rw [← NatTrans.id_app, ← endLabelledMap_id]
    rfl
  · rw [← NatTrans.id_app, ← endLabelledMap_id]
    exact mk_endLabelledMap_app_eq (e := cylinderRot) (e' := cylinderRot) (timeTo u)
      (fun _ _ => rfl) .snd (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun z => Prod.ext (Subtype.ext (by simp [timeTo, timePoint, betweenTimes]))
        rfl)
      (fun z => Prod.ext (Subtype.ext (by simp [timeTo, betweenTimes])) rfl) (fun _ => rfl)
      (fun _ => rfl) d

/-- The cylinder, read as families of labelled tangles. -/
def cylinderMap : (endLabelled cylinderPlane cylinderRot).toDiagram ⟶
    (labelModel (normalPlane 2 1)).diagram :=
  endLabelledFst cylinderPlane cylinderRot ≫
    Labelled.map (a' := pathStart (normalPlane 2 1)) partialLabel pathStart_partialLabel ≫
      toLabelDiagram (normalPlane 2 1)

/-- A time of the cylinder, read as families of labelled tangles. -/
theorem cylinderAt_cylinderMap (u : I) (f : C(FrameTrack, PathSpace (normalPlane 2 1)))
    (hf : ∀ z, pathStart (normalPlane 2 1) (f z) = framePlane z)
    (h : partialLabel.comp (timePoint u) = f) :
    cylinderAt u ≫ cylinderMap =
      endLabelledFst framePlane frameRot ≫
        Labelled.map (a' := pathStart (normalPlane 2 1)) f hf ≫
          toLabelDiagram (normalPlane 2 1) := by
  subst h
  rfl

/-- At time one the cylinder forgets the point where the labels end. -/
theorem cylinderAt_one :
    cylinderAt 1 ≫ cylinderMap =
      toPathLabels ≫ toEndSub (normalPlane 2 1) ≫
        (endSub (normalPlane 2 1) (Set.univ : Set (NormalFrames 2 1))).ι ≫
          endFst (normalPlane 2 1) := by
  rw [cylinderAt_cylinderMap 1 toPathLabel pathStart_toPathLabel ?_, toEndSub_fst]
  · rfl
  refine ContinuousMap.ext fun z => Subtype.ext (Prod.ext (frameOfPair_timePair_one z) ?_)
  exact ContinuousMap.ext fun t => congrArg (pathPlanes z) (mul_one t)

/-- The constant path at the starting frame starts at the starting plane. -/
theorem pathStart_constPath_startFrame (z : FrameTrack) :
    pathStart (normalPlane 2 1) ((constPath (normalPlane 2 1)).comp startFrame z) = framePlane z :=
  rfl

/-- The constant path at a frame starts at its plane. -/
theorem pathStart_constPath_normalPlane (L : NormalFrames 2 1) :
    pathStart (normalPlane 2 1) (constPath (normalPlane 2 1) L) = normalPlane 2 1 L :=
  rfl

/-- The frame of the label at time zero. -/
theorem partialLabel_zero_fst (z : FrameTrack) :
    (partialLabel (0, z)).1.1 = startFrame z :=
  rfl

/-- The planes of the label at a time. -/
theorem partialLabel_snd (u : I) (z : FrameTrack) (t : I) :
    (partialLabel (u, z)).1.2 t = pathPlanes z (t * u) :=
  rfl

/-- At time zero the label is the frame with its constant path. -/
theorem partialLabel_timePoint_zero :
    partialLabel.comp (timePoint 0) = (constPath (normalPlane 2 1)).comp startFrame := by
  refine ContinuousMap.ext fun z => Subtype.ext (Prod.ext (partialLabel_zero_fst z) ?_)
  refine ContinuousMap.ext fun t => (partialLabel_snd 0 z t).trans ?_
  rw [mul_zero, pathPlanes_apply_zero, ← normalPlane_startFrame]
  rfl

/-- At time zero it forgets rotations and paths. -/
theorem cylinderAt_zero :
    cylinderAt 0 ≫ cylinderMap = framesForget ≫ orientedTangIso.hom ≫
      Labelled.map (a := normalPlane 2 1) (a' := pathStart (normalPlane 2 1))
        (constPath (normalPlane 2 1)) pathStart_constPath_normalPlane ≫
          toLabelDiagram (normalPlane 2 1) := by
  rw [cylinderAt_cylinderMap 0 ((constPath (normalPlane 2 1)).comp startFrame)
    pathStart_constPath_startFrame partialLabel_timePoint_zero, framesForget, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc (Labelled.map startFrame _),
    Labelled.map_comp_map]

/-- The frames form an open set of maps. -/
theorem isOpen_normalFrames :
    IsOpen ({L | Function.Injective (ContinuousLinearMap.adjoint L)} :
      Set (TangleSpace 2 1 →L[ℝ] EuclideanSpace ℝ (Fin 2))) :=
  ContinuousLinearMap.isOpen_injective.preimage (ContinuousLinearMap.adjoint (𝕜 := ℝ)
    (E := TangleSpace 2 1) (F := EuclideanSpace ℝ (Fin 2))).continuous

/-- **Transformations into a Segal space of Kan complexes with contractible zeroth level do not
see rotations and paths of frames to them.** -/
theorem isWeakEquivalence_precomp_framesForget {C : NUpleSimplicialSpace.{0} 3}
    (hK : ∀ d, SSet.KanComplex (C.obj d)) (hS : IsNUpleSegal C)
    (h₀ : IsWeakEquivalence
      (CartesianMonoidalCategory.toUnit (C.obj (op (zeroIndex 3))))) :
    IsWeakEquivalence (coherentNat.precomp framesForget C) := by
  have hend := isWeakEquivalence_precomp_endProjection (k := 2) (n := 1) isOpen_normalFrames
    (normalPlane 2 1) (C := C) hK hS h₀
  have h1 : IsWeakEquivalence (coherentNat.precomp (cylinderAt 1 ≫ cylinderMap) C) := by
    rw [cylinderAt_one, coherentNat.precomp_comp, coherentNat.precomp_comp]
    exact (hend.comp (Bridge.isWeakEquivalence_precomp
      (isWeakEquivalence_toEndSub (normalPlane 2 1)) hK)).comp
        (Bridge.isWeakEquivalence_precomp isWeakEquivalence_toPathLabels hK)
  have hM : IsWeakEquivalence (coherentNat.precomp cylinderMap C) := by
    rw [coherentNat.precomp_comp] at h1
    exact IsWeakEquivalence.of_comp_right
      (Bridge.isWeakEquivalence_precomp (isWeakEquivalence_cylinderAt 1) hK) h1
  have h0 : IsWeakEquivalence (coherentNat.precomp (cylinderAt 0 ≫ cylinderMap) C) := by
    rw [coherentNat.precomp_comp]
    exact hM.comp (Bridge.isWeakEquivalence_precomp (isWeakEquivalence_cylinderAt 0) hK)
  rw [cylinderAt_zero, coherentNat.precomp_comp] at h0
  refine IsWeakEquivalence.of_comp_left (Bridge.isWeakEquivalence_precomp (fun d => ?_) hK) h0
  exact (isWeakEquivalence_of_isIso (orientedTangIso.hom.app d)).comp
    ((isWeakEquivalence_constPath_normalPlane d).comp
      (isWeakEquivalence_toLabelDiagram (normalPlane 2 1) d))

end HigherFusion

end
