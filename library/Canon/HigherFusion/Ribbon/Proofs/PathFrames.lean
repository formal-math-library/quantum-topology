import Canon.HigherFusion.Ribbon.Proofs.EndModel
import Canon.HigherFusion.Ribbon.Proofs.OrientedLabels
import Canon.Lemmas.HigherFusion.Ribbon.FrameExtension
import Canon.Lemmas.HigherFusion.Ribbon.RowPairs

/-!
# Paths of frames that end at rotations

A path of matrices of positive determinant that ends at a rotation gives a label at the end of a
path of planes: the first two rows of the rotation and the planes of the rows.  Transport along
paths of planes from the end lifts paths of planes to such paths of matrices, so this is a
homotopy equivalence of labels over the starting plane and over the Gram–Schmidt equivalence of
rotations with frames.

## Main definitions

* `HigherFusion.FrameTrack`, `HigherFusion.framePlane`, `HigherFusion.frameRot`: the labels, their
  starting planes and their rotations.
* `HigherFusion.toPathLabel`: the label at the end of the path of planes.

## Main results

* `HigherFusion.isWeakEquivalence_toPathLabels`
-/

open CategoryTheory Simplicial Opposite HigherBord
open TangleGeneral.Continuous (Plane)
open TangleGeneral.Labels (PathSpace pathStart)
open scoped unitInterval Matrix

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace HigherFusion

/-- The frame of a pair of rows. -/
def frameOfPair : C(RowPair, NormalFrames 2 1) where
  toFun v := ⟨frameOfNormal (planeRows (crossMatrix v)), injective_adjoint_of_surjective fun w => by
    refine ⟨spaceVector ((crossMatrix v)⁻¹ *ᵥ Fin.snoc (EuclideanSpace.equiv (Fin 2) ℝ w) 0), ?_⟩
    change (EuclideanSpace.equiv (Fin 2) ℝ).symm
      (planeRows (crossMatrix v) (spaceCoords (spaceVector _))) = w
    rw [spaceCoords_spaceVector, ContinuousLinearEquiv.symm_apply_eq]
    funext i
    rw [planeRows_apply, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (Ne.isUnit (det_crossMatrix_pos v).ne'), Matrix.one_mulVec,
      Fin.snoc_castSucc]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_const.clm_comp (Continuous.clm_comp ?_
      continuous_const)) _
    exact continuous_clm_apply.2 fun y => continuous_pi fun i =>
      (continuous_apply (A := fun _ => ℝ) i.castSucc).comp
        (continuous_crossMatrix.matrix_mulVec (continuous_const (y := y)))

/-- Matrices with the same two rows have the same map to the plane. -/
theorem planeRows_congr {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ i : Fin 2, A i.castSucc = B i.castSucc) : planeRows A = planeRows B :=
  ContinuousLinearMap.ext fun x => funext fun i => congrArg (· ⬝ᵥ x) (h i)

/-- The frame of the rows of a matrix. -/
theorem val_frameOfPair_topRows (A : Matrix (Fin 3) (Fin 3) ℝ) (h : A.det ≠ 0) :
    (frameOfPair (topRows A h)).1 = frameOfNormal (planeRows A) :=
  congrArg frameOfNormal (planeRows_congr fun i => crossMatrix_castSucc _ i)

/-- A map with the rows of a frame takes its values. -/
theorem planeRows_setPlaneRows_frame (L : NormalFrames 2 1) :
    planeRows (setPlaneRows 0 (normalOfFrame L.1)) = normalOfFrame L.1 :=
  planeRows_setPlaneRows _ _

/-- The rows of a frame are independent. -/
theorem cross_frameRows_ne_zero (L : NormalFrames 2 1) :
    (fun j => normalOfFrame L.1 (Pi.single j 1) 0) ⨯₃
      (fun j => normalOfFrame L.1 (Pi.single j 1) 1) ≠ 0 := by
  let A := setPlaneRows 0 (normalOfFrame L.1)
  have hA : ∀ i : Fin 2, A i.castSucc = fun j => normalOfFrame L.1 (Pi.single j 1) i :=
    setPlaneRows_castSucc 0 _
  rw [← hA 0, ← hA 1, crossProduct_ne_zero_iff_linearIndependent, LinearIndependent.pair_iff]
  intro a b hab
  obtain ⟨v, hv⟩ := surjective_frame L ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b])
  have h : planeRows A (spaceCoords v) = ![a, b] := by
    rw [planeRows_setPlaneRows_frame]
    change EuclideanSpace.equiv (Fin 2) ℝ (L.1 (spaceVector (spaceCoords v))) = _
    rw [spaceVector_spaceCoords, hv, ContinuousLinearEquiv.apply_symm_apply]
  have h0 : A (0 : Fin 2).castSucc ⬝ᵥ spaceCoords v = a := congrFun h 0
  have h1 : A (1 : Fin 2).castSucc ⬝ᵥ spaceCoords v = b := congrFun h 1
  have hz := congrArg (· ⬝ᵥ spaceCoords v) hab
  simp only [add_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul, h0, h1] at hz
  exact mul_self_add_mul_self_eq_zero.1 hz

/-- The rows of a frame. -/
def pairOfFrame : C(NormalFrames 2 1, RowPair) where
  toFun L := ⟨fun i j => normalOfFrame L.1 (Pi.single j 1) i, cross_frameRows_ne_zero L⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
    exact (continuous_apply i).comp ((continuous_const.clm_comp
      (continuous_subtype_val.clm_comp continuous_const)).clm_apply continuous_const)

/-- The frame of the rows of a frame is the frame. -/
theorem frameOfPair_pairOfFrame (L : NormalFrames 2 1) : frameOfPair (pairOfFrame L) = L := by
  refine Subtype.ext ?_
  change frameOfNormal (planeRows (crossMatrix (pairOfFrame L))) = _
  rw [planeRows_congr (A := crossMatrix (pairOfFrame L))
    (B := setPlaneRows 0 (normalOfFrame L.1)) fun i => ?_, planeRows_setPlaneRows_frame,
    frameOfNormal_normalOfFrame]
  exact (crossMatrix_castSucc _ i).trans (setPlaneRows_castSucc 0 _ i).symm

/-- The rows of the frame of a pair are the pair. -/
theorem pairOfFrame_frameOfPair (v : RowPair) : pairOfFrame (frameOfPair v) = v := by
  refine Subtype.ext (funext fun i => funext fun j => ?_)
  change normalOfFrame (frameOfNormal (planeRows (crossMatrix v))) (Pi.single j 1) i = _
  rw [normalOfFrame_frameOfNormal, planeRows_apply, Matrix.mulVec_single_one,
    ← crossMatrix_castSucc v i]
  rfl

/-- Pairs orthogonal to the same vectors have the same plane. -/
theorem normalPlane_frameOfPair_congr {v w : RowPair}
    (h : ∀ x, (∀ i, v.1 i ⬝ᵥ x = 0) ↔ ∀ i, w.1 i ⬝ᵥ x = 0) :
    normalPlane 2 1 (frameOfPair v) = normalPlane 2 1 (frameOfPair w) := by
  refine grassmannian_ext ?_
  rw [toSubmodule_normalPlane, toSubmodule_normalPlane]
  refine congrArg Submodule.orthogonal (Submodule.ext fun u => ?_)
  have key : ∀ z : RowPair, (frameOfPair z).1 u = 0 ↔ ∀ i, z.1 i ⬝ᵥ spaceCoords u = 0 := fun z => by
    change (EuclideanSpace.equiv (Fin 2) ℝ).symm _ = 0 ↔ _
    rw [ContinuousLinearEquiv.map_eq_zero_iff, funext_iff]
    refine forall_congr' fun i => ?_
    rw [← crossMatrix_castSucc z i]
    rfl
  exact (key v).trans ((h _).trans (key w).symm)

/-- The paths of matrices of positive determinant that end at rotations. -/
abbrev FrameTrack : Type :=
  {z : C(I, Matrix (Fin 3) (Fin 3) ℝ) × Matrix.rotationGroup 3 //
    (∀ t, 0 < (z.1 t).det) ∧ z.1 1 = rotationMatrix z.2}

/-- The rows at a time of a path. -/
def timePair : C(FrameTrack × I, RowPair) where
  toFun w := topRows (w.1.1.1 w.2) (w.1.2.1 w.2).ne'
  continuous_toFun := Continuous.subtype_mk
    (continuous_pi fun i => (continuous_apply i.castSucc).comp
    (continuous_eval.comp (((continuous_fst.comp continuous_subtype_val).comp
      continuous_fst).prodMk continuous_snd))) _

/-- The frame at the start of a path. -/
def startFrame : C(FrameTrack, NormalFrames 2 1) :=
  frameOfPair.comp (timePair.comp ⟨fun z => (z, 0), continuous_id.prodMk continuous_const⟩)

/-- The plane at the start of a path. -/
def framePlane : C(FrameTrack, Plane 2 1) :=
  (normalPlane 2 1).comp startFrame

/-- The rotation at the end of a path. -/
def frameRot : C(FrameTrack, Matrix.rotationGroup 3) :=
  ⟨fun z => z.1.2, continuous_snd.comp continuous_subtype_val⟩

/-- The planes of the rows along a path. -/
def pathPlanes : C(FrameTrack, C(I, Plane 2 1)) :=
  ((normalPlane 2 1).comp (frameOfPair.comp timePair)).curry

/-- The matrix of a rotation depends continuously on it. -/
theorem continuous_rotationMatrix :
    Continuous fun r : Matrix.rotationGroup 3 => rotationMatrix r := by
  unfold rotationMatrix
  fun_prop

/-- The matrix of a rotation is invertible. -/
theorem det_rotationMatrix_ne_zero (r : Matrix.rotationGroup 3) : (rotationMatrix r).det ≠ 0 :=
  ne_of_eq_of_ne (rotationMatrix_facts r).1 one_ne_zero

/-- The starting plane is the first plane of the path. -/
theorem pathPlanes_apply_zero (z : FrameTrack) : pathPlanes z 0 = framePlane z :=
  rfl

/-- The first two rows of a rotation. -/
def rotationRows : C(Matrix.rotationGroup 3, RowPair) where
  toFun r := topRows (rotationMatrix r) (det_rotationMatrix_ne_zero r)
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun i : Fin 2 =>
    (continuous_apply i.castSucc).comp continuous_rotationMatrix) _

/-- The rows of a rotation, as a frame. -/
def frameOfRotation : C(Matrix.rotationGroup 3, NormalFrames 2 1) :=
  frameOfPair.comp rotationRows

/-- The rotation of a frame. -/
def rotationOfFrame : C(NormalFrames 2 1, Matrix.rotationGroup 3) :=
  gramRotation.comp pairOfFrame

/-- The rotation of the rows of a rotation is it. -/
theorem rotationOfFrame_frameOfRotation (r : Matrix.rotationGroup 3) :
    rotationOfFrame (frameOfRotation r) = r := by
  change gramRotation (pairOfFrame (frameOfPair (rotationRows r))) = r
  rw [pairOfFrame_frameOfPair]
  exact gramRotation_topRows r (det_rotationMatrix_ne_zero r)

/-- The rows at the end of a path are those of its rotation. -/
theorem timePair_one (z : FrameTrack) : timePair (z, 1) = rotationRows (frameRot z) :=
  Subtype.ext (funext fun i => congrFun z.2.2 i.castSucc)

/-- The frame at the end of a path is that of its rotation. -/
theorem frameOfPair_timePair_one (z : FrameTrack) :
    frameOfPair (timePair (z, 1)) = frameOfRotation (frameRot z) :=
  congrArg frameOfPair (timePair_one z)

/-- **The label at the end of the path of planes of a path of frames.** -/
def toPathLabel : C(FrameTrack, PathSpace (normalPlane 2 1)) where
  toFun z := ⟨(frameOfRotation (frameRot z), pathPlanes z),
    congrArg (normalPlane 2 1) (frameOfPair_timePair_one z)⟩
  continuous_toFun :=
    ((frameOfRotation.comp frameRot).continuous.prodMk pathPlanes.continuous).subtype_mk _

/-- The frames from the straightened rows to the frame. -/
def straightFrames : C(I × NormalFrames 2 1, NormalFrames 2 1) where
  toFun w := frameOfPair (straightPairs w.1 (pairOfFrame w.2))
  continuous_toFun := frameOfPair.continuous.comp (continuous_straightPairs.comp
    (continuous_fst.prodMk (pairOfFrame.continuous.comp continuous_snd)))

/-- Straightening keeps the plane. -/
theorem normalPlane_straightFrames (u : I) (L : NormalFrames 2 1) :
    normalPlane 2 1 (straightFrames (u, L)) = normalPlane 2 1 L :=
  (normalPlane_frameOfPair_congr fun x => triPair_dotProduct_eq_zero_iff _ _ _ x).trans
    (congrArg (normalPlane 2 1) (frameOfPair_pairOfFrame L))

/-- Straightening starts at the rows of the rotation. -/
theorem straightFrames_zero (L : NormalFrames 2 1) :
    straightFrames (0, L) = frameOfRotation (rotationOfFrame L) := by
  change frameOfPair _ = frameOfPair (rotationRows (gramRotation (pairOfFrame L)))
  exact congrArg frameOfPair
    (topRows_gramRotation (pairOfFrame L) (det_rotationMatrix_ne_zero _)).symm

/-- Straightening ends at the frame. -/
theorem straightFrames_one (L : NormalFrames 2 1) : straightFrames (1, L) = L :=
  (congrArg frameOfPair (straightPairs_one _)).trans (frameOfPair_pairOfFrame L)

/-- The time at a fraction of the way between two times. -/
def betweenTimes : C(I × I × I, I) where
  toFun w := ⟨(1 - (w.2.2 : ℝ)) * w.1 + (w.2.2 : ℝ) * w.2.1,
    convex_Icc (0 : ℝ) 1 w.1.2 w.2.1.2 (sub_nonneg.2 w.2.2.2.2) w.2.2.2.1 (sub_add_cancel 1 _)⟩
  continuous_toFun := by fun_prop

/-- A path of planes, a frame over its plane at a time, and another time. -/
abbrev LiftData : Type :=
  {w : C(I, Plane 2 1) × NormalFrames 2 1 × I × I // normalPlane 2 1 w.2.1 = w.1 w.2.2.1}

/-- The projection at a fraction of the way from the time of the frame to the other. -/
def liftProjection : C(LiftData × I, Operators 0 2 1) where
  toFun v := (v.1.1.1 (betweenTimes (v.1.1.2.2.1, v.1.1.2.2.2, v.2))).1
  continuous_toFun := continuous_subtype_val.comp (continuous_eval.comp
      (((continuous_fst.comp continuous_subtype_val).comp continuous_fst).prodMk
        (betweenTimes.continuous.comp
          (((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
            continuous_subtype_val))).comp continuous_fst).prodMk
            (((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
              continuous_subtype_val))).comp continuous_fst).prodMk continuous_snd)))))

/-- The projections from the time of the frame to the other time. -/
def liftPath : C(LiftData, IdemPath (Operators 0 2 1)) where
  toFun w := ⟨liftProjection.curry w, fun _ => (w.1.1 _).2.1.isIdempotentElem⟩
  continuous_toFun := liftProjection.curry.continuous.subtype_mk _

/-- **A frame carried along a path of planes** from its time to another. -/
def liftFrame : C(LiftData, NormalFrames 2 1) where
  toFun w := moveFrame (⟨transport (liftPath w) 1, isUnit_transport _ _⟩, w.1.2.1)
  continuous_toFun := moveFrame.continuous.comp
    (((continuous_transport.comp (liftPath.continuous.prodMk continuous_const)).subtype_mk _).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))

/-- A carried frame lies over the plane at its time. -/
theorem normalPlane_liftFrame (w : LiftData) :
    normalPlane 2 1 (liftFrame w) = w.1.1 w.1.2.2.2 := by
  refine normalPlane_moveFrame _ _ _ ?_
  change transport (liftPath w) 1 * (normalPlane 2 1 w.1.2.1).1 = _
  have e0 : betweenTimes (w.1.2.2.1, w.1.2.2.2, 0) = w.1.2.2.1 :=
    Subtype.ext (by simp [betweenTimes])
  have e1 : betweenTimes (w.1.2.2.1, w.1.2.2.2, 1) = w.1.2.2.2 :=
    Subtype.ext (by simp [betweenTimes])
  rw [w.2, ← e0]
  refine (transport_mul (liftPath w) 1).trans ?_
  change (w.1.1 (betweenTimes (w.1.2.2.1, w.1.2.2.2, 1))).1 * _ = _
  rw [e1]

/-- Carried no time, a frame stays. -/
theorem liftFrame_self (w : LiftData) (h : w.1.2.2.1 = w.1.2.2.2) : liftFrame w = w.1.2.1 := by
  have hu : (⟨transport (liftPath w) 1, isUnit_transport _ _⟩ :
      {u : Operators 0 2 1 // IsUnit u}) = ⟨1, isUnit_one⟩ := by
    refine Subtype.ext (transport_of_const _ (fun t => ?_) _)
    change (w.1.1 (betweenTimes _)).1 = (w.1.1 (betweenTimes _)).1
    refine congrArg (fun s => (w.1.1 s).1) (Subtype.ext ?_)
    simp only [betweenTimes, ContinuousMap.coe_mk, h, Set.Icc.coe_zero]
    ring
  change moveFrame (_, _) = _
  rw [hu, moveFrame_one]

/-- The lift of a path of planes with a frame over its end. -/
def liftData : C(PathSpace (normalPlane 2 1) × I, LiftData) where
  toFun w := ⟨(w.1.1.2, straightFrames (0, w.1.1.1), 1, w.2),
    (normalPlane_straightFrames 0 _).trans w.1.2.symm⟩
  continuous_toFun := (((continuous_snd.comp continuous_subtype_val).comp continuous_fst).prodMk
    ((straightFrames.continuous.comp (continuous_const.prodMk
      ((continuous_fst.comp continuous_subtype_val).comp continuous_fst))).prodMk
        (continuous_const.prodMk continuous_snd))).subtype_mk _

/-- The matrices of the lift. -/
def liftMatrices : C(PathSpace (normalPlane 2 1), C(I, Matrix (Fin 3) (Fin 3) ℝ)) :=
  ContinuousMap.curry ⟨fun w => crossMatrix (pairOfFrame (liftFrame (liftData w))),
    continuous_crossMatrix.comp (pairOfFrame.continuous.comp
      (liftFrame.continuous.comp liftData.continuous))⟩

/-- **The path of frames over a path of planes.** -/
def ofPathLabel : C(PathSpace (normalPlane 2 1), FrameTrack) where
  toFun z := ⟨(liftMatrices z, rotationOfFrame z.1.1), fun _ => det_crossMatrix_pos _, by
    change crossMatrix (pairOfFrame (liftFrame (liftData (z, 1)))) = _
    rw [liftFrame_self _ rfl]
    change crossMatrix (pairOfFrame (straightFrames (0, z.1.1))) = _
    rw [show straightFrames (0, z.1.1) = frameOfPair (straightPairs 0 (pairOfFrame z.1.1)) from rfl,
      pairOfFrame_frameOfPair]
    rfl⟩
  continuous_toFun := (liftMatrices.continuous.prodMk (rotationOfFrame.continuous.comp
    (continuous_fst.comp continuous_subtype_val))).subtype_mk _

/-- The planes of the lift are the path. -/
theorem pathPlanes_ofPathLabel (z : PathSpace (normalPlane 2 1)) :
    pathPlanes (ofPathLabel z) = z.1.2 := by
  refine ContinuousMap.ext fun t => ?_
  change normalPlane 2 1 (frameOfPair (timePair (ofPathLabel z, t))) = _
  rw [show timePair (ofPathLabel z, t) = pairOfFrame (liftFrame (liftData (z, t))) from
    topRows_crossMatrix _, frameOfPair_pairOfFrame, normalPlane_liftFrame]
  rfl

/-- The path of matrices with the third row moved to the cross product. -/
def crossedMatrix (w : (I × FrameTrack) × I) : Matrix (Fin 3) (Fin 3) ℝ :=
  (w.1.2.1.1 w.2).updateRow 2 ((1 - (w.1.1 : ℝ)) • w.1.2.1.1 w.2 2 +
    (w.1.1 : ℝ) • crossMatrix (timePair (w.1.2, w.2)) 2)

/-- The crossed path has positive determinants. -/
theorem det_crossedMatrix_pos (w : (I × FrameTrack) × I) : 0 < (crossedMatrix w).det := by
  rw [crossedMatrix, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
    Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  have e : (w.1.2.1.1 w.2).updateRow 2 (crossMatrix (timePair (w.1.2, w.2)) 2) =
      crossMatrix (timePair (w.1.2, w.2)) := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  have h1 := w.1.2.2.1 w.2
  have h2 := det_crossMatrix_pos (timePair (w.1.2, w.2))
  rcases w.1.1.2.1.eq_or_lt with h | h
  · rw [← h]
    simpa using h1
  · nlinarith [w.1.1.2.2, mul_nonneg (sub_nonneg.2 w.1.1.2.2) h1.le, mul_pos h h2]

/-- The crossed matrices depend continuously on their data. -/
theorem continuous_crossedMatrix : Continuous crossedMatrix := by
  have hG : Continuous fun w : (I × FrameTrack) × I => w.1.2.1.1 w.2 :=
    continuous_eval.comp (((continuous_fst.comp continuous_subtype_val).comp
      (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
  have hC : Continuous fun w : (I × FrameTrack) × I => crossMatrix (timePair (w.1.2, w.2)) :=
    continuous_crossMatrix.comp (timePair.continuous.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hu : Continuous fun w : (I × FrameTrack) × I => (w.1.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  exact hG.matrix_updateRow 2 (((continuous_const.sub hu).smul ((continuous_apply 2).comp hG)).add
    (hu.smul ((continuous_apply 2).comp hC)))

/-- The crossed matrices, continuously. -/
def crossedMap : C((I × FrameTrack) × I, Matrix (Fin 3) (Fin 3) ℝ) :=
  ⟨crossedMatrix, continuous_crossedMatrix⟩

/-- The third row moved to the cross product of the other two. -/
def crossing : C(I × FrameTrack, FrameTrack) where
  toFun w := ⟨(crossedMap.curry w, w.2.1.2),
    fun _ => det_crossedMatrix_pos _, by
      change crossedMatrix (w, 1) = _
      have e : crossMatrix (timePair (w.2, 1)) = rotationMatrix w.2.1.2 := by
        rw [timePair_one]
        exact crossMatrix_topRows_rotationMatrix w.2.1.2 (det_rotationMatrix_ne_zero _)
      rw [crossedMatrix, e, w.2.2.2, ← add_smul, sub_add_cancel, one_smul,
        Matrix.updateRow_eq_self]⟩
  continuous_toFun := (crossedMap.curry.continuous.prodMk
    (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- The crossing keeps the rows. -/
theorem timePair_crossing (w : I × FrameTrack) (t : I) :
    timePair (crossing w, t) = timePair (w.2, t) :=
  Subtype.ext (funext fun i => Matrix.updateRow_ne (Fin.ne_of_lt i.castSucc_lt_last))

/-- The crossing keeps the planes. -/
theorem framePlane_crossing (u : I) (z : FrameTrack) :
    framePlane (crossing (u, z)) = framePlane z :=
  congrArg (fun v => normalPlane 2 1 (frameOfPair v)) (timePair_crossing (u, z) 0)

/-- The time that runs from a time to the end. -/
def endTime (u t : I) : I :=
  betweenTimes (t, 1, u)

/-- The data of the frames carried back from a time between. -/
def slideData : C((I × FrameTrack) × I, LiftData) where
  toFun w := ⟨(pathPlanes w.1.2, frameOfPair (timePair (w.1.2, endTime w.1.1 w.2)),
    endTime w.1.1 w.2, w.2), rfl⟩
  continuous_toFun := by
    have ht : Continuous fun w : (I × FrameTrack) × I => endTime w.1.1 w.2 :=
      betweenTimes.continuous.comp (continuous_snd.prodMk (continuous_const.prodMk
        (continuous_fst.comp continuous_fst)))
    exact ((pathPlanes.continuous.comp (continuous_snd.comp continuous_fst)).prodMk
      ((frameOfPair.continuous.comp (timePair.continuous.comp
        ((continuous_snd.comp continuous_fst).prodMk ht))).prodMk
          (ht.prodMk continuous_snd))).subtype_mk _

/-- The matrices of the rows carried back along the planes. -/
def slideMatrices : C((I × FrameTrack) × I, Matrix (Fin 3) (Fin 3) ℝ) where
  toFun w := crossMatrix (pairOfFrame (liftFrame (slideData w)))
  continuous_toFun := continuous_crossMatrix.comp (pairOfFrame.continuous.comp
    (liftFrame.continuous.comp slideData.continuous))

/-- Carried from the end, the last rows are those of the rotation. -/
theorem slideMatrices_one (w : I × FrameTrack) :
    slideMatrices (w, 1) = rotationMatrix w.2.1.2 := by
  have h : endTime w.1 1 = 1 := Subtype.ext (by simp [endTime, betweenTimes])
  change crossMatrix (pairOfFrame (liftFrame (slideData (w, 1)))) = _
  rw [liftFrame_self (slideData (w, 1)) h]
  change crossMatrix (pairOfFrame (frameOfPair (timePair (w.2, endTime w.1 1)))) = _
  rw [h, pairOfFrame_frameOfPair, timePair_one]
  exact crossMatrix_topRows_rotationMatrix w.2.1.2 (det_rotationMatrix_ne_zero _)

/-- The rows carried back along the planes. -/
def sliding : C(I × FrameTrack, FrameTrack) where
  toFun w := ⟨(slideMatrices.curry w, w.2.1.2), fun _ => det_crossMatrix_pos _, slideMatrices_one w⟩
  continuous_toFun := (slideMatrices.curry.continuous.prodMk
    (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- The rows of the slid path. -/
theorem timePair_sliding (w : I × FrameTrack) (t : I) :
    timePair (sliding w, t) = pairOfFrame (liftFrame (slideData (w, t))) :=
  Subtype.ext (funext fun i => crossMatrix_castSucc _ i)

/-- The planes of the slid path are those of the path. -/
theorem normalPlane_liftFrame_slideData (u : I) (z : FrameTrack) (t : I) :
    normalPlane 2 1 (liftFrame (slideData ((u, z), t))) = pathPlanes z t :=
  normalPlane_liftFrame _

/-- Sliding keeps the starting plane. -/
theorem framePlane_sliding (u : I) (z : FrameTrack) :
    framePlane (sliding (u, z)) = framePlane z := by
  rw [← pathPlanes_apply_zero z, ← normalPlane_liftFrame_slideData u z 0]
  refine congrArg (normalPlane 2 1) ((congrArg frameOfPair (timePair_sliding (u, z) 0)).trans ?_)
  exact frameOfPair_pairOfFrame _

/-- Paths of frames with the same matrices and rotation are equal. -/
theorem framePath_ext {y z : FrameTrack} (h : ∀ t, y.1.1 t = z.1.1 t) (h' : y.1.2 = z.1.2) :
    y = z :=
  Subtype.ext (Prod.ext (ContinuousMap.ext h) h')

/-- The matrices of the slid path. -/
theorem sliding_apply (w : I × FrameTrack) (t : I) :
    (sliding w).1.1 t = slideMatrices (w, t) ∧ (sliding w).1.2 = w.2.1.2 :=
  ⟨rfl, rfl⟩

/-- The matrices of the crossed path. -/
theorem crossing_apply (w : I × FrameTrack) (t : I) :
    (crossing w).1.1 t = crossedMatrix (w, t) ∧ (crossing w).1.2 = w.2.1.2 :=
  ⟨rfl, rfl⟩

/-- Data for carrying with the same entries are equal. -/
theorem liftData_ext {v w : LiftData} (h₁ : v.1.1 = w.1.1) (h₂ : v.1.2.1 = w.1.2.1)
    (h₃ : v.1.2.2.1 = w.1.2.2.1) (h₄ : v.1.2.2.2 = w.1.2.2.2) : v = w :=
  Subtype.ext (Prod.ext h₁ (Prod.ext h₂ (Prod.ext h₃ h₄)))

/-- The parts of the label of a path. -/
theorem toPathLabel_val (z : FrameTrack) :
    (toPathLabel z).1 = (frameOfRotation (frameRot z), pathPlanes z) :=
  rfl

/-- The data of a lift. -/
theorem liftData_val (x : PathSpace (normalPlane 2 1)) (t : I) :
    (liftData (x, t)).1 = (x.1.2, straightFrames (0, x.1.1), 1, t) :=
  rfl

/-- The data of a slide. -/
theorem slideData_val (u : I) (z : FrameTrack) (t : I) :
    (slideData ((u, z), t)).1 =
      (pathPlanes z, frameOfPair (timePair (z, endTime u t)), endTime u t, t) :=
  rfl

/-- At time one the rows are those carried from the rotation. -/
theorem slideData_one (z : FrameTrack) (t : I) :
    slideData ((1, z), t) = liftData (toPathLabel z, t) := by
  have h : endTime 1 t = 1 := Subtype.ext (by simp [endTime, betweenTimes])
  refine Subtype.ext ?_
  rw [slideData_val, liftData_val, toPathLabel_val, h, frameOfPair_timePair_one,
    straightFrames_zero, rotationOfFrame_frameOfRotation]

/-- At time one the path is the lift of its planes. -/
theorem sliding_one (z : FrameTrack) : sliding (1, z) = ofPathLabel (toPathLabel z) :=
  framePath_ext
    (fun t => congrArg (fun w => crossMatrix (pairOfFrame (liftFrame w))) (slideData_one z t))
    ((sliding_apply (1, z) 0).2.trans (rotationOfFrame_frameOfRotation (frameRot z)).symm)

/-- At time zero nothing is carried. -/
theorem slideMatrices_zero (z : FrameTrack) (t : I) :
    slideMatrices ((0, z), t) = crossMatrix (timePair (z, t)) := by
  have h : endTime 0 t = t := Subtype.ext (by simp [endTime, betweenTimes])
  change crossMatrix (pairOfFrame (liftFrame (slideData ((0, z), t)))) = _
  rw [liftFrame_self (slideData ((0, z), t)) h]
  change crossMatrix (pairOfFrame (frameOfPair (timePair (z, endTime 0 t)))) = _
  rw [pairOfFrame_frameOfPair, h]

/-- At time zero the third rows are the cross products. -/
theorem sliding_zero (z : FrameTrack) : sliding (0, z) = crossing (1, z) := by
  refine framePath_ext (fun t => ?_) ((sliding_apply _ 0).2.trans (crossing_apply _ 0).2.symm)
  rw [(sliding_apply _ t).1, (crossing_apply _ t).1, slideMatrices_zero, crossedMatrix,
    Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
  funext i
  fin_cases i <;> rfl

/-- At time zero nothing is crossed. -/
theorem crossing_zero (z : FrameTrack) : crossing (0, z) = z := by
  refine framePath_ext (fun t => ?_) (crossing_apply _ 0).2
  rw [(crossing_apply _ t).1, crossedMatrix, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul,
    add_zero, Matrix.updateRow_eq_self]

/-- The label of a path starts at its starting plane. -/
theorem pathStart_toPathLabel (z : FrameTrack) :
    pathStart (normalPlane 2 1) (toPathLabel z) = framePlane z :=
  rfl

/-- The label of a path ends at the rows of its rotation. -/
theorem pathEnd_toPathLabel (z : FrameTrack) :
    pathEnd (normalPlane 2 1) (toPathLabel z) = frameOfRotation (frameRot z) :=
  rfl

/-- Labelled tangles with paths of frames and a simplex of rotations, to those with labels at the
ends of paths of planes. -/
def toPathLabels : (endLabelled framePlane frameRot).toDiagram ⟶
    (endLabelled (pathStart (normalPlane 2 1)) (pathEnd (normalPlane 2 1))).toDiagram :=
  endLabelledMap toPathLabel pathStart_toPathLabel frameOfRotation pathEnd_toPathLabel

/-- Crossing keeps the rotation. -/
theorem frameRot_crossing (u : I) (z : FrameTrack) : frameRot (crossing (u, z)) = frameRot z :=
  (crossing_apply (u, z) 0).2

/-- Sliding keeps the rotation. -/
theorem frameRot_sliding (u : I) (z : FrameTrack) : frameRot (sliding (u, z)) = frameRot z :=
  (sliding_apply (u, z) 0).2

/-- The crossing of the paths. -/
def crossed : C(FrameTrack, FrameTrack) :=
  crossing.comp ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩

/-- The starting planes of lifts are those of the paths. -/
theorem framePlane_ofPathLabel (x : PathSpace (normalPlane 2 1)) :
    framePlane (ofPathLabel x) = pathStart (normalPlane 2 1) x := by
  rw [← pathPlanes_apply_zero, pathPlanes_ofPathLabel]
  rfl

/-- The rotations of lifts. -/
theorem frameRot_ofPathLabel (x : PathSpace (normalPlane 2 1)) :
    frameRot (ofPathLabel x) = rotationOfFrame (pathEnd (normalPlane 2 1) x) :=
  rfl

/-- The lift of the planes of a path of frames starts where the path does. -/
theorem framePlane_lift_toPathLabel (z : FrameTrack) :
    framePlane (ofPathLabel (toPathLabel z)) = framePlane z :=
  (framePlane_ofPathLabel _).trans (pathPlanes_apply_zero z)

/-- The lift of the planes of a path of frames ends at its rotation. -/
theorem frameRot_lift_toPathLabel (z : FrameTrack) :
    frameRot (ofPathLabel (toPathLabel z)) =
      rotationOfFrame (frameOfRotation (frameRot z)) :=
  rfl

/-- Lifting the planes of paths of frames is homotopic to the identity. -/
theorem mk_lift_toPathLabel (d : (Fin (2 + 1) → SimplexCategory)ᵒᵖ) :
    HigherCat.HomotopyClass.mk ((endLabelledMap (ofPathLabel.comp toPathLabel)
        framePlane_lift_toPathLabel (rotationOfFrame.comp frameOfRotation)
        frameRot_lift_toPathLabel).app d) =
      HigherCat.HomotopyClass.mk (𝟙 ((endLabelled framePlane frameRot).toDiagram.obj d)) := by
  have h₀ := mk_endLabelledMap_app_eq (e := frameRot) (e' := frameRot) crossing framePlane_crossing
      .snd
    frameRot_crossing (f₀ := .id FrameTrack) (f₁ := crossed) (g₀ := .id _) (g₁ := .id _)
    (fun _ => rfl)
    (framePlane_crossing 1) (fun _ => rfl) (frameRot_crossing 1) crossing_zero (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) d
  have h₁ := mk_endLabelledMap_app_eq (e := frameRot) (e' := frameRot) sliding framePlane_sliding
      .snd
    frameRot_sliding (f₀ := crossed) (f₁ := ofPathLabel.comp toPathLabel) (g₀ := .id _)
    (g₁ := rotationOfFrame.comp frameOfRotation) (framePlane_crossing 1)
    framePlane_lift_toPathLabel (frameRot_crossing 1) frameRot_lift_toPathLabel sliding_zero
    sliding_one (fun _ => rfl) (fun r => (rotationOfFrame_frameOfRotation r).symm) d
  rw [← NatTrans.id_app, ← endLabelledMap_id]
  exact (h₀.trans h₁).symm

/-- The straightened labels. -/
def straightLabels : C(I × PathSpace (normalPlane 2 1), PathSpace (normalPlane 2 1)) where
  toFun w := ⟨(straightFrames (w.1, w.2.1.1), w.2.1.2),
    w.2.2.trans (normalPlane_straightFrames w.1 _).symm⟩
  continuous_toFun := ((straightFrames.continuous.comp (continuous_fst.prodMk (continuous_fst.comp
    (continuous_subtype_val.comp continuous_snd)))).prodMk (continuous_snd.comp
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- Straightening moves the start of no label. -/
theorem pathStart_straightLabels (u : I) (x : PathSpace (normalPlane 2 1)) :
    pathStart (normalPlane 2 1) (straightLabels (u, x)) = pathStart (normalPlane 2 1) x :=
  rfl

/-- Straightening moves the ends by straightening. -/
theorem pathEnd_straightLabels (u : I) (x : PathSpace (normalPlane 2 1)) :
    pathEnd (normalPlane 2 1) (straightLabels (u, x)) =
      straightFrames (u, pathEnd (normalPlane 2 1) x) :=
  rfl

/-- The label of a lift starts where the label does. -/
theorem pathStart_toPathLabel_lift (x : PathSpace (normalPlane 2 1)) :
    pathStart (normalPlane 2 1) (toPathLabel (ofPathLabel x)) = pathStart (normalPlane 2 1) x :=
  congrArg (fun γ => γ 0) (pathPlanes_ofPathLabel x)

/-- The label of a lift ends at the rows of the rotation of the end. -/
theorem pathEnd_toPathLabel_lift (x : PathSpace (normalPlane 2 1)) :
    pathEnd (normalPlane 2 1) (toPathLabel (ofPathLabel x)) =
      frameOfRotation (rotationOfFrame (pathEnd (normalPlane 2 1) x)) :=
  rfl

/-- At time zero the straightened label is that of the lift. -/
theorem straightLabels_zero (x : PathSpace (normalPlane 2 1)) :
    straightLabels (0, x) = toPathLabel (ofPathLabel x) :=
  Subtype.ext (Prod.ext (straightFrames_zero x.1.1) (pathPlanes_ofPathLabel x).symm)

/-- At time one nothing is straightened. -/
theorem straightLabels_one (x : PathSpace (normalPlane 2 1)) : straightLabels (1, x) = x :=
  Subtype.ext (Prod.ext (straightFrames_one x.1.1) rfl)

/-- The label of a lift is homotopic to the label. -/
theorem mk_toPathLabel_lift (d : (Fin (2 + 1) → SimplexCategory)ᵒᵖ) :
    HigherCat.HomotopyClass.mk ((endLabelledMap (toPathLabel.comp ofPathLabel)
        pathStart_toPathLabel_lift (frameOfRotation.comp rotationOfFrame)
        pathEnd_toPathLabel_lift).app d) =
      HigherCat.HomotopyClass.mk (𝟙 ((endLabelled (pathStart (normalPlane 2 1))
        (pathEnd (normalPlane 2 1))).toDiagram.obj d)) := by
  have h := mk_endLabelledMap_app_eq straightLabels pathStart_straightLabels straightFrames
    pathEnd_straightLabels (f₀ := toPathLabel.comp ofPathLabel) (f₁ := .id _)
    (g₀ := frameOfRotation.comp rotationOfFrame) (g₁ := .id _) pathStart_toPathLabel_lift
    (fun _ => rfl) pathEnd_toPathLabel_lift (fun _ => rfl) straightLabels_zero straightLabels_one
    straightFrames_zero straightFrames_one d
  rw [← NatTrans.id_app, ← endLabelledMap_id]
  exact h

/-- **Paths of frames to rotations are labels at the ends of paths of planes**, up to weak
equivalence. -/
theorem isWeakEquivalence_toPathLabels (d : (Fin (2 + 1) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (toPathLabels.app d) :=
  isWeakEquivalence_endLabelledMap_app toPathLabel pathStart_toPathLabel frameOfRotation
    pathEnd_toPathLabel ofPathLabel framePlane_ofPathLabel rotationOfFrame frameRot_ofPathLabel d
    (mk_lift_toPathLabel d) (mk_toPathLabel_lift d)

end HigherFusion

end
