import Canon.HigherFusion.Ribbon.Proofs.BeadCrossing
import Canon.HigherFusion.Ribbon.Proofs.BeadHeights
import Canon.HigherFusion.Ribbon.Proofs.BeadTang
import Canon.HigherFusion.Ribbon.Proofs.OneFramedPoint

/-!
# The labels of framed tangles with beads

A framed tangle with beads is a tangle labelled by a path of frames that ends at one, a colour and
a height.  The planes along the path form a path that ends at the base plane, and the cross product
of the rows at the start is upward for it.

## Main definitions

* `HigherFusion.beadFramePlane`: the labels by frames, colours and heights.
* `HigherFusion.beadFramePlanes`: the labels by planes, colours and heights of these.
* `HigherFusion.BeadLabelled.beadLabel`: the labels of a tangle with beads.

## Main results

* `HigherFusion.isUpwardVector_frameUpward`: the cross product of the first rows is upward.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle Set Filter
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex PathSpace pathStart points)
open scoped Topology Matrix unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace HigherFusion

/-- Rows kill their cross product. -/
theorem apply_rowCross_self (R : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ) : R (rowCross R) = 0 := by
  have key : ∀ v i, R v i = (fun j => R (Pi.single j 1) i) ⬝ᵥ v := fun v i => by
    have h := congrFun (congrFun (congrArg DFunLike.coe (planeRows_frameMatrix R 0).symm) v) i
    rw [planeRows_apply, Matrix.mulVec] at h
    rw [h]
    congr 1
    funext j
    rw [frameMatrix, setPlaneRows_castSucc]
  funext i
  rw [key]
  fin_cases i
  · exact dot_self_cross _ _
  · exact dot_cross_self _ _

/-- The cross product of the rows at a time of a path of frames, as a vector of space. -/
def frameUpward (z : FrameTrack) (t : I) : TangleSpace 2 1 :=
  spaceVector (rowCross (normalOfFrame (frameOfPair (timePair (z, t))).1))

/-- **The cross product of the first rows is upward.** -/
theorem isUpwardVector_frameUpward (z : OneFramePath) :
    Bead.IsUpwardVector (pathPlanes z.1) (frameUpward z.1 0) := by
  have hc : Continuous fun t : I => frameUpward z.1 t := by
    refine spaceVector.continuous.comp (continuous_rowCross.comp ?_)
    exact continuous_const.clm_comp ((continuous_subtype_val.comp (frameOfPair.continuous.comp
      (timePair.continuous.comp (continuous_const.prodMk continuous_id)))).clm_comp
        continuous_const)
  refine ⟨⟨_, hc⟩, fun t => ⟨fun h => ?_, ?_⟩, rfl, ?_⟩
  · set L := frameOfPair (timePair (z.1, t))
    have hs : Function.Surjective (normalOfFrame L.1) := fun w => by
      obtain ⟨v, hv⟩ := surjective_frame L ((EuclideanSpace.equiv (Fin 2) ℝ).symm w)
      refine ⟨spaceCoords v, ?_⟩
      change EuclideanSpace.equiv (Fin 2) ℝ (L.1 (spaceVector (spaceCoords v))) = w
      rw [spaceVector_spaceCoords, hv, ContinuousLinearEquiv.apply_symm_apply]
    have h0 : rowCross (normalOfFrame L.1) = 0 := by
      rw [← spaceCoords_spaceVector (rowCross (normalOfFrame L.1))]
      exact (congrArg spaceCoords h).trans (map_zero _)
    simpa [h0] using rowCross_dotProduct_self_pos hs
  · set L := frameOfPair (timePair (z.1, t))
    have hk : (frameUpward z.1 t) ∈ L.1.ker := by
      refine LinearMap.mem_ker.2 ((EuclideanSpace.equiv (Fin 2) ℝ).injective ?_)
      rw [map_zero]
      exact apply_rowCross_self (normalOfFrame L.1)
    rw [← ker_normalPlane L] at hk
    exact LinearMap.mem_ker.1 hk
  · change frameUpward z.1 1 = _
    rw [frameUpward, frameOfPair_timePair_one, z.2]
    change spaceVector (rowCross (normalOfFrame (frameOfNormal
      (planeRows (crossMatrix (rotationRows 1)))))) = _
    rw [normalOfFrame_frameOfNormal]
    have hr : ∀ (i : Fin 2) (j : Fin 3), planeRows (crossMatrix (rotationRows 1))
        (Pi.single j 1) i = (Pi.single i.castSucc 1 : Fin 3 → ℝ) j := fun i j => by
      rw [planeRows_apply, Matrix.mulVec_single_one]
      change crossMatrix (rotationRows 1) i.castSucc j = _
      rw [crossMatrix_castSucc]
      change (1 : Matrix (Fin 3) (Fin 3) ℝ) i.castSucc j = _
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    have he : rowCross (planeRows (crossMatrix (rotationRows 1))) = Pi.single 2 1 := by
      ext i
      simp only [rowCross, hr]
      fin_cases i <;> simp [cross_apply]
    rw [he]
    ext (i | i)
    · exact i.elim0
    · change (Pi.single 2 1 : Fin 3 → ℝ) i = Bead.verticalVector (Sum.inr i)
      simp [Bead.verticalVector, Pi.single_apply]

variable {S : Type} [TopologicalSpace S]

/-- The labels by a path of frames ending at one, a colour and a height. -/
abbrev BeadFrame (S : Type) : Type :=
  OneFramePath × (S × ℝ)

variable (S) in
/-- The starting plane of such a label. -/
def beadFramePlane : C(BeadFrame S, Plane 2 1) :=
  onePlane.comp ⟨Prod.fst, continuous_fst⟩

variable (S) in
/-- The path of planes, the colour and the height of a label. -/
def beadFramePlanes : C(BeadFrame S, PathSpace (Bead.beadPlane S)) where
  toFun z := ⟨(z.2, pathPlanes z.1.1), pathPlanes_one_eq z.1⟩
  continuous_toFun := (continuous_snd.prodMk (pathPlanes.continuous.comp
    (continuous_subtype_val.comp continuous_fst))).subtype_mk _

/-- These labels start at the same planes. -/
theorem pathStart_beadFramePlanes (z : BeadFrame S) :
    pathStart (Bead.beadPlane S) (beadFramePlanes S z) = beadFramePlane S z :=
  pathPlanes_apply_zero z.1.1

namespace BeadLabelled

variable {c : ℕ} {k : Fin 3 → ℕ} {l : ℕ} (a : BeadLabelled S c k l)

omit [TopologicalSpace S] in
/-- A point of the tangle has a colour. -/
theorem isSome_colour (q : points a.tangle.M) : (a.colour (fibreSpacePoint q.1)).isSome :=
  (a.isBead.isSome_iff _).2 (a.fibreSpacePoint_mem q)

/-- The colour and height of a point of the tangle. -/
def colourHeight : C(points a.tangle.M, S × ℝ) where
  toFun q := ((a.colour (fibreSpacePoint q.1)).get (a.isSome_colour q),
    a.height (fibreSpacePoint q.1))
  continuous_toFun := by
    have hp : Continuous fun q : points a.tangle.M => fibreSpacePoint q.1 :=
      continuous_fibreSpacePoint.comp continuous_subtype_val
    refine Continuous.prodMk ?_ ?_
    · refine continuous_iff_continuousAt.2 fun q => ?_
      refine (continuousAt_const
        (y := (a.colour (fibreSpacePoint q.1)).get (a.isSome_colour q))).congr ?_
      filter_upwards [(tendsto_nhdsWithin_iff.2 ⟨hp.continuousAt, Eventually.of_forall
        a.fibreSpacePoint_mem⟩).eventually
          (a.isBead.colour_eventually _ (a.fibreSpacePoint_mem q))] with q' hq'
      simp only [hq']
    · obtain ⟨O, H, hO, hMO, hH, he, -⟩ := a.isBead.exists_smooth
      refine Continuous.congr (f := fun q : points a.tangle.M => H (fibreSpacePoint q.1)) ?_
        fun q => he (a.fibreSpacePoint_mem q)
      have hc : ContinuousOn H O := (hH.continuousOn.comp
        (Ribbon.continuous_spaceCoord l).continuousOn fun x hx => by
          simpa [spaceRetract, retractToSimplex_val] using hx).congr
        fun x _ => by simp [spaceRetract, retractToSimplex_val]
      exact hc.comp_continuous hp fun q => hMO (a.fibreSpacePoint_mem q)

/-- **The labels of a tangle with beads**: its paths of frames, colours and heights. -/
def beadLabel : LabelledSimplex (r := 0) (e := 2) (n := 1) (beadFramePlane S) k l where
  toPBordSimplex := a.tangle.toPBordSimplex
  isSubmanifold := a.tangle.isSubmanifold
  label := ((a.toFramedLabelled.oneLabel a.rot_eq).label).prodMk a.colourHeight
  toSubmodule_label := (a.toFramedLabelled.oneLabel a.rot_eq).toSubmodule_label

/-- At a point the upward vector of the label is the cross product of the trivialisation. -/
theorem frameUpward_beadLabel (q : points a.tangle.M) :
    frameUpward (a.beadLabel.label q).1.1 0 =
      spaceVector (rowCross (normalAt a.tangle (fibreSpacePoint q.1))) := by
  change spaceVector (rowCross (normalOfFrame (startFrame (a.framesPoint q)).1)) = _
  rw [a.startFrame_framesPoint q, normalAt_of_mem _ (a.fibreSpacePoint_mem q)]
  congr 4
  refine a.tangle.label_congr ?_
  show q.1 = fibrePoint ((0, fibreSpacePoint q.1) : Total 0 3 l)
  rw [← totalPoint_eq, fibrePoint_totalPoint]

end BeadLabelled

end HigherFusion

end
