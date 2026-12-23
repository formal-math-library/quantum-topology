/-
The circles of the states of the two composites of a first move.
-/
import Canon.Bridge.Proofs.BarNatan.CompositePlaces
import Canon.Bridge.Proofs.BarNatan.KinkLocal
import Canon.Bridge.Proofs.BarNatan.KinkRelations
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.RelabelledMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.Identification

/-!
# The circles at a first move

In a state of the composite with the curl whose smoothing of the curl cuts its loop off, the
circles are the images of those of the composite with the strand and the loop.

## Main definitions and results

* `BarNatan.OrientedPlanarArcCode.KinkAgree`: matching states of the two composites;
* `BarNatan.OrientedPlanarArcCode.closedCircleOf_kinkImage`: the circles at the places;
* `BarNatan.OrientedPlanarArcCode.kinkCircle`: the map of the circles.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace BarNatan.OrientedPlanarArcCode

open ArcDiagram
open Canon.LinkHomology (MarkedPoint SameThrough markedCircle)
open Canon.UnorientedVirtualTangleDiagram (closedCircleOf closedCircleOf_surjective stateSmoothing)
open Canon.LinkHomology (closedCircleOf_eq_iff_markedCircle)
open OrientedTangleDiagram (kink strand)

/-- Points that lie on one edge have one circle in every state. -/
theorem closedCircleOf_eq_of_sameThrough {E : Canon.LinkDiagram}
    (hE : (Canon.VirtualTangleDiagram.ofLinkDiagram E).IsPlanar) (B : Finset (Fin E.numCrossings))
    {p q : MarkedPoint E.toUnorientedDiagram} (h : SameThrough E.toUnorientedDiagram ∅ p q) :
    closedCircleOf hE B p = closedCircleOf hE B q := by
  refine (closedCircleOf_eq_iff_markedCircle hE _ _).2 ?_
  rcases h with rfl | ⟨x, y, rfl, rfl, h⟩
  · rfl
  refine (Canon.LinkHomology.markedCircle_inl_eq_iff B).2 ?_
  induction h with
  | rel x y h =>
    rcases h with rfl | rfl
    · exact .rel _ _ (.inl rfl)
    · simp [Canon.UnorientedDiagram.passThrough]
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

theorem crossingsIn_empty {d : ℕ} {ss : Fin d → List Bool}
    (D : OrientedPlanarArcCode (Fin d) ss []) (T : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ}
    (J : D.PieceRegion T → Fin m) (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T)
    (hJ : D.IsRegionGluing T J) : D.crossingsIn T J ν hJ ∅ = ∅ :=
  Finset.filter_eq_empty_iff.2 fun _ _ h => Finset.notMem_empty _ h

theorem passSeam_empty {d : ℕ} {ss : Fin d → List Bool} (T : ∀ i, OrientedTangleDiagram (ss i))
    (u : Place T) : passSeam T ∅ u = substSeam u := by
  rcases u with (q | ⟨i, p⟩) | ⟨i, (p | ⟨c, p⟩)⟩ <;> simp [passSeam] <;>
    rfl

variable {d : ℕ} {ss : Fin d → List Bool} {b a : Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (strand a) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (strand a) T))) ≃
    D.SeamLoop (withActive (strand a) T))
  (hJ : D.IsRegionGluing (withActive (strand a) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (kink b a) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (kink b a) T))) ≃
    D.SeamLoop (withActive (kink b a) T))
  (hJ' : D.IsRegionGluing (withActive (kink b a) T) J')

/-- The states agree outside the hole and the curl is smoothed with its loop cut off. -/
def KinkAgree (s : (D.composite (withActive (strand a) T) J ν hJ).State) (t : (D.composite
    (withActive (kink b a) T) J' ν' hJ').State) : Prop :=
  (∀ k, t (D.keptKinkCrossing T J ν hJ J' ν' hJ' k) = s k) ∧ t (D.kinkCrossing T J' ν' hJ') = b

variable (hX : (D.composite (withActive (strand a) T) J ν hJ).linkTangle.IsPlanar)
  (hY : (D.composite (withActive (kink b a) T) J' ν' hJ').linkTangle.IsPlanar)

theorem isPlanar_kinkCode
    (h : (Canon.VirtualTangleDiagram.ofLinkDiagram (D.composite (withActive (kink b a) T) J' ν'
        hJ').linkCode).IsPlanar) :
    (Canon.VirtualTangleDiagram.ofLinkDiagram (D.kinkCode T J ν hJ J' ν' hJ')).IsPlanar := by
  have hiso : (D.composite (withActive (kink b a) T) J' ν' hJ').linkCode.toUnorientedDiagram.IsIso
      (D.kinkCode T J ν hJ J' ν' hJ').toUnorientedDiagram :=
    ⟨rfl, (D.kinkOrder T J ν hJ J' ν' hJ').symm, fun _ => false, fun x => by
      simp only [Bool.false_eq_true, if_false, add_zero]
      exact (Canon.LinkDiagram.renumber_edge _ x).symm⟩
  refine (Canon.UnorientedVirtualTangleDiagram.isPlanar_toUnorientedDiagram
    (C := (Canon.VirtualTangleDiagram.ofLinkDiagram
      (D.kinkCode T J ν hJ J' ν' hJ')).toUnorientedVirtualTangleDiagram)).1 ?_
  exact hiso.isPlanar_iff.1 ((Canon.UnorientedVirtualTangleDiagram.isPlanar_toUnorientedDiagram
    (C := (Canon.VirtualTangleDiagram.ofLinkDiagram
      (D.composite (withActive (kink b a) T) J' ν'
          hJ').linkCode).toUnorientedVirtualTangleDiagram)).2 h)

variable {s : (D.composite (withActive (strand a) T) J ν hJ).State}
  {t : (D.composite (withActive (kink b a) T) J' ν' hJ').State}
  (h : D.KinkAgree T J ν hJ J' ν' hJ' s t)
include h

theorem pieceState_succ_eq_of_kinkAgree (j : Fin d) :
    pieceState (withActive (strand a) T) s j.succ =
      pieceState (withActive (kink b a) T) t j.succ := by
  funext c
  have hk := h.1 (finSigmaFinEquiv ⟨j.succ, c⟩)
  unfold keptKinkCrossing at hk
  erw [crossIncl_succ] at hk
  exact hk.symm

theorem pieceState_zero_of_kinkAgree :
    pieceState (withActive (kink b a) T) t 0 = (![b] : Fin 1 → Bool) := by
  funext c
  obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) c 0
  exact h.2

/-- In such a state, places on one edge of the composite with the strand lie on one circle. -/
theorem closedCircleOf_holeIncl_congr {u v : Place (withActive (strand a) T)}
    (huv : SameThrough (D.composite (withActive (strand a) T) J ν hJ).linkCode.toUnorientedDiagram ∅
      (D.placePoint (withActive (strand a) T) J ν hJ u)
      (D.placePoint (withActive (strand a) T) J ν hJ v)) :
    closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
        (D.placePoint (withActive (kink b a) T) J' ν' hJ' (holeIncl (kinkRetraction b a) T u)) =
      closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
        (D.placePoint (withActive (kink b a) T) J' ν' hJ' (holeIncl (kinkRetraction b a) T v)) := by
  rw [← crossingsIn_empty D (withActive (strand a) T) J ν hJ, ← D.placeRel_iff] at huv
  have hcurve : D.OnCurve (withActive (strand a) T) u v := by
    refine (curveSetoid_iff_eqvGen _ _ _ _).2 ?_
    induction huv with
    | rel x y hxy => exact .rel _ _ (hxy.imp id fun e => e.trans (passSeam_empty _ _))
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  rw [← D.loopCircleEquiv_placeLoop (withActive (kink b a) T) J' ν' hJ' t hY,
    ← D.loopCircleEquiv_placeLoop (withActive (kink b a) T) J' ν' hJ' t hY]
  refine congrArg _ (D.placeLoop_holeIncl_congr (kinkRetraction b a) T J' ν' hJ' t ?_ hcurve)
  intro q q' hq
  rw [D.pieceState_zero_of_kinkAgree T J ν hJ J' ν' hJ' h]
  refine (TangleDiagram.smoothing_kink_pair b q).trans ?_
  exact (Sum.inl_injective (hq.symm.trans (TangleDiagram.pair_strand q))).symm

/-- The end `q` of the hole lies on the circle of the strand beside the loop. -/
theorem closedCircleOf_holePlace (q : Fin [a, !a].length) :
    closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
        (D.placePoint (withActive (kink b a) T) J' ν' hJ' (holePlace T (kink b a) q)) =
      closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
        (Sum.inl ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J'
            ν' hJ') 3)) := by
  have h1 : closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
        (D.placePoint (withActive (kink b a) T) J' ν' hJ' (holePlace T (kink b a) (1 : Fin 2))) =
      closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
        (Sum.inl ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J'
            ν' hJ') 3)) := by
    refine closedCircleOf_eq_of_sameThrough hY _
      ((D.sameThrough_placePoint_of_curve (withActive (kink b a) T) J' ν' hJ' ?_ ∅).trans
        (D.sameThrough_placePoint_dart (withActive (kink b a) T) J' ν' hJ' 0 (0 : Fin 1) 3 ∅))
    refine (curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inl ?_))
    exact (show ∀ b a : Bool, (kink b a).arcs.pair (Sum.inl (1 : Fin 2)) =
      Sum.inr ⟨(0 : Fin 1), 3⟩ by decide +kernel) b a ▸ rfl
  rcases (show q = (0 : Fin 2) ∨ q = (1 : Fin 2) from
    (by decide : ∀ q : Fin 2, q = 0 ∨ q = 1) q) with rfl | rfl
  · refine Eq.trans ?_ h1
    exact D.closedCircleOf_holeIncl_congr T J ν hJ J' ν' hJ' hY h
      (u := holePlace T (strand a) (0 : Fin 2)) (v := holePlace T (strand a) (1 : Fin 2))
      (D.sameThrough_placePoint_of_curve (withActive (strand a) T) J ν hJ
        ((curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inl rfl))) ∅)
  · exact h1

/-- The circle at a place is that of the image of the point at it. -/
theorem closedCircleOf_kinkImage (u : Place (withActive (strand a) T)) :
    closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
        (D.kinkImage T J ν hJ J' ν' hJ' (D.placePoint (withActive (strand a) T) J ν hJ u)) =
      closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
        (D.placePoint (withActive (kink b a) T) J' ν' hJ'
          (holeIncl (kinkRetraction b a) T u)) := by
  rcases hu : D.placePoint (withActive (strand a) T) J ν hJ u with x | n
  · rw [kinkImage_inl]
    refine Eq.trans ?_ (D.closedCircleOf_holeIncl_congr T J ν hJ J' ν' hJ' hY h
      (u := D.slotPlace (withActive (strand a) T) J ν hJ x) (v := u) (by
        rw [hu]; exact D.sameThrough_slotPlace (withActive (strand a) T) J ν hJ x ∅))
    erw [← D.slotPlace_crossIncl (kinkRetraction b a) T J ν hJ J' ν' hJ']
    exact (closedCircleOf_eq_of_sameThrough hY _
      (D.sameThrough_slotPlace (withActive (kink b a) T) J' ν' hJ' _ ∅)).symm
  · by_cases hn : n ∈ Set.range (D.keptCircle T J ν hJ J' ν' hJ')
    · obtain ⟨l, rfl⟩ := hn
      rw [kinkImage_keptCircle,
        (D.placePoint_holeIncl_inr_iff (kinkRetraction b a) T J ν hJ J' ν' hJ' u l).2 hu]
    · rw [D.kinkImage_of_not_mem T J ν hJ J' ν' hJ' hn]
      obtain ⟨q, hq⟩ := D.exists_hole_of_not_mem_range (kinkRetraction b a) T J ν hJ J' ν' hJ' hn
      refine ((D.closedCircleOf_holePlace T J ν hJ J' ν' hJ' hY h q).symm.trans ?_)
      refine (D.closedCircleOf_holeIncl_congr T J ν hJ J' ν' hJ' hY h
        (u := u) (v := holePlace T (strand a) q) (by rw [hu, hq]; exact .inl rfl)).symm

/-- The states of the renumbered code match. -/
theorem mem_stateSet_iff (c : Fin (D.composite (withActive (strand a) T) J ν hJ).numCrossings) :
    c ∈ (D.composite (withActive (strand a) T) J ν hJ).stateSet s ↔
      (D.kinkData T J ν hJ J' ν' hJ').old c ∈
        ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t).image (D.kinkOrder T J ν hJ
            J' ν' hJ').symm := by
  rw [Finset.mem_image]
  constructor
  · intro hc
    refine ⟨D.keptKinkCrossing T J ν hJ J' ν' hJ' c, ?_,
      (Equiv.symm_apply_eq _).2 (D.kinkOrder_castSucc T J ν hJ J' ν' hJ' c).symm⟩
    rw [OrientedTangleDiagram.mem_stateSet, h.1]
    exact (OrientedTangleDiagram.mem_stateSet _).1 hc
  · rintro ⟨k, hk, hkc⟩
    obtain rfl : k = D.keptKinkCrossing T J ν hJ J' ν' hJ' c :=
      ((Equiv.symm_apply_eq _).1 hkc).trans (D.kinkOrder_castSucc T J ν hJ J' ν' hJ' c)
    rw [OrientedTangleDiagram.mem_stateSet, ← h.1]
    exact (OrientedTangleDiagram.mem_stateSet _).1 hk

theorem crossing_mem_iff :
    (D.kinkData T J ν hJ J' ν' hJ').crossing ∈
        ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t).image (D.kinkOrder T J ν hJ
            J' ν' hJ').symm ↔
      ((D.kinkData T J ν hJ J' ν' hJ').s : ℕ) % 2 = 1 := by
  have hb := D.kinkSlot_parity T J' ν' hJ'
  have hmem : (D.kinkData T J ν hJ J' ν' hJ').crossing ∈
      ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t).image (D.kinkOrder T J ν hJ J'
          ν' hJ').symm ↔ b = true := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨k, hk, hkc⟩
      obtain rfl : k = D.kinkCrossing T J' ν' hJ' :=
        ((Equiv.symm_apply_eq _).1 hkc).trans (D.kinkOrder_last T J ν hJ J' ν' hJ')
      exact h.2.symm.trans ((OrientedTangleDiagram.mem_stateSet _).1 hk)
    · intro hb'
      exact ⟨_, (OrientedTangleDiagram.mem_stateSet _).2 (h.2.trans hb'),
        (Equiv.symm_apply_eq _).2 (D.kinkOrder_last T J ν hJ J' ν' hJ').symm⟩
  rw [hmem]
  show _ ↔ (D.kinkSlot T J' ν' hJ' : ℕ) % 2 = 1
  cases b
  · simpa using hb
  · rcases Nat.mod_two_eq_zero_or_one (D.kinkSlot T J' ν' hJ' : ℕ) with e | e
    · exact absurd (hb.1 e) (by decide)
    · exact iff_of_true rfl e

theorem closedCircleOf_kinkImage_eq_iff
    (p q : MarkedPoint (D.composite (withActive (strand a) T) J ν hJ).linkCode.toUnorientedDiagram)
        :
    closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t) (D.kinkImage T
        J ν hJ J' ν' hJ' p) =
        closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
            (D.kinkImage T J ν hJ J' ν' hJ' q) ↔
      closedCircleOf hX ((D.composite (withActive (strand a) T) J ν hJ).stateSet s) p =
        closedCircleOf hX ((D.composite (withActive (strand a) T) J ν hJ).stateSet s) q := by
  have hC := D.isPlanar_kinkCode T J ν hJ J' ν' hJ' hY
  set B' := ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t).image (D.kinkOrder T J ν
      hJ J' ν' hJ').symm
  have himage : B'.image (D.orderBack T J ν hJ J' ν' hJ').crossing = (D.composite (withActive (kink
      b a) T) J' ν' hJ').stateSet t := by
    refine (Finset.image_image ..).trans ((Finset.image_congr fun x _ => ?_).trans Finset.image_id)
    exact Equiv.apply_symm_apply _ x
  unfold kinkImage
  rw [← himage]
  refine (Canon.LinkHomology.closedCircleOf_relabel_iff hC hY _ B' _ _).trans ?_
  rw [closedCircleOf_eq_iff_markedCircle hC]
  refine (((D.kinkData T J ν hJ J' ν' hJ').curlCircles
    (D.mem_stateSet_iff T J ν hJ J' ν' hJ' h)).agree _ _).trans ?_
  rw [← closedCircleOf_eq_iff_markedCircle hX]
  have hid : ((D.composite (withActive (strand a) T) J ν hJ).stateSet s).image (D.circleRelabelling
      T J ν hJ J' ν' hJ').crossing =
      (D.composite (withActive (strand a) T) J ν hJ).stateSet s := Finset.image_id
  rw [← hid]
  refine (Canon.LinkHomology.closedCircleOf_relabel_iff hX hX _ _ _ _).trans ?_
  rw [hid]

/-- The loop is none of the images. -/
theorem closedCircleOf_kinkImage_ne (p : MarkedPoint (D.composite (withActive (strand a) T) J ν
    hJ).linkCode.toUnorientedDiagram) :
    closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t) (D.kinkImage T
        J ν hJ J' ν' hJ' p) ≠
      closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
        (Sum.inl ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J'
            ν' hJ') 1)) := by
  have hC := D.isPlanar_kinkCode T J ν hJ J' ν' hJ' hY
  set B' := ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t).image (D.kinkOrder T J ν
      hJ J' ν' hJ').symm
  have himage : B'.image (D.orderBack T J ν hJ J' ν' hJ').crossing = (D.composite (withActive (kink
      b a) T) J' ν' hJ').stateSet t := by
    refine (Finset.image_image ..).trans ((Finset.image_congr fun x _ => ?_).trans Finset.image_id)
    exact Equiv.apply_symm_apply _ x
  rw [← D.point_loopPoint T J ν hJ J' ν' hJ', kinkImage, ← himage]
  refine (Canon.LinkHomology.closedCircleOf_relabel_iff hC hY _ B' _ _).not.2 ?_
  rw [closedCircleOf_eq_iff_markedCircle hC]
  exact ((D.kinkData T J ν hJ J' ν' hJ').curlCircles
    (D.mem_stateSet_iff T J ν hJ J' ν' hJ' h)).ne_loop (D.crossing_mem_iff T J ν hJ J' ν' hJ' h) _

omit h in
/-- The circle of the composite with the curl at a circle of that with the strand. -/
def kinkCircle (C : (stateSmoothing hX ((D.composite (withActive (strand a) T) J ν hJ).stateSet
    s)).Circle) :
    (stateSmoothing hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)).Circle :=
  closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t) (D.kinkImage T J
      ν hJ J' ν' hJ'
    (Function.surjInv (closedCircleOf_surjective hX) C))

theorem kinkCircle_closedCircleOf
    (p : MarkedPoint (D.composite (withActive (strand a) T) J ν hJ).linkCode.toUnorientedDiagram) :
    D.kinkCircle T J ν hJ J' ν' hJ' hX hY (closedCircleOf hX ((D.composite (withActive (strand a)
        T) J ν hJ).stateSet s) p) =
      closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t) (D.kinkImage
          T J ν hJ J' ν' hJ' p) :=
  (D.closedCircleOf_kinkImage_eq_iff T J ν hJ J' ν' hJ' hX hY h _ _).2
    (Function.surjInv_eq (closedCircleOf_surjective hX) _)

theorem kinkCircle_ne (C : (stateSmoothing hX ((D.composite (withActive (strand a) T) J ν
    hJ).stateSet s)).Circle) :
    D.kinkCircle T J ν hJ J' ν' hJ' hX hY C ≠ closedCircleOf hY ((D.composite (withActive (kink b
        a) T) J' ν' hJ').stateSet t)
      (Sum.inl ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J' ν'
          hJ') 1)) :=
  D.closedCircleOf_kinkImage_ne T J ν hJ J' ν' hJ' hY h _

end BarNatan.OrientedPlanarArcCode
