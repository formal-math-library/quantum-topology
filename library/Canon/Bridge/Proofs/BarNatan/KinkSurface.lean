/-
The surfaces of a first move in a hole, read on the codes.
-/
import Canon.Bridge.Proofs.BarNatan.ActLabelled
import Canon.Bridge.Proofs.BarNatan.KinkCircles

/-!
# The surfaces at a first move

Where the loop of the curl is cut off, the disk, the handle and the tube on the loop in the hole
become, on the codes, cylinders along the images of the points with a disk, a handle or a tube at
the loop.

## Main results

* `BarNatan.OrientedPlanarArcCode.headEntry_kinkDisks`, `headEntry_kinkTube`,
  `headEntry_kinkHandle`: from the strand to the curl;
* `BarNatan.OrientedPlanarArcCode.headEntry_unkinkDisks`, `headEntry_unkinkTube`,
  `headEntry_unkinkHandle`: from the curl to the strand.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace BarNatan.OrientedPlanarArcCode

open CategoryTheory ArcDiagram
open Canon.LinkHomology (MarkedPoint pointSurface)
open Canon.UnorientedVirtualTangleDiagram (closedCircleOf stateSmoothing)
open OrientedTangleDiagram (kink strand codeEntry)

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

/-! ### The images of the points -/

theorem kinkImage_arcLoopNumber (l : Fin D.toPlanarArcCode.toArcDiagram.loops) :
    (D.kinkImage T J ν hJ J' ν' hJ') (Sum.inr (D.arcLoopNumber (withActive (strand a) T) J ν hJ l))
        =
      Sum.inr (D.arcLoopNumber (withActive (kink b a) T) J' ν' hJ' l) := by
  rw [← D.circleIncl_arcLoopNumber (kinkRetraction b a) T J ν hJ J' ν' hJ' l]
  exact D.kinkImage_keptCircle T J ν hJ J' ν' hJ' _

theorem kinkImage_pieceLoopNumber (j : Fin d) (l : Fin (T j).arcs.loops) :
    (D.kinkImage T J ν hJ J' ν' hJ') (Sum.inr (D.pieceLoopNumber (withActive (strand a) T) J ν hJ
        j.succ l)) =
      Sum.inr (D.pieceLoopNumber (withActive (kink b a) T) J' ν' hJ' j.succ l) := by
  erw [← D.circleIncl_pieceLoopNumber (kinkRetraction b a) T J ν hJ J' ν' hJ' j l]
  exact D.kinkImage_keptCircle T J ν hJ J' ν' hJ' _

theorem kinkImage_dartSlot (j : Fin d) (c : Fin (T j).numCrossings) (p : Fin 4) :
    (D.kinkImage T J ν hJ J' ν' hJ')
        (Sum.inl ((D.composite (withActive (strand a) T) J ν hJ).dartSlot
        (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive (strand a) T i).numCrossings)) p)) =
      Sum.inl ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot
        (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive (kink b a) T i).numCrossings))
          p) := by
  rw [kinkImage_inl]
  erw [← D.dartSlot_crossIncl (kinkRetraction b a) T J ν hJ J' ν' hJ', crossIncl_succ]

/-- Every point of the composite with the strand is a dart or a free circle outside the hole, or
the point at a place of the arc diagram. -/
theorem exists_generator (p : MarkedPoint (D.composite (withActive (strand a) T) J ν
    hJ).linkCode.toUnorientedDiagram) :
    (∃ (j : Fin d) (c : Fin (T j).numCrossings) (v : Fin 4), p = Sum.inl ((D.composite
        (withActive (strand a) T) J ν hJ).dartSlot
        (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive (strand a) T i).numCrossings)) v)) ∨
      (∃ l, p = Sum.inr (D.arcLoopNumber (withActive (strand a) T) J ν hJ l)) ∨
      (∃ (j : Fin d) (l : Fin (T j).arcs.loops),
        p = Sum.inr (D.pieceLoopNumber (withActive (strand a) T) J ν hJ j.succ l)) ∨
      ∃ z, p = D.placePoint (withActive (strand a) T) J ν hJ (Sum.inl z) := by
  rcases p with x | n
  · obtain ⟨k, v, rfl⟩ := (D.composite (withActive (strand a) T) J ν hJ).exists_dartSlot_eq x
    obtain ⟨j, c, rfl⟩ := D.exists_succ_eq (kinkRetraction false a) T J ν hJ k
    exact .inl ⟨j, c, v, rfl⟩
  rcases D.exists_loop_cases (withActive (strand a) T) J ν hJ n with
    ⟨l, rfl⟩ | ⟨i, l, rfl⟩ | ⟨γ, rfl⟩
  · exact .inr (.inl ⟨l, rfl⟩)
  · cases i using Fin.cases with
    | zero => exact l.elim0
    | succ j => exact .inr (.inr (.inl ⟨j, l, rfl⟩))
  · obtain ⟨z, hz⟩ := exists_mk_inl_eq_of_substLoop D.toPlanarArcCode.toArcDiagram _ γ
    exact .inr (.inr (.inr ⟨z,
      ((D.placePoint_eq_seam_iff (withActive (strand a) T) J ν hJ _ γ).2 hz).symm⟩))

variable {s : (D.composite (withActive (strand a) T) J ν hJ).State}
  {t : (D.composite (withActive (kink b a) T) J' ν' hJ').State}
  (hX : (D.composite (withActive (strand a) T) J ν hJ).linkTangle.IsPlanar)
  (hY : (D.composite (withActive (kink b a) T) J' ν' hJ').linkTangle.IsPlanar)
  (h : D.KinkAgree T J ν hJ J' ν' hJ' s t)

/-! ### The ports in the hole -/

theorem closedCircleOf_hole_ends (q q' : Fin [a, !a].length) :
    (closedCircleOf hX ((D.composite (withActive (strand a) T) J ν hJ).stateSet s) (D.placePoint
        (withActive (strand a) T) J ν hJ (Sum.inl (Sum.inr ⟨0, q⟩)))) =
      closedCircleOf hX ((D.composite (withActive (strand a) T) J ν hJ).stateSet s) (D.placePoint
          (withActive (strand a) T) J ν hJ (Sum.inl (Sum.inr ⟨0, q'⟩))) := by
  have hone : ∀ q : Fin [a, !a].length,
      (closedCircleOf hX ((D.composite (withActive (strand a) T) J ν hJ).stateSet s) (D.placePoint
          (withActive (strand a) T) J ν hJ (Sum.inl (Sum.inr ⟨0, q⟩)))) =
        closedCircleOf hX ((D.composite (withActive (strand a) T) J ν hJ).stateSet s) (D.placePoint
            (withActive (strand a) T) J ν hJ
          (holePlace T (strand a) (1 : Fin 2))) := by
    intro q
    refine closedCircleOf_eq_of_sameThrough hX _
      (D.sameThrough_placePoint_of_curve (withActive (strand a) T) J ν hJ
        ((curveSetoid_iff_eqvGen _ _ _ _).2
          (.trans _ (holePlace T (strand a) q) _ (.rel _ _ (.inr rfl)) ?_)) ∅)
    rcases (show q = (0 : Fin 2) ∨ q = (1 : Fin 2) from
      (by decide : ∀ q : Fin 2, q = 0 ∨ q = 1) q) with rfl | rfl
    · exact .rel _ _ (.inl rfl)
    · exact .refl _
  exact (hone q).trans (hone q').symm

include h

theorem closedCircleOf_hole_end (q : Fin [a, !a].length) :
    (closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t) (D.placePoint
        (withActive (kink b a) T) J' ν' hJ' (Sum.inl (Sum.inr ⟨0, q⟩)))) =
      closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t) (Sum.inl
          ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J' ν' hJ')
          3)) := by
  refine Eq.trans ?_ (D.closedCircleOf_holePlace T J ν hJ J' ν' hJ' hY h q)
  exact closedCircleOf_eq_of_sameThrough hY _
    (D.sameThrough_placePoint_of_curve (withActive (kink b a) T) J' ν' hJ'
      ((curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inr rfl))) ∅)

/-- The loop in the hole is the loop of the curl. -/
theorem worldCircle_kinkLoop
    (l : ((kink b a).smoothing (pieceState (withActive (kink b a) T) t 0)).Loop) :
    D.worldCircle (withActive (kink b a) T) J' ν' hJ' t hY (Sum.inr (Sum.inl ⟨0, l⟩)) =
      closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t) (Sum.inl
          ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J' ν' hJ')
          1)) := by
  obtain ⟨δ, rfl, hδ⟩ := TangleDiagram.mk_kink_loop
    (D.pieceState_zero_of_kinkAgree T J ν hJ J' ν' hJ' h) l
  exact D.worldCircle_inner (withActive (kink b a) T) J' ν' hJ' t hY 0 (0 : Fin 1) 1 δ hδ

/-! ### From the strand to the curl -/

section Forward

variable (C₀ : Cobordism ((strand a).smoothing (pieceState (withActive (strand a) T) s 0))
    ((kink b a).smoothing (pieceState (withActive (kink b a) T) t 0)))

theorem rel_kinkImage (p : MarkedPoint (D.composite (withActive (strand a) T) J ν
    hJ).linkCode.toUnorientedDiagram) :
    ((D.actCob T J ν hJ J' ν' hJ' s t C₀)).rel.r (D.botAt T J ν hJ J' ν' hJ' s t hX p) (D.topAt T J
        ν hJ J' ν' hJ' s t hY ((D.kinkImage T J ν hJ J' ν' hJ') p)) := by
  have ha := D.pieceState_succ_eq_of_kinkAgree T J ν hJ J' ν' hJ' h
  rcases D.exists_generator T J ν hJ p with ⟨j, c, v, rfl⟩ | ⟨l, rfl⟩ | ⟨j, l, rfl⟩ | ⟨z, rfl⟩
  · rw [kinkImage_dartSlot]
    exact D.actCob_rel_dart T J ν hJ J' ν' hJ' s t C₀ hX hY ha j c v
  · rw [kinkImage_arcLoopNumber]
    exact D.actCob_rel_arcLoop T J ν hJ J' ν' hJ' s t C₀ hX hY l
  · rw [kinkImage_pieceLoopNumber]
    exact D.actCob_rel_pieceLoop T J ν hJ J' ν' hJ' s t C₀ hX hY ha j l
  · unfold topAt
    rw [D.closedCircleOf_kinkImage T J ν hJ J' ν' hJ' hY h]
    exact D.actCob_rel_curve T J ν hJ J' ν' hJ' s t C₀ hX hY z

theorem rel_kinkTube (l : ((kink b a).smoothing (pieceState (withActive (kink b a) T) t 0)).Loop)
    (hl : ∀ q, C₀.rel.r (Sum.inl q) (Sum.inr (Sum.inr l)))
    {p : MarkedPoint (D.composite (withActive (strand a) T) J ν hJ).linkCode.toUnorientedDiagram}
    (hp : (closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
        ((D.kinkImage T J ν hJ J' ν' hJ') p)) = closedCircleOf hY ((D.composite
        (withActive (kink b a) T) J' ν' hJ').stateSet t) (Sum.inl
        ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J' ν' hJ')
        3))) :
    ((D.actCob T J ν hJ J' ν' hJ' s t C₀)).rel.r (D.botAt T J ν hJ J' ν' hJ' s t hX p)
      (D.topAt T J ν hJ J' ν' hJ' s t hY
          (Sum.inl ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J'
          ν' hJ') 1))) := by
  refine ((D.actCob T J ν hJ J' ν' hJ' s t C₀)).rel.trans (D.rel_kinkImage T J ν hJ J' ν' hJ' hX hY
      h C₀ p) ?_
  let q : Fin [a, !a].length := (1 : Fin 2)
  have hz : (D.topAt T J ν hJ J' ν' hJ' s t hY ((D.kinkImage T J ν hJ J' ν' hJ') p)) = D.topAt T J ν
      hJ J' ν' hJ' s t hY
      (D.placePoint (withActive (kink b a) T) J' ν' hJ' (Sum.inl (Sum.inr ⟨0, q⟩))) := by
    unfold topAt
    rw [hp, D.closedCircleOf_hole_end T J ν hJ J' ν' hJ' hY h q]
  rw [hz]
  refine ((D.actCob T J ν hJ J' ν' hJ' s t C₀)).rel.trans
      (((D.actCob T J ν hJ J' ν' hJ' s t C₀)).rel.symm
    (D.actCob_rel_curve T J ν hJ J' ν' hJ' s t C₀ hX hY (Sum.inr ⟨0, q⟩))) ?_
  erw [D.botAt_eq T J ν hJ J' ν' hJ' s t hX
      (D.worldCircle_curve (withActive (strand a) T) J ν hJ s hX _),
    D.topAt_eq T J ν hJ J' ν' hJ' s t hY (D.worldCircle_kinkLoop T J ν hJ J' ν' hJ' hY h l)]
  exact (ArcDiagram.map_rel_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inl
    ⟨0, Sum.inl q, _, hl q, rfl, rfl⟩))

variable {P : MarkedPoint (D.composite (withActive (strand a) T) J ν
    hJ).linkCode.toUnorientedDiagram →
  MarkedPoint (D.composite (withActive (kink b a) T) J' ν' hJ').linkCode.toUnorientedDiagram → Prop}
  (hP : ∀ p, P p (D.kinkImage T J ν hJ J' ν' hJ' p))

include hP

omit h in
theorem link_kinkImage (p : MarkedPoint (D.composite (withActive (strand a) T) J ν
    hJ).linkCode.toUnorientedDiagram) :
    (D.CircleLink T J ν hJ J' ν' hJ' s t hX hY P) (Sum.inl (closedCircleOf hX
        ((D.composite (withActive (strand a) T) J ν hJ).stateSet s) p)) (Sum.inr (Sum.inl
        (closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
        ((D.kinkImage T J ν hJ J' ν' hJ') p)))) :=
  .rel _ _ ⟨_, _, rfl, rfl, p, _, hP p, rfl, rfl⟩

theorem link_curve (z : ArcEnd (Fin (d + 1)) (fun j => (withActiveString [a, !a] ss j).length) 0) :
    (D.CircleLink T J ν hJ J' ν' hJ' s t hX hY P) (Sum.inl (closedCircleOf hX
        ((D.composite (withActive (strand a) T) J ν hJ).stateSet s) (D.placePoint (withActive
        (strand a) T) J ν hJ (Sum.inl z))))
      (Sum.inr (Sum.inl
        (closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
            (D.placePoint (withActive (kink b a) T) J' ν' hJ' (Sum.inl z))))) := by
  exact (congrArg (fun C => (D.CircleLink T J ν hJ J' ν' hJ' s t hX hY P) _ (Sum.inr (Sum.inl C)))
    (D.closedCircleOf_kinkImage T J ν hJ J' ν' hJ' hY h (Sum.inl z))).mp
      (D.link_kinkImage T J ν hJ J' ν' hJ' hX hY hP _)

omit h in
theorem link_arcLoop (l : Fin D.toPlanarArcCode.toArcDiagram.loops) :
    (D.CircleLink T J ν hJ J' ν' hJ' s t hX hY P) (Sum.inl (closedCircleOf hX
        ((D.composite (withActive (strand a) T) J ν hJ).stateSet s) (Sum.inr (D.arcLoopNumber
        (withActive (strand a) T) J ν hJ l))))
      (Sum.inr (Sum.inl
        (closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t) (Sum.inr
            (D.arcLoopNumber (withActive (kink b a) T) J' ν' hJ' l))))) := by
  rw [← kinkImage_arcLoopNumber]
  exact D.link_kinkImage T J ν hJ J' ν' hJ' hX hY hP _

omit h in
theorem link_pieceLoop (j : Fin d) (l : Fin (T j).arcs.loops) :
    (D.CircleLink T J ν hJ J' ν' hJ' s t hX hY P) (Sum.inl (closedCircleOf hX
        ((D.composite (withActive (strand a) T) J ν hJ).stateSet s) (Sum.inr
        (D.pieceLoopNumber (withActive (strand a) T) J ν hJ j.succ l))))
      (Sum.inr (Sum.inl
          (closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t) (Sum.inr
        (D.pieceLoopNumber (withActive (kink b a) T) J' ν' hJ' j.succ l))))) := by
  rw [← kinkImage_pieceLoopNumber]
  exact D.link_kinkImage T J ν hJ J' ν' hJ' hX hY hP _

omit h in
theorem link_dart (j : Fin d) (c : Fin (T j).numCrossings) (p : Fin 4) :
    (D.CircleLink T J ν hJ J' ν' hJ' s t hX hY P) (Sum.inl (closedCircleOf hX
        ((D.composite (withActive (strand a) T) J ν hJ).stateSet s) (Sum.inl
        ((D.composite (withActive (strand a) T) J ν hJ).dartSlot
        (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive (strand a) T i).numCrossings)) p))))
      (Sum.inr (Sum.inl
          (closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t) (Sum.inl
          ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot
        (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive (kink b a) T i).numCrossings))
          p))))) := by
  rw [← kinkImage_dartSlot]
  exact D.link_kinkImage T J ν hJ J' ν' hJ' hX hY hP _

omit h hP in
/-- The two ends of the curtain lie on one circle. -/
theorem link_curtain (q q' : Fin [a, !a].length) :
    (D.CircleLink T J ν hJ J' ν' hJ' s t hX hY P) (D.actAtom T J ν hJ J' ν' hJ' s t hX hY
        (D.toPlanarArcCode.toArcDiagram.holeLoop 0 (Sum.inl q)))
      (D.actAtom T J ν hJ J' ν' hJ' s t hX hY
        (D.toPlanarArcCode.toArcDiagram.holeLoop 0 (Sum.inl q'))) := by
  show (D.CircleLink T J ν hJ J' ν' hJ' s t hX hY P) (Sum.inl _) (Sum.inl _)
  erw [D.worldCircle_curve (withActive (strand a) T) J ν hJ s hX,
    D.worldCircle_curve (withActive (strand a) T) J ν hJ s hX,
    D.closedCircleOf_hole_ends T J ν hJ hX q q']
  exact .refl _

omit hP in
theorem link_tube (hP' : ∀ p,
    (closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t) ((D.kinkImage
        T J ν hJ J' ν' hJ') p)) =
        (closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t) (Sum.inl
        ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J' ν' hJ')
        3))) →
      P p (Sum.inl ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J'
          ν' hJ') 1)))
    (x y : Port ((strand a).smoothing (pieceState (withActive (strand a) T) s 0))
      ((kink b a).smoothing (pieceState (withActive (kink b a) T) t 0))) :
    (D.CircleLink T J ν hJ J' ν' hJ' s t hX hY P) (D.actAtom T J ν hJ J' ν' hJ' s t hX hY
        (D.toPlanarArcCode.toArcDiagram.holeLoop 0 x))
      (D.actAtom T J ν hJ J' ν' hJ' s t hX hY
        (D.toPlanarArcCode.toArcDiagram.holeLoop 0 y)) := by
  suffices ∀ x, (D.CircleLink T J ν hJ J' ν' hJ' s t hX hY P)
      (D.actAtom T J ν hJ J' ν' hJ' s t hX hY (D.toPlanarArcCode.toArcDiagram.holeLoop 0 x))
      (Sum.inr (Sum.inl
          (closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t) (Sum.inl
          ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J' ν' hJ')
          1)))))
    from .trans _ _ _ (this x) (.symm _ _ (this y))
  rintro (q | l | l)
  · show (D.CircleLink T J ν hJ J' ν' hJ' s t hX hY P) (Sum.inl _) _
    erw [D.worldCircle_curve (withActive (strand a) T) J ν hJ s hX]
    refine .rel _ _ ⟨_, _, rfl, rfl, _, _, hP' _ ?_, rfl, rfl⟩
    exact (D.closedCircleOf_kinkImage T J ν hJ J' ν' hJ' hY h _).trans
      (D.closedCircleOf_hole_end T J ν hJ J' ν' hJ' hY h q)
  · exact ((TangleDiagram.isEmpty_strand_loop _).false l).elim
  · show (D.CircleLink T J ν hJ J' ν' hJ' s t hX hY P) (Sum.inr (Sum.inl _)) _
    erw [D.worldCircle_kinkLoop T J ν hJ J' ν' hJ' hY h l]
    exact .refl _

end Forward

/-- The curtain with a disk on the loop. -/
theorem headEntry_kinkDisks :
    codeEntry hX hY (D.headEntry T J ν hJ J' ν' hJ' s t (Cob3l.homMk (Cobordism.disks _ _))) =
      pointSurface ℤ (D := (D.composite (withActive (strand a) T) J ν hJ).linkCode) (D' :=
          (D.composite (withActive (kink b a) T) J' ν' hJ').linkCode) hX hY
        ((D.composite (withActive (strand a) T) J ν hJ).stateSet s) ((D.composite
            (withActive (kink b a) T) J' ν' hJ').stateSet t) fun p q => q = (D.kinkImage T J ν hJ J'
            ν' hJ') p := by
  have hb := D.pieceState_zero_of_kinkAgree T J ν hJ J' ν' hJ' h
  have hP : ∀ p, (fun p q => q = (D.kinkImage T J ν hJ J' ν' hJ') p) p ((D.kinkImage T J ν hJ J' ν'
      hJ') p) := fun p => rfl
  refine D.codeEntry_actCob T J ν hJ J' ν' hJ' s t _ hX hY
    (D.pieceState_succ_eq_of_kinkAgree T J ν hJ J' ν' hJ' h) (fun p q => q = (D.kinkImage T J ν hJ
        J' ν' hJ') p) rfl Finset.univ
    (fun l hl => absurd (Finset.mem_univ l) hl) ?_
    (D.link_curve T J ν hJ J' ν' hJ' hX hY h hP) (D.link_arcLoop T J ν hJ J' ν' hJ' hX hY hP)
    (D.link_pieceLoop T J ν hJ J' ν' hJ' hX hY hP) (D.link_dart T J ν hJ J' ν' hJ' hX hY hP)
    (fun x y hxy => ?_) fun p q e => ?_
  · have h1 := (kinkDisks_degree hb (pieceState (withActive (strand a) T) s 0)).1
    have h2 : (Finset.univ :
        Finset (((strand a).smoothing (pieceState (withActive (strand a) T) s 0)).Loop ⊕
          ((kink b a).smoothing (pieceState (withActive (kink b a) T) t 0)).Loop)).card ≤ 1 := by
      refine Finset.card_le_one.2 fun x _ y _ => ?_
      rcases x with x | x
      · exact ((TangleDiagram.isEmpty_strand_loop _).false x).elim
      rcases y with y | y
      · exact ((TangleDiagram.isEmpty_strand_loop _).false y).elim
      obtain ⟨δ, rfl, hδ⟩ := TangleDiagram.mk_kink_loop hb x
      obtain ⟨δ', rfl, hδ'⟩ := TangleDiagram.mk_kink_loop hb y
      exact congrArg (fun δ => Sum.inr (Sum.inr (Sum.inr δ))) (Subtype.ext (hδ.symm.trans hδ'))
    erw [h1]
    omega
  · rcases kinkDisks_rel hb _ 0 hxy with rfl | ⟨q, q', rfl, rfl⟩
    · exact .refl _
    · exact D.link_curtain T J ν hJ J' ν' hJ' hX hY q q'
  · subst e
    exact D.rel_kinkImage T J ν hJ J' ν' hJ' hX hY h _ p

/-- The curtain joined to the loop. -/
theorem headEntry_kinkTube :
    codeEntry hX hY (D.headEntry T J ν hJ J' ν' hJ' s t (Cob3l.homMk
        (Cobordism.ofLabel (fun _ => ()) (fun _ => rfl) (fun _ => rfl)))) =
      pointSurface ℤ (D := (D.composite (withActive (strand a) T) J ν hJ).linkCode) (D' :=
          (D.composite (withActive (kink b a) T) J' ν' hJ').linkCode) hX hY
        ((D.composite (withActive (strand a) T) J ν hJ).stateSet s) ((D.composite
            (withActive (kink b a) T) J' ν' hJ').stateSet t) fun p q => q = (D.kinkImage T J ν hJ J'
            ν' hJ') p ∨
          (q = Sum.inl ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T
              J' ν' hJ') 1) ∧
            (closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
                ((D.kinkImage T J ν hJ J' ν' hJ') p)) =
              closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
                  (Sum.inl ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot
                  (D.kinkCrossing T J' ν' hJ') 3))) := by
  have hb := D.pieceState_zero_of_kinkAgree T J ν hJ J' ν' hJ' h
  have hP : ∀ p, (fun p q => q = (D.kinkImage T J ν hJ J' ν' hJ') p ∨
      (q = Sum.inl ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J'
          ν' hJ') 1) ∧
        (closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
            ((D.kinkImage T J ν hJ J' ν' hJ') p)) = closedCircleOf hY ((D.composite
            (withActive (kink b a) T) J' ν' hJ').stateSet t) (Sum.inl
            ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J' ν' hJ')
            3))))
      p ((D.kinkImage T J ν hJ J' ν' hJ') p) := fun p => .inl rfl
  refine D.codeEntry_actCob T J ν hJ J' ν' hJ' s t _ hX hY
    (D.pieceState_succ_eq_of_kinkAgree T J ν hJ J' ν' hJ' h) (fun p q => q = (D.kinkImage T J ν hJ
        J' ν' hJ') p ∨
      (q = Sum.inl ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J'
          ν' hJ') 1) ∧
        (closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
            ((D.kinkImage T J ν hJ J' ν' hJ') p)) = closedCircleOf hY ((D.composite
            (withActive (kink b a) T) J' ν' hJ').stateSet t) (Sum.inl
            ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J' ν' hJ')
            3))))
    rfl ∅
    (fun l _ => ⟨Sum.inl (0 : Fin 2), Sum.inl_ne_inr, rfl⟩) ?_
    (D.link_curve T J ν hJ J' ν' hJ' hX hY h hP) (D.link_arcLoop T J ν hJ J' ν' hJ' hX hY hP)
    (D.link_pieceLoop T J ν hJ J' ν' hJ' hX hY hP) (D.link_dart T J ν hJ J' ν' hJ' hX hY hP)
    (fun x y _ => D.link_tube T J ν hJ J' ν' hJ' hX hY h (fun p e => .inr ⟨rfl, e⟩) x y)
    fun p q e => ?_
  · erw [(kinkTube_degree hb (pieceState (withActive (strand a) T) s 0)).1]
    simp
  · rcases e with rfl | ⟨rfl, e⟩
    · exact D.rel_kinkImage T J ν hJ J' ν' hJ' hX hY h _ p
    · obtain ⟨l⟩ : Nonempty
          ((kink b a).smoothing (pieceState (withActive (kink b a) T) t 0)).Loop :=
        Fintype.card_pos_iff.1 (by
          erw [hb, TangleDiagram.card_kink_loop b]; exact one_pos)
      exact D.rel_kinkTube T J ν hJ J' ν' hJ' hX hY h _ l (fun _ => rfl) e

/-- The curtain with a punctured torus on the loop. -/
theorem headEntry_kinkHandle :
    codeEntry hX hY (D.headEntry T J ν hJ J' ν' hJ' s t
        (Cob3l.homMk (Cobordism.disksOfGenus _ _ 1))) =
      pointSurface ℤ (D := (D.composite (withActive (strand a) T) J ν hJ).linkCode) (D' :=
          (D.composite (withActive (kink b a) T) J' ν' hJ').linkCode) hX hY
        ((D.composite (withActive (strand a) T) J ν hJ).stateSet s) ((D.composite
            (withActive (kink b a) T) J' ν' hJ').stateSet t) (fun p q => q = (D.kinkImage T J ν hJ
            J' ν' hJ') p)
        {Sum.inl ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J' ν'
            hJ') 1)} := by
  classical
  have hb := D.pieceState_zero_of_kinkAgree T J ν hJ J' ν' hJ' h
  have ha := D.pieceState_succ_eq_of_kinkAgree T J ν hJ J' ν' hJ' h
  have hP : ∀ p, (fun p q => q = (D.kinkImage T J ν hJ J' ν' hJ') p) p ((D.kinkImage T J ν hJ J' ν'
      hJ') p) := fun p => rfl
  let e := D.kinkCircle T J ν hJ J' ν' hJ' hX hY (s := s) (t := t)
  set cL := closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
      (Sum.inl ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J' ν'
      hJ') 1)) with hcL
  have he : ∀ p, e (closedCircleOf hX ((D.composite (withActive (strand a) T) J ν hJ).stateSet s) p)
      = closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
      ((D.kinkImage T J ν hJ J' ν' hJ') p) :=
    D.kinkCircle_closedCircleOf T J ν hJ J' ν' hJ' hX hY h
  have hR : ∀ p q, (fun p q => q = (D.kinkImage T J ν hJ J' ν' hJ') p) p q →
      Sum.elim e id (Sum.inl
          (closedCircleOf hX ((D.composite (withActive (strand a) T) J ν hJ).stateSet s) p)) =
          Sum.elim e id (Sum.inr
          (closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t) q)) :=
          by
    rintro p q rfl
    exact he p
  refine Eq.trans (?_ : _ = labelledSurface (Sum.elim e id) fun C => if C = cL then 1 else 0) ?_
  swap
  · refine (pointSurface_eq_labelledSurface hX hY _ _ _ _ hR ?_ fun x => ?_).symm
    · have hlink : ∀ C, Relation.EqvGen (fun u v => ∃ p q, q = (D.kinkImage T J ν hJ J' ν' hJ') p ∧
          u = Sum.inl (closedCircleOf hX ((D.composite (withActive (strand a) T) J ν hJ).stateSet s)
              p) ∧ v = Sum.inr
              (closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t) q))
              (Sum.inl C) (Sum.inr (e C)) := fun C => by
        obtain ⟨p, rfl⟩ := Canon.UnorientedVirtualTangleDiagram.closedCircleOf_surjective hX C
        exact .rel _ _ ⟨p, _, rfl, rfl, congrArg Sum.inr (he p)⟩
      rintro (x | x) (y | y) hxy <;> simp only [Sum.elim_inl, Sum.elim_inr, id] at hxy
      · exact .trans _ _ _ (hlink x) (hxy ▸ .symm _ _ (hlink y))
      · exact hxy ▸ hlink x
      · exact hxy ▸ .symm _ _ (hlink y)
      · exact hxy ▸ .refl _
    · rw [Finset.filter_singleton, hcL]
      simp only [Sum.elim_inr, id,
        eq_comm (a := closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet
            t) (Sum.inl ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing
            T J' ν' hJ') 1)))]
      split_ifs <;> rfl
  obtain ⟨l⟩ : Nonempty ((kink b a).smoothing (pieceState (withActive (kink b a) T) t 0)).Loop :=
    Fintype.card_pos_iff.1 (by erw [hb, TangleDiagram.card_kink_loop b]; exact one_pos)
  set C₀ := Cobordism.disksOfGenus ((strand a).smoothing (pieceState (withActive (strand a) T) s 0))
    ((kink b a).smoothing (pieceState (withActive (kink b a) T) t 0)) 1
  have hlocal : ∀ x y, C₀.rel.r x y → D.CircleLink T J ν hJ J' ν' hJ' s t hX hY
      (fun p q => q = (D.kinkImage T J ν hJ J' ν' hJ') p)
      (D.actAtom T J ν hJ J' ν' hJ' s t hX hY (D.toPlanarArcCode.toArcDiagram.holeLoop 0 x))
      (D.actAtom T J ν hJ J' ν' hJ' s t hX hY
        (D.toPlanarArcCode.toArcDiagram.holeLoop 0 y)) := by
    intro x y hxy
    rcases kinkDisks_rel hb _ 1 hxy with rfl | ⟨q, q', rfl, rfl⟩
    · exact .refl _
    · exact D.link_curtain T J ν hJ J' ν' hJ' hX hY q q'
  let u₀ := D.toPlanarArcCode.toArcDiagram.holeLoop
    (O := fun j => (withActive (strand a) T j).smoothing (pieceState (withActive (strand a) T) s j))
    (O' := fun j => (withActive (kink b a) T j).smoothing
      (pieceState (withActive (kink b a) T) t j))
    0 (Sum.inr (Sum.inr l))
  have hu₀ : D.actCircle T J ν hJ J' ν' hJ' s t hX hY u₀ = Sum.inr cL :=
    congrArg Sum.inr (D.worldCircle_kinkLoop T J ν hJ J' ν' hJ' hY h l)
  have hsingle : ∀ y, Sum.elim e id (D.actCircle T J ν hJ J' ν' hJ' s t hX hY y) = cL →
      y = u₀ := by
    intro y hy
    refine D.actCircle_injective T J ν hJ J' ν' hJ' s t hX hY (Eq.trans ?_ hu₀.symm)
    rcases hc : D.actCircle T J ν hJ J' ν' hJ' s t hX hY y with C | C <;> rw [hc] at hy
    · exact absurd hy (D.kinkCircle_ne T J ν hJ J' ν' hJ' hX hY h C)
    · exact congrArg Sum.inr hy
  refine D.codeEntry_actCob_eq_labelledSurface T J ν hJ J' ν' hJ' s t C₀ hX hY ha
    (fun p q => q = (D.kinkImage T J ν hJ J' ν' hJ') p) _ _ rfl hR ?_
    (D.link_curve T J ν hJ J' ν' hJ' hX hY h hP) (D.link_arcLoop T J ν hJ J' ν' hJ' hX hY hP)
    (D.link_pieceLoop T J ν hJ J' ν' hJ' hX hY hP) (D.link_dart T J ν hJ J' ν' hJ' hX hY hP)
    hlocal (fun p q e' => ?_) fun x => ?_
  · have hlink : ∀ u, D.CircleLink T J ν hJ J' ν' hJ' s t hX hY (fun p q => q = (D.kinkImage T J ν
      hJ J' ν' hJ') p)
        (Sum.map id Sum.inl u) (Sum.inr (Sum.inl (Sum.elim e id u))) := by
      rintro (C | C)
      · obtain ⟨p, rfl⟩ := Canon.UnorientedVirtualTangleDiagram.closedCircleOf_surjective hX C
        exact .rel _ _ ⟨_, _, rfl, rfl, p, _, rfl, rfl, (he p).symm⟩
      · exact .refl _
    intro u v huv
    exact .trans _ _ _ (hlink u) (huv ▸ .symm _ _ (hlink v))
  · subst e'
    exact D.rel_kinkImage T J ν hJ J' ν' hJ' hX hY h C₀ p
  · have hgen₀ : C₀.genus (Sum.inr (Sum.inr l)) = 1 := rfl
    rw [D.actCob_genus_handle T J ν hJ J' ν' hJ' s t C₀ ha rfl (Sum.inr l) ?_ ?_ ?_ ?_ x,
      hgen₀]
    · refine if_congr ⟨fun hx => ?_, hsingle x⟩ rfl rfl
      subst hx
      erw [hu₀]
      rfl
    · intro l' hl'
      rcases l' with l' | l'
      · exact ((TangleDiagram.isEmpty_strand_loop _).false l').elim
      · refine absurd (congrArg Sum.inr ?_) hl'
        obtain ⟨δ, rfl, hδ⟩ := TangleDiagram.mk_kink_loop hb l'
        obtain ⟨δ', rfl, hδ'⟩ := TangleDiagram.mk_kink_loop hb l
        exact congrArg (fun δ => Sum.inr (Sum.inr δ)) (Subtype.ext (hδ.symm.trans hδ'))
    · intro p hp
      rcases kinkDisks_rel hb _ 1 hp with rfl | ⟨q, q', e', -⟩
      · rfl
      · exact absurd e' Sum.inr_ne_inl
    · erw [(kinkDisks_degree hb (pieceState (withActive (strand a) T) s 0)).2.2.1, hgen₀]
      norm_num
    · intro y hy
      refine hsingle y (Eq.trans ?_ ((congrArg (Sum.elim e id) hu₀).trans rfl))
      exact (D.label_eq_of_circleLink T J ν hJ J' ν' hJ' s t hX hY hR
        (D.circleLink_of_rel T J ν hJ J' ν' hJ' s t C₀ hX hY ha (fun p q => q = (D.kinkImage T J ν
            hJ J' ν' hJ') p)
          (D.link_curve T J ν hJ J' ν' hJ' hX hY h hP)
          (D.link_arcLoop T J ν hJ J' ν' hJ' hX hY hP)
          (D.link_pieceLoop T J ν hJ J' ν' hJ' hX hY hP)
          (D.link_dart T J ν hJ J' ν' hJ' hX hY hP) hlocal _ _ hy)).symm

/-! ### From the curl to the strand -/

section Backward

variable (C₁ : Cobordism ((kink b a).smoothing (pieceState (withActive (kink b a) T) t 0))
    ((strand a).smoothing (pieceState (withActive (strand a) T) s 0)))

theorem rel_kinkImage_back (p : MarkedPoint (D.composite (withActive (strand a) T) J ν
    hJ).linkCode.toUnorientedDiagram) :
    ((D.actCob T J' ν' hJ' J ν hJ t s C₁)).rel.r (D.botAt T J' ν' hJ' J ν hJ t s hY
        ((D.kinkImage T J ν hJ J' ν' hJ') p)) (D.topAt T J' ν' hJ' J ν hJ t s hX p) := by
  have ha : ∀ j : Fin d, pieceState (withActive (kink b a) T) t j.succ =
      pieceState (withActive (strand a) T) s j.succ :=
    fun j => (D.pieceState_succ_eq_of_kinkAgree T J ν hJ J' ν' hJ' h j).symm
  rcases D.exists_generator T J ν hJ p with ⟨j, c, v, rfl⟩ | ⟨l, rfl⟩ | ⟨j, l, rfl⟩ | ⟨z, rfl⟩
  · rw [kinkImage_dartSlot]
    exact D.actCob_rel_dart T J' ν' hJ' J ν hJ t s C₁ hY hX ha j c v
  · rw [kinkImage_arcLoopNumber]
    exact D.actCob_rel_arcLoop T J' ν' hJ' J ν hJ t s C₁ hY hX l
  · rw [kinkImage_pieceLoopNumber]
    exact D.actCob_rel_pieceLoop T J' ν' hJ' J ν hJ t s C₁ hY hX ha j l
  · unfold botAt
    rw [D.closedCircleOf_kinkImage T J ν hJ J' ν' hJ' hY h]
    exact D.actCob_rel_curve T J' ν' hJ' J ν hJ t s C₁ hY hX z

theorem rel_unkinkTube (l : ((kink b a).smoothing (pieceState (withActive (kink b a) T) t 0)).Loop)
    (hl : ∀ q, C₁.rel.r (Sum.inr (Sum.inl l)) (Sum.inl q))
    {p : MarkedPoint (D.composite (withActive (strand a) T) J ν hJ).linkCode.toUnorientedDiagram}
    (hp : (closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
        ((D.kinkImage T J ν hJ J' ν' hJ') p)) = closedCircleOf hY ((D.composite
        (withActive (kink b a) T) J' ν' hJ').stateSet t) (Sum.inl
        ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J' ν' hJ')
        3))) :
    ((D.actCob T J' ν' hJ' J ν hJ t s C₁)).rel.r (D.botAt T J' ν' hJ' J ν hJ t s hY (Sum.inl
        ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J' ν' hJ')
        1)))
      (D.topAt T J' ν' hJ' J ν hJ t s hX p) := by
  refine ((D.actCob T J' ν' hJ' J ν hJ t s C₁)).rel.trans ?_ (D.rel_kinkImage_back T J ν hJ J' ν'
      hJ' hX hY h C₁ p)
  let q : Fin [a, !a].length := (1 : Fin 2)
  have hz : (D.botAt T J' ν' hJ' J ν hJ t s hY ((D.kinkImage T J ν hJ J' ν' hJ') p)) = D.botAt T J'
      ν' hJ' J ν hJ t s hY
      (D.placePoint (withActive (kink b a) T) J' ν' hJ' (Sum.inl (Sum.inr ⟨0, q⟩))) := by
    unfold botAt
    rw [hp, D.closedCircleOf_hole_end T J ν hJ J' ν' hJ' hY h q]
  rw [hz]
  erw [D.botAt_eq T J' ν' hJ' J ν hJ t s hY
      (D.worldCircle_curve (withActive (kink b a) T) J' ν' hJ' t hY _),
    D.botAt_eq T J' ν' hJ' J ν hJ t s hY (D.worldCircle_kinkLoop T J ν hJ J' ν' hJ' hY h l)]
  exact (ArcDiagram.map_rel_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inl
    ⟨0, _, Sum.inl q, hl q, rfl, rfl⟩))

variable {P : MarkedPoint (D.composite (withActive (kink b a) T) J' ν'
    hJ').linkCode.toUnorientedDiagram →
  MarkedPoint (D.composite (withActive (strand a) T) J ν hJ).linkCode.toUnorientedDiagram → Prop}
  (hP : ∀ p, P (D.kinkImage T J ν hJ J' ν' hJ' p) p)

include hP

omit h in
theorem link_kinkImage_back (p : MarkedPoint (D.composite (withActive (strand a) T) J ν
    hJ).linkCode.toUnorientedDiagram) :
    (D.CircleLink T J' ν' hJ' J ν hJ t s hY hX P) (Sum.inl (closedCircleOf hY
        ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t) ((D.kinkImage T J ν hJ J' ν'
        hJ') p))) (Sum.inr
        (Sum.inl (closedCircleOf hX ((D.composite (withActive (strand a) T) J ν hJ).stateSet s) p)))
        :=
  .rel _ _ ⟨_, _, rfl, rfl, _, p, hP p, rfl, rfl⟩

theorem link_curve_back
    (z : ArcEnd (Fin (d + 1)) (fun j => (withActiveString [a, !a] ss j).length) 0) :
    (D.CircleLink T J' ν' hJ' J ν hJ t s hY hX P) (Sum.inl (closedCircleOf hY
        ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t) (D.placePoint (withActive
        (kink b a) T) J' ν' hJ' (Sum.inl z))))
      (Sum.inr (Sum.inl
        (closedCircleOf hX ((D.composite (withActive (strand a) T) J ν hJ).stateSet s) (D.placePoint
            (withActive (strand a) T) J ν hJ (Sum.inl z))))) :=
  (congrArg (fun C => (D.CircleLink T J' ν' hJ' J ν hJ t s hY hX P) (Sum.inl C) _)
    (D.closedCircleOf_kinkImage T J ν hJ J' ν' hJ' hY h (Sum.inl z))).mp
      (D.link_kinkImage_back T J ν hJ J' ν' hJ' hX hY hP _)

omit h in
theorem link_arcLoop_back (l : Fin D.toPlanarArcCode.toArcDiagram.loops) :
    (D.CircleLink T J' ν' hJ' J ν hJ t s hY hX P) (Sum.inl (closedCircleOf hY
        ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t) (Sum.inr (D.arcLoopNumber
        (withActive (kink b a) T) J' ν' hJ' l))))
      (Sum.inr (Sum.inl
        (closedCircleOf hX ((D.composite (withActive (strand a) T) J ν hJ).stateSet s) (Sum.inr
            (D.arcLoopNumber (withActive (strand a) T) J ν hJ l))))) := by
  rw [← kinkImage_arcLoopNumber]
  exact D.link_kinkImage_back T J ν hJ J' ν' hJ' hX hY hP _

omit h in
theorem link_pieceLoop_back (j : Fin d) (l : Fin (T j).arcs.loops) :
    (D.CircleLink T J' ν' hJ' J ν hJ t s hY hX P) (Sum.inl (closedCircleOf hY
        ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t) (Sum.inr
        (D.pieceLoopNumber (withActive (kink b a) T) J' ν' hJ' j.succ l))))
      (Sum.inr (Sum.inl (closedCircleOf hX ((D.composite (withActive (strand a) T) J ν hJ).stateSet
          s) (Sum.inr
        (D.pieceLoopNumber (withActive (strand a) T) J ν hJ j.succ l))))) := by
  rw [← kinkImage_pieceLoopNumber]
  exact D.link_kinkImage_back T J ν hJ J' ν' hJ' hX hY hP _

omit h in
theorem link_dart_back (j : Fin d) (c : Fin (T j).numCrossings) (p : Fin 4) :
    (D.CircleLink T J' ν' hJ' J ν hJ t s hY hX P) (Sum.inl (closedCircleOf hY
        ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t) (Sum.inl
        ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot
        (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive (kink b a) T i).numCrossings)) p))))
      (Sum.inr (Sum.inl (closedCircleOf hX ((D.composite (withActive (strand a) T) J ν hJ).stateSet
          s) (Sum.inl ((D.composite (withActive (strand a) T) J ν hJ).dartSlot
        (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive (strand a) T i).numCrossings))
          p))))) := by
  rw [← kinkImage_dartSlot]
  exact D.link_kinkImage_back T J ν hJ J' ν' hJ' hX hY hP _

omit hP in
/-- The ends of the curtain lie on the circle of the strand beside the loop. -/
theorem actAtom_curtain_back (q : Fin [a, !a].length) :
    D.actAtom T J' ν' hJ' J ν hJ t s hY hX
        (D.toPlanarArcCode.toArcDiagram.holeLoop 0 (Sum.inl q)) =
      Sum.inl (closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
          (Sum.inl ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J'
          ν' hJ') 3))) := by
  show Sum.inl _ = Sum.inl _
  erw [D.worldCircle_curve (withActive (kink b a) T) J' ν' hJ' t hY,
    D.closedCircleOf_hole_end T J ν hJ J' ν' hJ' hY h q]

theorem link_strand_loop_back (hP' : ∀ p,
    (closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t) ((D.kinkImage
        T J ν hJ J' ν' hJ') p)) =
        (closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t) (Sum.inl
        ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J' ν' hJ')
        3))) →
      P (Sum.inl ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J' ν'
          hJ') 1)) p) :
    (D.CircleLink T J' ν' hJ' J ν hJ t s hY hX P) (Sum.inl (closedCircleOf hY
        ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t) (Sum.inl
        ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J' ν' hJ')
        3))))
      (Sum.inl (closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
          (Sum.inl ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J'
          ν' hJ') 1)))) := by
  let q : Fin [a, !a].length := (1 : Fin 2)
  have he : (closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
      ((D.kinkImage T J ν hJ J' ν' hJ') (D.placePoint (withActive (strand a) T) J ν hJ (Sum.inl
      (Sum.inr ⟨0, q⟩))))) =
      closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t) (Sum.inl
          ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J' ν' hJ')
          3)) :=
    (D.closedCircleOf_kinkImage T J ν hJ J' ν' hJ' hY h _).trans
      (D.closedCircleOf_hole_end T J ν hJ J' ν' hJ' hY h q)
  rw [← he]
  exact .trans _ _ _ (D.link_kinkImage_back T J ν hJ J' ν' hJ' hX hY hP _)
    (.symm _ _ (.rel _ _ ⟨_, _, rfl, rfl, _, _, hP' _ he, rfl, rfl⟩))

end Backward

/-- The curtain with a cap on the loop. -/
theorem headEntry_unkinkDisks :
    codeEntry hY hX (D.headEntry T J' ν' hJ' J ν hJ t s (Cob3l.homMk (Cobordism.disks _ _))) =
      pointSurface ℤ (D := (D.composite (withActive (kink b a) T) J' ν' hJ').linkCode) (D' :=
          (D.composite (withActive (strand a) T) J ν hJ).linkCode) hY hX
        ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t) ((D.composite
            (withActive (strand a) T) J ν hJ).stateSet s) fun q p => q = (D.kinkImage T J ν hJ J' ν'
            hJ') p := by
  have hb := D.pieceState_zero_of_kinkAgree T J ν hJ J' ν' hJ' h
  have hP : ∀ p, (fun q p => q = (D.kinkImage T J ν hJ J' ν' hJ') p) ((D.kinkImage T J ν hJ J' ν'
      hJ') p) p := fun p => rfl
  refine D.codeEntry_actCob T J' ν' hJ' J ν hJ t s _ hY hX
    (fun j => (D.pieceState_succ_eq_of_kinkAgree T J ν hJ J' ν' hJ' h j).symm)
    (fun q p => q = (D.kinkImage T J ν hJ J' ν' hJ') p) rfl Finset.univ
    (fun l hl => absurd (Finset.mem_univ l) hl) ?_
    (D.link_curve_back T J ν hJ J' ν' hJ' hX hY h hP)
    (D.link_arcLoop_back T J ν hJ J' ν' hJ' hX hY hP)
    (D.link_pieceLoop_back T J ν hJ J' ν' hJ' hX hY hP)
    (D.link_dart_back T J ν hJ J' ν' hJ' hX hY hP)
    (fun x y hxy => ?_) fun q p e => ?_
  · have h2 : (Finset.univ :
        Finset (((kink b a).smoothing (pieceState (withActive (kink b a) T) t 0)).Loop ⊕
          ((strand a).smoothing (pieceState (withActive (strand a) T) s 0)).Loop)).card ≤ 1 := by
      refine Finset.card_le_one.2 fun x _ y _ => ?_
      rcases x with x | x
      swap
      · exact ((TangleDiagram.isEmpty_strand_loop _).false x).elim
      rcases y with y | y
      swap
      · exact ((TangleDiagram.isEmpty_strand_loop _).false y).elim
      obtain ⟨δ, rfl, hδ⟩ := TangleDiagram.mk_kink_loop hb x
      obtain ⟨δ', rfl, hδ'⟩ := TangleDiagram.mk_kink_loop hb y
      exact congrArg (fun δ => Sum.inl (Sum.inr (Sum.inr δ))) (Subtype.ext (hδ.symm.trans hδ'))
    erw [(kinkDisks_degree hb (pieceState (withActive (strand a) T) s 0)).2.1]
    omega
  · rcases kinkDisks_rel' hb _ 0 hxy with rfl | ⟨q, q', rfl, rfl⟩
    · exact .refl _
    · rw [D.actAtom_curtain_back T J ν hJ J' ν' hJ' hX hY h q,
        D.actAtom_curtain_back T J ν hJ J' ν' hJ' hX hY h q']
      exact .refl _
  · subst e
    exact D.rel_kinkImage_back T J ν hJ J' ν' hJ' hX hY h _ p

/-- The curtain joined to the loop. -/
theorem headEntry_unkinkTube :
    codeEntry hY hX (D.headEntry T J' ν' hJ' J ν hJ t s (Cob3l.homMk
        (Cobordism.ofLabel (fun _ => ()) (fun _ => rfl) (fun _ => rfl)))) =
      labelledSurface
        (joinCircles (closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet
            t) (Sum.inl ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing
            T J' ν' hJ') 1)))
            (closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
                (Sum.inl ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing
                T J' ν' hJ') 3))) ∘
          Sum.map id (D.kinkCircle T J ν hJ J' ν' hJ' hX hY (s := s) (t := t)))
        fun _ => 0 := by
  classical
  have hb := D.pieceState_zero_of_kinkAgree T J ν hJ J' ν' hJ' h
  have ha : ∀ j : Fin d, pieceState (withActive (kink b a) T) t j.succ =
      pieceState (withActive (strand a) T) s j.succ :=
    fun j => (D.pieceState_succ_eq_of_kinkAgree T J ν hJ J' ν' hJ' h j).symm
  let e := D.kinkCircle T J ν hJ J' ν' hJ' hX hY (s := s) (t := t)
  have he : ∀ p, e (closedCircleOf hX ((D.composite (withActive (strand a) T) J ν hJ).stateSet s) p)
      = closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
      ((D.kinkImage T J ν hJ J' ν' hJ') p) :=
    D.kinkCircle_closedCircleOf T J ν hJ J' ν' hJ' hX hY h
  let P := fun q p => q = (D.kinkImage T J ν hJ J' ν' hJ') p ∨
    (q = Sum.inl ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J' ν'
        hJ') 1) ∧
      (closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
          ((D.kinkImage T J ν hJ J' ν' hJ') p)) = closedCircleOf hY ((D.composite
          (withActive (kink b a) T) J' ν' hJ').stateSet t) (Sum.inl
          ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J' ν' hJ')
          3)))
  have hP : ∀ p, P ((D.kinkImage T J ν hJ J' ν' hJ') p) p := fun p => .inl rfl
  have hP' : ∀ p,
      (closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
          ((D.kinkImage T J ν hJ J' ν' hJ') p)) = (closedCircleOf hY
          ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t) (Sum.inl
          ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J' ν' hJ')
          3))) →
        P (Sum.inl ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J'
            ν' hJ') 1)) p :=
    fun p hp => .inr ⟨rfl, hp⟩
  have hstrand := D.link_strand_loop_back T J ν hJ J' ν' hJ' hX hY h hP hP'
  refine D.codeEntry_actCob_eq_labelledSurface T J' ν' hJ' J ν hJ t s _ hY hX ha P _ _ rfl
    (fun q p hqp => ?_) (fun u v huv => ?_)
    (D.link_curve_back T J ν hJ J' ν' hJ' hX hY h hP)
    (D.link_arcLoop_back T J ν hJ J' ν' hJ' hX hY hP)
    (D.link_pieceLoop_back T J ν hJ J' ν' hJ' hX hY hP)
    (D.link_dart_back T J ν hJ J' ν' hJ' hX hY hP)
    (fun x y _ => ?_) (fun q p hqp => ?_) fun x => ?_
  · rcases hqp with rfl | ⟨rfl, hp⟩
    · simp only [Function.comp_apply, Sum.map_inl, Sum.map_inr, joinCircles, Sum.elim_inl,
        Sum.elim_inr, id]
      rw [show D.kinkCircle T J ν hJ J' ν' hJ' hX hY (closedCircleOf hX
          ((D.composite (withActive (strand a) T) J ν hJ).stateSet s) p) = closedCircleOf hY
          ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t) ((D.kinkImage T J ν hJ J'
          ν' hJ') p) from he p]
    · simp only [Function.comp_apply, Sum.map_inl, Sum.map_inr, joinCircles, Sum.elim_inl,
        Sum.elim_inr, id]
      rw [show D.kinkCircle T J ν hJ J' ν' hJ' hX hY (closedCircleOf hX
          ((D.composite (withActive (strand a) T) J ν hJ).stateSet s) p) = closedCircleOf hY
          ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t) ((D.kinkImage T J ν hJ J'
          ν' hJ') p) from he p, hp]
      simp
  · have hup : ∀ w, D.CircleLink T J' ν' hJ' J ν hJ t s hY hX P (Sum.map id Sum.inl w)
        (Sum.inl (joinCircles
            (closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
            (Sum.inl ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T
            J' ν' hJ') 1)))
          (closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t) (Sum.inl
              ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J' ν'
              hJ') 3)))
          (Sum.map id e w))) := by
      intro w
      refine .trans _ (Sum.inl (Sum.elim id e w)) _ ?_ ?_
      · rcases w with C | C
        · exact .refl _
        · obtain ⟨p, rfl⟩ := Canon.UnorientedVirtualTangleDiagram.closedCircleOf_surjective hX C
          refine .symm _ _ ?_
          exact (congrArg (fun C => D.CircleLink T J' ν' hJ' J ν hJ t s hY hX P (Sum.inl C) _)
            (he p).symm).mp (D.link_kinkImage_back T J ν hJ J' ν' hJ' hX hY hP p)
      · have hw : Sum.elim id id (Sum.map id e w) = Sum.elim id e w := by cases w <;> rfl
        unfold joinCircles
        simp only [hw]
        split_ifs with hc
        · rw [hc]
          exact hstrand
        · exact .refl _
    exact .trans _ _ _ (hup u) ((congrArg (fun C => D.CircleLink T J' ν' hJ' J ν hJ t s hY hX P
      (Sum.inl C) (Sum.map id Sum.inl v)) huv.symm).mp (.symm _ _ (hup v)))
  · suffices ∀ x, D.CircleLink T J' ν' hJ' J ν hJ t s hY hX P
        (D.actAtom T J' ν' hJ' J ν hJ t s hY hX (D.toPlanarArcCode.toArcDiagram.holeLoop 0 x))
        (Sum.inl (closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
            (Sum.inl ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T
            J' ν' hJ') 1))))
      from .trans _ _ _ (this x) (.symm _ _ (this y))
    rintro (q | l | l)
    · rw [D.actAtom_curtain_back T J ν hJ J' ν' hJ' hX hY h q]
      exact hstrand
    · show D.CircleLink T J' ν' hJ' J ν hJ t s hY hX P (Sum.inl _) _
      erw [D.worldCircle_kinkLoop T J ν hJ J' ν' hJ' hY h l]
      exact .refl _
    · exact ((TangleDiagram.isEmpty_strand_loop _).false l).elim
  · rcases hqp with rfl | ⟨rfl, hp⟩
    · exact D.rel_kinkImage_back T J ν hJ J' ν' hJ' hX hY h _ p
    · obtain ⟨l⟩ : Nonempty
          ((kink b a).smoothing (pieceState (withActive (kink b a) T) t 0)).Loop :=
        Fintype.card_pos_iff.1 (by
          erw [hb, TangleDiagram.card_kink_loop b]; exact one_pos)
      exact D.rel_unkinkTube T J ν hJ J' ν' hJ' hX hY h _ l (fun _ => rfl) hp
  · refine D.actCob_genus T J' ν' hJ' J ν hJ t s _ ha rfl ∅
      (fun l _ => ⟨Sum.inl (0 : Fin 2), Sum.inl_ne_inr, rfl⟩) ?_ x
    erw [(kinkTube_degree hb (pieceState (withActive (strand a) T) s 0)).2]
    simp

/-- The curtain with a punctured torus on the loop. -/
theorem headEntry_unkinkHandle :
    codeEntry hY hX (D.headEntry T J' ν' hJ' J ν hJ t s
        (Cob3l.homMk (Cobordism.disksOfGenus _ _ 1))) =
      labelledSurface (Sum.elim id (D.kinkCircle T J ν hJ J' ν' hJ' hX hY (s := s) (t := t)))
        fun C =>
          if C = closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
              (Sum.inl ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T
              J' ν' hJ') 1))
            then 1 else 0 := by
  classical
  have hb := D.pieceState_zero_of_kinkAgree T J ν hJ J' ν' hJ' h
  have ha : ∀ j : Fin d, pieceState (withActive (kink b a) T) t j.succ =
      pieceState (withActive (strand a) T) s j.succ :=
    fun j => (D.pieceState_succ_eq_of_kinkAgree T J ν hJ J' ν' hJ' h j).symm
  have hP : ∀ p, (fun q p => q = (D.kinkImage T J ν hJ J' ν' hJ') p) ((D.kinkImage T J ν hJ J' ν'
      hJ') p) p := fun p => rfl
  let e := D.kinkCircle T J ν hJ J' ν' hJ' hX hY (s := s) (t := t)
  set cL := closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
      (Sum.inl ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J' ν'
      hJ') 1)) with hcL
  have he : ∀ p, e (closedCircleOf hX ((D.composite (withActive (strand a) T) J ν hJ).stateSet s) p)
      = closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t)
      ((D.kinkImage T J ν hJ J' ν' hJ') p) :=
    D.kinkCircle_closedCircleOf T J ν hJ J' ν' hJ' hX hY h
  have hR : ∀ q p, (fun q p => q = (D.kinkImage T J ν hJ J' ν' hJ') p) q p →
      Sum.elim id e (Sum.inl
          (closedCircleOf hY ((D.composite (withActive (kink b a) T) J' ν' hJ').stateSet t) q)) =
          Sum.elim id e (Sum.inr
          (closedCircleOf hX ((D.composite (withActive (strand a) T) J ν hJ).stateSet s) p)) := by
    rintro q p rfl
    exact (he p).symm
  obtain ⟨l⟩ : Nonempty ((kink b a).smoothing (pieceState (withActive (kink b a) T) t 0)).Loop :=
    Fintype.card_pos_iff.1 (by erw [hb, TangleDiagram.card_kink_loop b]; exact one_pos)
  set C₀ := Cobordism.disksOfGenus ((kink b a).smoothing (pieceState (withActive (kink b a) T) t 0))
    ((strand a).smoothing (pieceState (withActive (strand a) T) s 0)) 1
  have hlocal : ∀ x y, C₀.rel.r x y → D.CircleLink T J' ν' hJ' J ν hJ t s hY hX
      (fun q p => q = (D.kinkImage T J ν hJ J' ν' hJ') p)
      (D.actAtom T J' ν' hJ' J ν hJ t s hY hX (D.toPlanarArcCode.toArcDiagram.holeLoop 0 x))
      (D.actAtom T J' ν' hJ' J ν hJ t s hY hX
        (D.toPlanarArcCode.toArcDiagram.holeLoop 0 y)) := by
    intro x y hxy
    rcases kinkDisks_rel' hb _ 1 hxy with rfl | ⟨q, q', rfl, rfl⟩
    · exact .refl _
    · rw [D.actAtom_curtain_back T J ν hJ J' ν' hJ' hX hY h q,
        D.actAtom_curtain_back T J ν hJ J' ν' hJ' hX hY h q']
      exact .refl _
  let u₀ := D.toPlanarArcCode.toArcDiagram.holeLoop
    (O := fun j => (withActive (kink b a) T j).smoothing (pieceState (withActive (kink b a) T) t j))
    (O' := fun j => (withActive (strand a) T j).smoothing
      (pieceState (withActive (strand a) T) s j))
    0 (Sum.inr (Sum.inl l))
  have hu₀ : D.actCircle T J' ν' hJ' J ν hJ t s hY hX u₀ = Sum.inl cL :=
    congrArg Sum.inl (D.worldCircle_kinkLoop T J ν hJ J' ν' hJ' hY h l)
  have hsingle : ∀ y, Sum.elim id e (D.actCircle T J' ν' hJ' J ν hJ t s hY hX y) = cL →
      y = u₀ := by
    intro y hy
    refine D.actCircle_injective T J' ν' hJ' J ν hJ t s hY hX (Eq.trans ?_ hu₀.symm)
    rcases hc : D.actCircle T J' ν' hJ' J ν hJ t s hY hX y with C | C <;> rw [hc] at hy
    · exact congrArg Sum.inl hy
    · exact absurd hy (D.kinkCircle_ne T J ν hJ J' ν' hJ' hX hY h C)
  refine D.codeEntry_actCob_eq_labelledSurface T J' ν' hJ' J ν hJ t s C₀ hY hX ha
    (fun q p => q = (D.kinkImage T J ν hJ J' ν' hJ') p) _ _ rfl hR ?_
    (D.link_curve_back T J ν hJ J' ν' hJ' hX hY h hP)
    (D.link_arcLoop_back T J ν hJ J' ν' hJ' hX hY hP)
    (D.link_pieceLoop_back T J ν hJ J' ν' hJ' hX hY hP)
    (D.link_dart_back T J ν hJ J' ν' hJ' hX hY hP)
    hlocal (fun q p e' => ?_) fun x => ?_
  · have hlink : ∀ u, D.CircleLink T J' ν' hJ' J ν hJ t s hY hX (fun q p => q = (D.kinkImage T J ν
      hJ J' ν' hJ') p)
        (Sum.map id Sum.inl u) (Sum.inl (Sum.elim id e u)) := by
      rintro (C | C)
      · exact .refl _
      · obtain ⟨p, rfl⟩ := Canon.UnorientedVirtualTangleDiagram.closedCircleOf_surjective hX C
        exact .symm _ _ (.rel _ _ ⟨_, _, rfl, rfl, _, p, rfl, (he p).symm, rfl⟩)
    intro u v huv
    exact .trans _ _ _ (hlink u) (huv ▸ .symm _ _ (hlink v))
  · subst e'
    exact D.rel_kinkImage_back T J ν hJ J' ν' hJ' hX hY h C₀ p
  · have hgen₀ : C₀.genus (Sum.inr (Sum.inl l)) = 1 := rfl
    rw [D.actCob_genus_handle T J' ν' hJ' J ν hJ t s C₀ ha rfl (Sum.inl l) ?_ ?_ ?_ ?_ x, hgen₀]
    · refine if_congr ⟨fun hx => ?_, hsingle x⟩ rfl rfl
      subst hx
      erw [hu₀]
      rfl
    · intro l' hl'
      rcases l' with l' | l'
      · refine absurd (congrArg Sum.inl ?_) hl'
        obtain ⟨δ, rfl, hδ⟩ := TangleDiagram.mk_kink_loop hb l'
        obtain ⟨δ', rfl, hδ'⟩ := TangleDiagram.mk_kink_loop hb l
        exact congrArg (fun δ => Sum.inr (Sum.inr δ)) (Subtype.ext (hδ.symm.trans hδ'))
      · exact ((TangleDiagram.isEmpty_strand_loop _).false l').elim
    · intro p hp
      rcases kinkDisks_rel' hb _ 1 hp with rfl | ⟨q, q', e', -⟩
      · rfl
      · exact absurd e' Sum.inr_ne_inl
    · erw [(kinkDisks_degree hb (pieceState (withActive (strand a) T) s 0)).2.2.2, hgen₀]
      norm_num
    · intro y hy
      refine hsingle y (Eq.trans ?_ ((congrArg (Sum.elim id e) hu₀).trans rfl))
      exact (D.label_eq_of_circleLink T J' ν' hJ' J ν hJ t s hY hX hR
        (D.circleLink_of_rel T J' ν' hJ' J ν hJ t s C₀ hY hX ha (fun q p => q = (D.kinkImage T J ν
            hJ J' ν' hJ') p)
          (D.link_curve_back T J ν hJ J' ν' hJ' hX hY h hP)
          (D.link_arcLoop_back T J ν hJ J' ν' hJ' hX hY hP)
          (D.link_pieceLoop_back T J ν hJ J' ν' hJ' hX hY hP)
          (D.link_dart_back T J ν hJ J' ν' hJ' hX hY hP) hlocal _ _ hy)).symm

end BarNatan.OrientedPlanarArcCode
