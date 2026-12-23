/-
A second move in a hole, read between the codes of the two composites.
-/
import Canon.Bridge.Proofs.BarNatan.BigonPoints
import Canon.Bridge.Proofs.BarNatan.StepReading
import Canon.Bridge.Proofs.BarNatan.StepValue

/-!
# The two readings of a second move in a hole

The second move on the renumbered codes, dressed by the renumbering, has the relations of the
step of records in a hole, its points lie off the bigon and it keeps the colours on the left.

## Main definitions and results

* `BarNatan.OrientedPlanarArcCode.bigonReading`, `bigonReadingInv`: the two dressed steps;
* `BarNatan.OrientedPlanarArcCode.underlies_bigonReading`, `underlies_bigonReadingInv`;
* `BarNatan.OrientedPlanarArcCode.compat_bigonReading`, `compat_bigonReadingInv`.
-/

noncomputable section

namespace Canon.LinkDiagram

/-- Slots on one component stay on one component in a renumbered code. -/
theorem componentOf_renumber_of_throughSetoid (E : LinkDiagram) {m : ℕ}
    {σ : Fin E.numCrossings ≃ Fin m} {x y : Fin E.numCrossings × Fin 4}
    (h : E.throughSetoid Finset.univ x y) :
    (E.renumber σ).componentOf (Prod.map σ id x) =
      (E.renumber σ).componentOf (Prod.map σ id y) := by
  induction h with
  | rel u v huv =>
    refine (UnorientedDiagram.componentOf_eq_iff _).2 ?_
    rcases huv with rfl | rfl
    · exact .rel _ _ (.inl (renumber_edge σ u))
    · exact .rel _ _ (.inr (by simp [UnorientedDiagram.passThrough, UnorientedDiagram.opposite,
        Prod.map]))
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end Canon.LinkDiagram

namespace BarNatan.OrientedPlanarArcCode

open ArcDiagram
open Canon.LinkHomology (MarkedPoint SameThrough markedCircle DressedStep identityRelabelling
  newCrossing oldCrossing ReidemeisterMove)
open Canon.UnorientedVirtualTangleDiagram (closedCircleOf)

section Generic

variable {d : ℕ} {ss : Fin d → List Bool} (D : OrientedPlanarArcCode (Fin d) ss [])
  (P : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ} (J : D.PieceRegion P → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop P)) ≃ D.SeamLoop P) (hJ : D.IsRegionGluing P J)

/-- The colour on the left at the place of a dart is that of its slot. -/
theorem leftColour_placePoint_dart (i : Fin d) (k : Fin (P i).numCrossings) (p : Fin 4) :
    (D.composite P J ν hJ).leftColour (D.placePoint P J ν hJ (Sum.inr ⟨i, Sum.inr ⟨k, p⟩⟩)) =
      (D.composite P J ν hJ).leftColour
        (Sum.inl ((D.composite P J ν hJ).dartSlot (finSigmaFinEquiv ⟨i, k⟩) p)) := by
  unfold placePoint
  rcases substEndOf_substIncl D.toPlanarArcCode.toArcDiagram (fun i => (P i).arcs)
      (Sum.inr ⟨⟨i, k⟩, p⟩) with h | h <;> erw [h]
  · rfl
  · rcases hx : (D.toPlanarArcCode.toArcDiagram.subst fun i => (P i).arcs).pair
        (Sum.inr ⟨⟨i, k⟩, p⟩) with q | ⟨y, q⟩
    · exact q.elim0
    · have he := D.edge_dartSlot_subst P J ν hJ hx
      refine Eq.trans ?_ ((D.composite P J ν hJ).isLeftColouring_leftColour.edge _)
      exact congrArg (fun z => (D.composite P J ν hJ).leftColour (Sum.inl z)) he.symm

/-- The circle at the place of a dart is that of its slot. -/
theorem closedCircleOf_placePoint_dart (hX : (D.composite P J ν hJ).linkTangle.IsPlanar)
    (s : (D.composite P J ν hJ).State) (i : Fin d) (k : Fin (P i).numCrossings) (p : Fin 4) :
    closedCircleOf hX ((D.composite P J ν hJ).stateSet s)
        (D.placePoint P J ν hJ (Sum.inr ⟨i, Sum.inr ⟨k, p⟩⟩)) =
      closedCircleOf hX ((D.composite P J ν hJ).stateSet s)
        (Sum.inl ((D.composite P J ν hJ).dartSlot (finSigmaFinEquiv ⟨i, k⟩) p)) := by
  rw [← D.loopCircleEquiv_placeLoop, D.placeLoop_dart]
  exact OrientedTangleDiagram.loopCircleEquiv_dartLoop _ hX s _ p

end Generic

section Hole

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (h : HoleRetraction L L')
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- A slot is that of a dart outside the hole exactly when the darts are. -/
theorem slotDart_crossIncl_iff
    (x : Fin (D.composite (withActive L T) J ν hJ).numCrossings × Fin 4)
    (y : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings × Fin 4) :
    ((OrientedTangleDiagram.toPD (D.composite (withActive L' T) J' ν' hJ')).slotDart
          (OrientedTangleDiagram.toOrientation (D.composite (withActive L' T) J' ν' hJ')) y).1 =
        D.crossIncl h T J ν hJ J' ν' hJ'
          ((OrientedTangleDiagram.toPD (D.composite (withActive L T) J ν hJ)).slotDart
            (OrientedTangleDiagram.toOrientation (D.composite (withActive L T) J ν hJ)) x).1 ∧
      ((OrientedTangleDiagram.toPD (D.composite (withActive L' T) J' ν' hJ')).slotDart
          (OrientedTangleDiagram.toOrientation (D.composite (withActive L' T) J' ν' hJ')) y).2 =
        ((OrientedTangleDiagram.toPD (D.composite (withActive L T) J ν hJ)).slotDart
          (OrientedTangleDiagram.toOrientation (D.composite (withActive L T) J ν hJ)) x).2 ↔
      y.1 = D.crossIncl h T J ν hJ J' ν' hJ' x.1 ∧ y.2 = x.2 := by
  obtain ⟨⟨k, p⟩, rfl⟩ : ∃ u : Fin (D.composite (withActive L T) J ν hJ).numCrossings × Fin 4,
      (D.composite (withActive L T) J ν hJ).dartSlot u.1 u.2 = x :=
    ⟨(OrientedTangleDiagram.toPD (D.composite (withActive L T) J ν hJ)).slotDart
        (OrientedTangleDiagram.toOrientation (D.composite (withActive L T) J ν hJ)) x,
      Equiv.symm_apply_apply _ x⟩
  obtain ⟨⟨k', p'⟩, rfl⟩ : ∃ u : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings × Fin 4,
      (D.composite (withActive L' T) J' ν' hJ').dartSlot u.1 u.2 = y :=
    ⟨(OrientedTangleDiagram.toPD (D.composite (withActive L' T) J' ν' hJ')).slotDart
        (OrientedTangleDiagram.toOrientation (D.composite (withActive L' T) J' ν' hJ')) y,
      Equiv.symm_apply_apply _ y⟩
  erw [OrientedTangleDiagram.slotDart_dartSlot, OrientedTangleDiagram.slotDart_dartSlot]
  have hd := D.dartSlot_crossIncl h T J ν hJ J' ν' hJ' k p
  constructor
  · intro e
    obtain ⟨rfl, rfl⟩ : k' = D.crossIncl h T J ν hJ J' ν' hJ' k ∧ p' = p := e
    erw [hd]
    exact ⟨rfl, rfl⟩
  · intro e
    have h' : (D.composite (withActive L' T) J' ν' hJ').dartSlot k' p' =
        (D.composite (withActive L' T) J' ν' hJ').dartSlot
          (D.crossIncl h T J ν hJ J' ν' hJ' k) p := by
      erw [hd]
      exact Prod.ext e.1 e.2
    have h'' := congrArg ((OrientedTangleDiagram.toPD
      (D.composite (withActive L' T) J' ν' hJ')).slotDart
        (OrientedTangleDiagram.toOrientation (D.composite (withActive L' T) J' ν' hJ'))) h'
    erw [OrientedTangleDiagram.slotDart_dartSlot, OrientedTangleDiagram.slotDart_dartSlot] at h''
    exact Prod.ext_iff.1 h''

end Hole

variable {d : ℕ} {ss : Fin d → List Bool} {a c : Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, c, !c, !a] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (OrientedTangleDiagram.parallel a c) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.parallel a c) T))) ≃
    D.SeamLoop (withActive (OrientedTangleDiagram.parallel a c) T))
  (hJ : D.IsRegionGluing (withActive (OrientedTangleDiagram.parallel a c) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (OrientedTangleDiagram.bigon a c) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.bigon a c) T))) ≃
    D.SeamLoop (withActive (OrientedTangleDiagram.bigon a c) T))
  (hJ' : D.IsRegionGluing (withActive (OrientedTangleDiagram.bigon a c) T) J')

/-- The removal of the bigon, after the renumbering that puts it last. -/
def bigonReading :
    DressedStep (D.bigonComposite T J' ν' hJ').linkCode (D.flatComposite T J ν hJ).linkCode :=
  ⟨D.bigonCode T J ν hJ J' ν' hJ', (D.flatComposite T J ν hJ).linkCode,
    (D.bigonComposite T J' ν' hJ').linkCode.renumberRelabelling
      (D.bigonLast T J ν hJ J' ν' hJ'),
    .unmove (.two (D.bigonTwoData T J ν hJ J' ν' hJ')), identityRelabelling _⟩

/-- The creation of the bigon, before the renumbering that puts it first again. -/
def bigonReadingInv :
    DressedStep (D.flatComposite T J ν hJ).linkCode (D.bigonComposite T J' ν' hJ').linkCode :=
  ⟨(D.flatComposite T J ν hJ).linkCode, D.bigonCode T J ν hJ J' ν' hJ',
    identityRelabelling _, .move (.two (D.bigonTwoData T J ν hJ J' ν' hJ')),
    (D.bigonComposite T J' ν' hJ').linkCode.renumberRelabellingBack
      (D.bigonLast T J ν hJ J' ν' hJ')⟩

/-- The crossings kept by the move are those kept in the composite. -/
theorem bigonLast_symm_old (k : Fin (D.flatComposite T J ν hJ).numCrossings) :
    (D.bigonLast T J ν hJ J' ν' hJ').symm ((D.bigonTwoData T J ν hJ J' ν' hJ').old k) =
      D.keptCrossing T J ν hJ J' ν' hJ' k :=
  (Equiv.symm_apply_eq _).2 (D.bigonLast_keptCrossing T J ν hJ J' ν' hJ' k).symm

/-- A free circle stays free exactly when it avoids the hole. -/
theorem freeCircle_eq_inr_iff (k : Fin (D.flatComposite T J ν hJ).arcs.loops)
    (l : Fin (D.bigonComposite T J' ν' hJ').arcs.loops) :
    (D.bigonTwoData T J ν hJ J' ν' hJ').freeCircle k = Sum.inr l ↔
      k = D.circleIncl (bigonRetraction a c) T J ν hJ J' ν' hJ' l := by
  show D.renumberedPoint T J ν hJ J' ν' hJ' (D.loopPoint T J ν hJ J' ν' hJ' k) = _ ↔ _
  rcases D.loopPoint_spec T J ν hJ J' ν' hJ' k with ⟨n', hn', hz⟩ | ⟨q, x, hq, hx, hz⟩ <;> rw [hz]
  · refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [← hn', show n' = l from Sum.inr_injective e]
    · rw [D.circleIncl_injective (bigonRetraction a c) T J ν hJ J' ν' hJ' (hn'.trans e)]
      rfl
  · refine iff_of_false Sum.inl_ne_inr fun e => ?_
    subst e
    exact Sum.inl_ne_inr (hx.symm.trans
      ((D.placePoint_holeIncl_inr_iff (bigonRetraction a c) T J ν hJ J' ν' hJ'
        (holePlace T (OrientedTangleDiagram.parallel a c) q) l).2 hq))

/-- Components of the renumbered code, read on the composite. -/
theorem onComponent_renumberedPoint_iff
    (p : MarkedPoint (D.bigonComposite T J' ν' hJ').linkCode.toUnorientedDiagram)
    (y : Fin (D.bigonComposite T J' ν' hJ').numCrossings × Fin 4) :
    (D.bigonCode T J ν hJ J' ν' hJ').OnComponent (D.renumberedPoint T J ν hJ J' ν' hJ' p)
        (D.bigonLast T J ν hJ J' ν' hJ' y.1, y.2) ↔
      SameThrough (D.bigonComposite T J' ν' hJ').linkCode.toUnorientedDiagram Finset.univ p
        (Sum.inl y) := by
  constructor
  · rintro ⟨z, hz, hy⟩
    rcases p with x | k
    · obtain rfl := Sum.inl_injective hz
      exact D.sameThrough_of_componentOf_bigonCode T J ν hJ J' ν' hJ'
        ((Canon.UnorientedDiagram.componentOf_eq_iff _).2
          ((Canon.UnorientedDiagram.mem_closureUnder_opposite_iff _ _).1 hy))
    · exact absurd hz Sum.inr_ne_inl
  · rintro (rfl | ⟨x, y', rfl, hy', hxy⟩)
    · exact ⟨_, rfl, (Canon.UnorientedDiagram.mem_closureUnder_opposite_iff _ _).2 (.refl _)⟩
    · obtain rfl := Sum.inl_injective hy'
      exact ⟨_, rfl, (Canon.UnorientedDiagram.mem_closureUnder_opposite_iff _ _).2
        ((Canon.UnorientedDiagram.componentOf_eq_iff _).1
          (Canon.LinkDiagram.componentOf_renumber_of_throughSetoid _ hxy))⟩

/-- A free circle has come to lie on the strands at which its point lies. -/
theorem loopOnStrand_iff_loopPoint (k : Fin (D.flatComposite T J ν hJ).arcs.loops)
    (y : Fin (D.bigonComposite T J' ν' hJ').numCrossings × Fin 4) :
    D.toPlanarArcCode.toArcDiagram.LoopOnStrand (pieces (OrientedTangleDiagram.parallel a c) T)
        (pieces (OrientedTangleDiagram.bigon a c) T) ν true k
        ((OrientedTangleDiagram.toPD (D.bigonComposite T J' ν' hJ')).slotDart
          (OrientedTangleDiagram.toOrientation (D.bigonComposite T J' ν' hJ')) y) ↔
      (D.bigonCode T J ν hJ J' ν' hJ').OnComponent
        ((D.bigonTwoData T J ν hJ J' ν' hJ').freeCircle k)
        (D.bigonLast T J ν hJ J' ν' hJ' y.1, y.2) := by
  refine (D.loopOnStrand_hole_iff (bigonRetraction a c) T J ν hJ J' ν' hJ' k y).trans
    (Iff.trans ?_ (D.onComponent_renumberedPoint_iff T J ν hJ J' ν' hJ'
      (D.loopPoint T J ν hJ J' ν' hJ' k) y).symm)
  constructor
  · rintro ⟨u, hu, hy⟩
    rcases D.loopPoint_spec T J ν hJ J' ν' hJ' k with ⟨n', hn', hz⟩ | ⟨q, x, hq, hx, hz⟩
    · rw [hz]
      rwa [(D.placePoint_holeIncl_inr_iff (bigonRetraction a c) T J ν hJ J' ν' hJ' u n').2
        (hu.trans (congrArg Sum.inr hn'.symm))] at hy
    · rw [hz, ← hx]
      refine SameThrough.trans ?_ hy
      obtain ⟨γ, rfl⟩ := D.exists_seam_of_placePoint_eq_inr
        (withActive (OrientedTangleDiagram.parallel a c) T) J ν hJ hu
      have hrel := D.placeRel_holeIncl (bigonRetraction a c) T (Finset.mem_univ _)
        (D.placeRel_of_curve (Quotient.exact
          (((D.placePoint_eq_seam_iff _ J ν hJ _ γ).1 hq).trans
            ((D.placePoint_eq_seam_iff _ J ν hJ u γ).1 hu).symm)))
      rw [D.placeRel_iff (withActive (OrientedTangleDiagram.bigon a c) T) J' ν' hJ',
        crossingsIn_univ] at hrel
      exact hrel
  · intro hy
    rcases D.loopPoint_spec T J ν hJ J' ν' hJ' k with ⟨n', hn', hz⟩ | ⟨q, x, hq, hx, hz⟩ <;>
      rw [hz] at hy
    · rcases hy with h | ⟨_, _, h, -⟩ <;> exact absurd h Sum.inr_ne_inl
    · rw [← hx] at hy
      exact ⟨holePlace T (OrientedTangleDiagram.parallel a c) q, hq, hy⟩

/-- The removal has the relations of the step. -/
theorem underlies_bigonReading :
    (D.bigonReading T J ν hJ J' ν' hJ').Underlies
      (MovieStep.act D (LocalStep.r2 a c) T J' ν' hJ' J ν hJ).toKnot := by
  refine ⟨rfl, fun x y => ?_, fun l k => ?_, fun l y => ?_, fun x k => ?_⟩
  · refine (D.actDart_hole_back_iff (bigonRetraction a c) T J ν hJ J' ν' hJ' _ _).trans ?_
    have hiff := D.slotDart_crossIncl_iff (bigonRetraction a c) T J ν hJ J' ν' hJ' y x
    refine Iff.trans ?_ (and_congr (DressedStep.stepRel_crossing_iff _ _ _).symm Iff.rfl)
    refine (Iff.trans ?_ hiff).trans ?_
    · exact and_congr Iff.rfl eq_comm
    · refine and_congr ⟨fun e => ⟨y.1, ?_, rfl⟩, ?_⟩ eq_comm
      · show D.bigonLast T J ν hJ J' ν' hJ' x.1 = _
        rw [e]
        exact D.bigonLast_keptCrossing T J ν hJ J' ν' hJ' y.1
      · rintro ⟨e, he, he'⟩
        change e = y.1 at he'
        subst he'
        exact ((Equiv.eq_symm_apply _).2 he).trans
          (D.bigonLast_symm_old T J ν hJ J' ν' hJ' y.1)
  · refine (D.actLoop_hole_back_iff (bigonRetraction a c) T J ν hJ J' ν' hJ' l k).trans ?_
    refine Iff.trans ?_ (DressedStep.stepRel_circle_iff _ _ _).symm
    refine (D.freeCircle_eq_inr_iff T J ν hJ J' ν' hJ' k l).symm.trans ⟨fun e => ⟨k, e, rfl⟩, ?_⟩
    rintro ⟨j, hj, rfl⟩
    exact hj
  · refine iff_of_false
      (D.not_loopOnStrand_hole_back (bigonRetraction a c) T J ν hJ J' ν' hJ' l y) ?_
    refine fun hs => ?_
    obtain ⟨_, h, -⟩ := (DressedStep.stepRel_circleSlot_iff _ _ _).1 hs
    exact h
  · refine (D.loopOnStrand_iff_loopPoint T J ν hJ J' ν' hJ' k x).trans ⟨fun h => ?_, ?_⟩
    · exact .inl ⟨k, .inr ⟨_, rfl, h⟩, rfl⟩
    · rintro (⟨j, (⟨_, h, -⟩ | ⟨d, rfl, hj⟩), rfl⟩ | ⟨_, _, h⟩)
      · exact h.elim
      · exact hj
      · exact h.elim

/-- The creation has the relations of the step. -/
theorem underlies_bigonReadingInv :
    (D.bigonReadingInv T J ν hJ J' ν' hJ').Underlies
      (MovieStep.act D (LocalStep.r2Inv a c) T J ν hJ J' ν' hJ').toKnot := by
  refine ⟨rfl, fun x y => ?_, fun k l => ?_, fun k y => ?_, fun x l => ?_⟩
  · refine (D.actDart_hole_iff (bigonRetraction a c) T J ν hJ J' ν' hJ' _ _).trans ?_
    refine (D.slotDart_crossIncl_iff (bigonRetraction a c) T J ν hJ J' ν' hJ' x y).trans ?_
    refine Iff.trans ?_ (and_congr (DressedStep.stepRel_crossing_iff _ _ _).symm Iff.rfl)
    refine and_congr ⟨fun e => ⟨_, rfl, ?_⟩, ?_⟩ Iff.rfl
    · exact (D.bigonLast_symm_old T J ν hJ J' ν' hJ' x.1).trans e.symm
    · rintro ⟨e, rfl, he⟩
      exact he.symm.trans (D.bigonLast_symm_old T J ν hJ J' ν' hJ' x.1)
  · refine (D.actLoop_hole_iff (bigonRetraction a c) T J ν hJ J' ν' hJ' k l).trans ?_
    refine Iff.trans ?_ (DressedStep.stepRel_circle_iff _ _ _).symm
    refine (D.freeCircle_eq_inr_iff T J ν hJ J' ν' hJ' k l).symm.trans ⟨fun e => ⟨l, e, rfl⟩, ?_⟩
    rintro ⟨j, hj, rfl⟩
    exact hj
  · refine (D.loopOnStrand_iff_loopPoint T J ν hJ J' ν' hJ' k y).trans ?_
    refine Iff.trans ?_ (DressedStep.stepRel_circleSlot_iff _ _ _).symm
    refine ⟨fun h => ⟨_, h, Equiv.symm_apply_apply _ _⟩, ?_⟩
    rintro ⟨e, he, hy⟩
    rwa [show D.bigonLast T J ν hJ J' ν' hJ' y.1 = e from
      ((Equiv.symm_apply_eq _).1 hy).symm]
  · refine iff_of_false
      (D.not_loopOnStrand_hole_back (bigonRetraction a c) T J ν hJ J' ν' hJ' l x) ?_
    rintro (⟨_, (⟨_, h, -⟩ | ⟨_, -, h⟩), -⟩ | ⟨_, -, h⟩) <;> exact h

/-- The points that follow the free circles are off the bigon. -/
theorem hasOuterPoints_bigonReading :
    (D.bigonReading T J ν hJ J' ν' hJ').HasOuterPoints :=
  fun k x hx => D.bigonTwoData_outer T J ν hJ J' ν' hJ' k x hx

/-- The points that follow the free circles are off the bigon. -/
theorem hasOuterPoints_bigonReadingInv :
    (D.bigonReadingInv T J ν hJ J' ν' hJ').HasOuterPoints :=
  fun k x hx => D.bigonTwoData_outer T J ν hJ J' ν' hJ' k x hx

/-- The renumbered code is planar with the composite. -/
theorem isPlanar_bigonCode (hX : (D.bigonComposite T J' ν' hJ').linkTangle.IsPlanar) :
    (Canon.VirtualTangleDiagram.ofLinkDiagram (D.bigonCode T J ν hJ J' ν' hJ')).IsPlanar :=
  (Canon.UnorientedVirtualTangleDiagram.isPlanar_toUnorientedDiagram
    (C := (Canon.VirtualTangleDiagram.ofLinkDiagram
      (D.bigonCode T J ν hJ J' ν' hJ')).toUnorientedVirtualTangleDiagram)).1
    ((Canon.UnorientedDiagram.IsIso.isPlanar_iff
      (D := (D.bigonComposite T J' ν' hJ').linkCode.toUnorientedDiagram)
      (D' := (D.bigonCode T J ν hJ J' ν' hJ').toUnorientedDiagram)
      ⟨rfl, D.bigonLast T J ν hJ J' ν' hJ', fun _ => false, fun x => by
        simp only [Bool.false_eq_true, if_false, add_zero]
        exact (Canon.LinkDiagram.renumber_edge _ x).symm⟩).1
      (Canon.LinkHomology.isPlanar_of_ofLinkDiagram hX))

/-- The colours on the left agree away from the bigon. -/
theorem compat_bigonTwoData (hX : (D.bigonComposite T J' ν' hJ').linkTangle.IsPlanar)
    (c₂ : MarkedPoint (D.bigonCode T J ν hJ J' ν' hJ').toUnorientedDiagram → Bool)
    (hc₂ : ∀ p, c₂ (D.renumberedPoint T J ν hJ J' ν' hJ' p) =
      (D.bigonComposite T J' ν' hJ').leftColour p) :
    (ReidemeisterMove.two (D.bigonTwoData T J ν hJ J' ν' hJ')).Compat
      (D.flatComposite T J ν hJ).leftColour c₂ := by
  set σ := D.bigonLast T J ν hJ J' ν' hJ'
  refine ⟨fun x => ?_, fun k q hq hout => ?_⟩
  · rw [← D.leftColour_keptPoint T J ν hJ J' ν' hJ' (Sum.inl x), ← hc₂]
    exact congrArg (fun z => c₂ (Sum.inl z))
      (Prod.ext (D.bigonLast_keptCrossing T J ν hJ J' ν' hJ' x.1).symm rfl)
  obtain ⟨p, rfl⟩ : ∃ p, D.renumberedPoint T J ν hJ J' ν' hJ' p = q := by
    rcases q with ⟨e, u⟩ | e
    · exact ⟨Sum.inl (σ.symm e, u), congrArg Sum.inl (Prod.ext (σ.apply_symm_apply e) rfl)⟩
    · exact ⟨Sum.inr e, rfl⟩
  rw [hc₂]
  let B : Finset (Fin (D.bigonComposite T J' ν' hJ').numCrossings) :=
    {D.bigonCorner T J' ν' hJ' 1}
  have hB : ({(D.bigonTwoData T J ν hJ J' ν' hJ').crossingB} :
      Finset (Fin (D.bigonCode T J ν hJ J' ν' hJ').numCrossings)) = B.image σ := by
    rw [Finset.image_singleton]
    exact congrArg (fun e => ({e} : Finset _)) (D.bigonLast_corner T J ν hJ J' ν' hJ' 1).symm
  let a' : (D.bigonComposite T J' ν' hJ').State := fun e => decide (e ∈ B)
  have ha' : (D.bigonComposite T J' ν' hJ').stateSet a' = B := by
    ext e
    simp [a']
  have hps : pieceState (withActive (OrientedTangleDiagram.bigon a c) T) a' 0 =
      (![false, true] : Fin 2 → Bool) := by
    funext e
    show decide (D.bigonCorner T J' ν' hJ' e ∈ B) = _
    have key : ∀ e : Fin 2, e = 0 ∨ e = 1 := by decide
    rcases key e with rfl | rfl
    · refine decide_eq_false fun h => ?_
      have := eq_of_heq (Sigma.mk.inj (finSigmaFinEquiv.injective (Finset.mem_singleton.1 h))).2
      exact absurd this (show ¬(0 : Fin 2) = 1 by decide)
    · exact decide_eq_true (Finset.mem_singleton_self _)
  have hS := D.isPlanar_bigonCode T J ν hJ J' ν' hJ' hX
  have hq0 := hq
  rw [hB] at hq
  rcases p with x | e
  swap
  · have he : D.renumberedPoint T J ν hJ J' ν' hJ' (D.loopPoint T J ν hJ J' ν' hJ' k) =
        Sum.inr e := (Canon.LinkHomology.markedCircle_inr_eq_iff _).1 hq
    rw [(D.freeCircle_eq_inr_iff T J ν hJ J' ν' hJ' k e).1 he]
    exact D.leftColour_circleIncl T J ν hJ J' ν' hJ' e
  have hcirc := (D.markedCircle_renumberedPoint_iff T J ν hJ J' ν' hJ' hX hS B _ _).1 hq
  obtain ⟨i, kc, pt, rfl⟩ := D.exists_dart_eq (withActive (OrientedTangleDiagram.bigon a c) T)
    J' ν' hJ' x
  cases i using Fin.cases with
  | succ j =>
    exfalso
    refine ((D.bigonTwoData T J ν hJ J' ν' hJ').freeCircle_range _).1 ⟨k, rfl⟩
      (finSigmaFinEquiv
        (⟨j.succ, kc⟩ : Σ i, Fin (withActive (OrientedTangleDiagram.parallel a c) T
            i).numCrossings))
      ((D.bigonComposite T J' ν' hJ').dartSlot
        (finSigmaFinEquiv (⟨j.succ, kc⟩ :
          Σ i, Fin (withActive (OrientedTangleDiagram.bigon a c) T i).numCrossings)) pt).2 ?_
    refine Eq.trans ?_ hq0
    refine congrArg (fun z => markedCircle (Sum.inl z) _) (Prod.ext ?_ rfl)
    refine (D.bigonLast_keptCrossing T J ν hJ J' ν' hJ' _).symm.trans (congrArg σ ?_)
    exact (D.crossIncl_succ (bigonRetraction a c) T J ν hJ J' ν' hJ' j kc)
  | zero =>
    have key : ∀ (u : Fin 2) (p : Fin 4),
        (u = 0 ∧ (p = 2 ∨ p = 3) ∨ u = 1 ∧ (p = 0 ∨ p = 1)) ∨
        ∃ q : Fin 4, TangleDiagram.bigon.arcs.pair (Sum.inl q) = Sum.inr ⟨u, p⟩ := by
      decide +kernel
    rcases key kc pt with hin | ⟨q', hq'⟩
    · exfalso
      have hnew := (Canon.LinkHomology.ReidemeisterTwoData.isNewSide_iff _ _).2
        (D.isInner_dartSlot_bigonCorner T J ν hJ J' ν' hJ' hin)
      rcases hnew with h | h
      · exact (hout _ h).1 rfl
      · exact (hout _ h).2 (congrArg Sum.inl
          ((D.bigonCode T J ν hJ J' ν' hJ').edge_edge _).symm)
    · have hcurve : D.OnCurve (withActive (OrientedTangleDiagram.bigon a c) T)
          (holePlace T (OrientedTangleDiagram.bigon a c) q') (Sum.inr ⟨0, Sum.inr ⟨kc, pt⟩⟩) :=
        (curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inl (congrArg (fun v =>
          (Sum.inr ⟨0, v⟩ : Place (withActive (OrientedTangleDiagram.bigon a c) T))) hq'.symm)))
      let u' : Place (withActive (OrientedTangleDiagram.parallel a c) T) :=
        holePlace T (OrientedTangleDiagram.parallel a c) q'
      have hk : D.placePoint (withActive (OrientedTangleDiagram.parallel a c) T) J ν hJ u' =
          Sum.inr k := by
        have h1 : closedCircleOf hX ((D.bigonComposite T J' ν' hJ').stateSet a')
            (D.placePoint (withActive (OrientedTangleDiagram.bigon a c) T) J' ν' hJ'
              (holePlace T (OrientedTangleDiagram.bigon a c) q')) =
            closedCircleOf hX ((D.bigonComposite T J' ν' hJ').stateSet a')
              (Sum.inl ((D.bigonComposite T J' ν' hJ').dartSlot
                  (finSigmaFinEquiv ⟨0, kc⟩) pt)) := by
          refine Eq.trans ?_ (D.closedCircleOf_placePoint_dart _ J' ν' hJ' hX a' 0 kc pt)
          rw [← D.loopCircleEquiv_placeLoop, ← D.loopCircleEquiv_placeLoop,
            D.placeLoop_congr _ J' ν' hJ' a' hcurve]
        have h2 := (D.closedCircleOf_keptPoint T J ν hJ J' ν' hJ' hX a' hps u').trans h1
        rw [ha'] at h2
        have h3 : markedCircle (D.renumberedPoint T J ν hJ J' ν' hJ'
              (D.keptPoint T J ν hJ J' ν' hJ'
                (D.placePoint (withActive (OrientedTangleDiagram.parallel a c) T) J ν hJ u')))
              (B.image σ) =
            markedCircle (D.renumberedPoint T J ν hJ J' ν' hJ'
              (D.loopPoint T J ν hJ J' ν' hJ' k)) (B.image σ) :=
          (D.markedCircle_renumberedPoint_iff T J ν hJ J' ν' hJ' hX hS B _ _).2 (h2.trans hcirc)
        rw [← D.mapPoint_bigonTwoData T J ν hJ J' ν' hJ'] at h3
        replace h3 := (show ∀ {S S' : Finset (Fin (D.bigonCode T J ν hJ J' ν' hJ').numCrossings)}
            {p p' : MarkedPoint (D.bigonCode T J ν hJ J' ν' hJ').toUnorientedDiagram},
            S = S' → markedCircle p S = markedCircle p' S → markedCircle p S' = markedCircle p' S'
          from fun e h => e ▸ h) hB.symm h3
        rcases hpu : D.placePoint (withActive (OrientedTangleDiagram.parallel a c) T) J ν hJ u'
          with z | n <;> rw [hpu] at h3
        · exact absurd h3
            (((D.bigonTwoData T J ν hJ J' ν' hJ').freeCircle_range _).1 ⟨k, rfl⟩ z.1 z.2)
        · exact congrArg Sum.inr ((D.bigonTwoData T J ν hJ J' ν' hJ').freeCircle_injective h3)
      rw [← hk, ← D.leftColour_port T J ν hJ J' ν' hJ' q',
        D.leftColour_eq_of_onCurve _ J' ν' hJ' hcurve]
      exact (D.leftColour_placePoint_dart (withActive (OrientedTangleDiagram.bigon a c) T)
        J' ν' hJ' 0 kc pt).symm

/-- The removal keeps the colours on the left. -/
theorem compat_bigonReading (hX : (D.bigonComposite T J' ν' hJ').linkTangle.IsPlanar) :
    (D.bigonReading T J ν hJ J' ν' hJ').Compat (D.bigonComposite T J' ν' hJ').leftColour
      (D.flatComposite T J ν hJ).leftColour := by
  let σ := D.bigonLast T J ν hJ J' ν' hJ'
  let c₁ : MarkedPoint (D.bigonCode T J ν hJ J' ν' hJ').toUnorientedDiagram → Bool := fun q =>
    (D.bigonComposite T J' ν' hJ').leftColour (Sum.map (Prod.map σ.symm id) id q)
  have hc₁ : ∀ p, c₁ (D.renumberedPoint T J ν hJ J' ν' hJ' p) =
      (D.bigonComposite T J' ν' hJ').leftColour p := by
    rintro (⟨e, u⟩ | e)
    · exact congrArg (fun z => (D.bigonComposite T J' ν' hJ').leftColour (Sum.inl z))
        (Prod.ext (σ.symm_apply_apply e) rfl)
    · rfl
  exact ⟨c₁, _, hc₁, D.compat_bigonTwoData T J ν hJ J' ν' hJ' hX c₁ hc₁, fun p => by
    rcases p with x | e <;> rfl⟩

/-- The creation keeps the colours on the left. -/
theorem compat_bigonReadingInv (hX : (D.bigonComposite T J' ν' hJ').linkTangle.IsPlanar) :
    (D.bigonReadingInv T J ν hJ J' ν' hJ').Compat (D.flatComposite T J ν hJ).leftColour
      (D.bigonComposite T J' ν' hJ').leftColour := by
  let σ := D.bigonLast T J ν hJ J' ν' hJ'
  let c₂ : MarkedPoint (D.bigonCode T J ν hJ J' ν' hJ').toUnorientedDiagram → Bool := fun q =>
    (D.bigonComposite T J' ν' hJ').leftColour
      ((D.bigonReadingInv T J ν hJ J' ν' hJ').post.point q)
  refine ⟨(D.flatComposite T J ν hJ).leftColour, c₂,
    fun p => by rcases p with x | e <;> rfl,
    D.compat_bigonTwoData T J ν hJ J' ν' hJ' hX c₂ ?_, fun p => rfl⟩
  rintro (⟨e, u⟩ | e)
  · exact congrArg (fun z => (D.bigonComposite T J' ν' hJ').leftColour (Sum.inl z))
      (Prod.ext (σ.symm_apply_apply e) rfl)
  · rfl

end BarNatan.OrientedPlanarArcCode
