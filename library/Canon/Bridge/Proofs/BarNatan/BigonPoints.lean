/-
The marked points of the flat composite inside the composite with the bigon.
-/
import Canon.Bridge.Proofs.BarNatan.BigonData
import Canon.Bridge.Proofs.BarNatan.CompositeColour
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.RelabelledMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.Identification

/-!
# Points carried along a second move in a hole

A marked point of the flat composite is carried to the composite with the bigon.  In a state in
which the bigon is smoothed as the parallel strands, the point carried from a place lies on the
circle of that place, and the colours on the left are kept.

## Main definitions and results

* `BarNatan.OrientedPlanarArcCode.keptPoint`: the map of points;
* `BarNatan.OrientedPlanarArcCode.closedCircleOf_keptPoint`: it agrees with the map of places;
* `BarNatan.OrientedPlanarArcCode.leftColour_keptPoint`: it keeps the colours.
-/

noncomputable section

namespace BarNatan.OrientedPlanarArcCode

open ArcDiagram
open Canon.LinkHomology (MarkedPoint markedCircle mapPoint)
open Canon.UnorientedVirtualTangleDiagram (closedCircleOf)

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

/-- A marked point of the flat composite, in the composite with the bigon. -/
def keptPoint : MarkedPoint (D.flatComposite T J ν hJ).linkCode.toUnorientedDiagram →
    MarkedPoint (D.bigonComposite T J' ν' hJ').linkCode.toUnorientedDiagram :=
  mapPoint (D := (D.flatComposite T J ν hJ).linkCode.toUnorientedDiagram)
    (D' := (D.bigonComposite T J' ν' hJ').linkCode.toUnorientedDiagram)
    (D.keptCrossing T J ν hJ J' ν' hJ') (D.loopPoint T J ν hJ J' ν' hJ')

/-- The points of the data are the renumbered kept points. -/
theorem mapPoint_bigonTwoData
    (q : MarkedPoint (D.flatComposite T J ν hJ).linkCode.toUnorientedDiagram) :
    mapPoint (D.bigonTwoData T J ν hJ J' ν' hJ').old (D.bigonTwoData T J ν hJ J' ν'
        hJ').freeCircle q =
      D.renumberedPoint T J ν hJ J' ν' hJ' (D.keptPoint T J ν hJ J' ν' hJ' q) := by
  rcases q with x | n
  · exact congrArg Sum.inl
      (Prod.ext (D.bigonLast_keptCrossing T J ν hJ J' ν' hJ' x.1).symm rfl)
  · rfl

/-- The arc diagram reaches every end of the hole. -/
theorem onCurve_port (M : OrientedTangleDiagram [a, c, !c, !a]) (q : Fin [a, c, !c, !a].length) :
    D.OnCurve (withActive M T) (Sum.inl (Sum.inr ⟨0, q⟩)) (holePlace T M q) :=
  (curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inr rfl))

/-- In a state that smooths the bigon as the parallel strands, the point carried from a place is
on the circle of that place. -/
theorem closedCircleOf_keptPoint (hX : (D.bigonComposite T J' ν' hJ').linkTangle.IsPlanar)
    (a' : (D.bigonComposite T J' ν' hJ').State)
    (ha : pieceState (withActive (OrientedTangleDiagram.bigon a c) T) a' 0 =
      (![false, true] : Fin 2 → Bool))
    (u : Place (withActive (OrientedTangleDiagram.parallel a c) T)) :
    closedCircleOf hX ((D.bigonComposite T J' ν' hJ').stateSet a')
        (D.keptPoint T J ν hJ J' ν' hJ'
          (D.placePoint (withActive (OrientedTangleDiagram.parallel a c) T) J ν hJ u)) =
      closedCircleOf hX ((D.bigonComposite T J' ν' hJ').stateSet a')
        (D.placePoint (withActive (OrientedTangleDiagram.bigon a c) T) J' ν' hJ'
          (holeIncl (bigonRetraction a c) T u)) := by
  have hsm : ∀ q q', (OrientedTangleDiagram.parallel a c).arcs.pair (Sum.inl q) = Sum.inl q' →
      ((OrientedTangleDiagram.bigon a c).smoothing
        (pieceState (withActive (OrientedTangleDiagram.bigon a c) T) a' 0)).pair q = q' := by
    have key : ∀ q q', TangleDiagram.parallel.arcs.pair (Sum.inl q) = Sum.inl q' →
        (TangleDiagram.bigon.smoothing (![false, true] : Fin 2 → Bool)).pair q = q' := by
      decide +kernel
    intro q q' h
    erw [ha]
    exact key q q' h
  have hcongr : ∀ {u v}, D.OnCurve (withActive (OrientedTangleDiagram.parallel a c) T) u v →
      closedCircleOf hX ((D.bigonComposite T J' ν' hJ').stateSet a')
          (D.placePoint (withActive (OrientedTangleDiagram.bigon a c) T) J' ν' hJ'
            (holeIncl (bigonRetraction a c) T u)) =
        closedCircleOf hX ((D.bigonComposite T J' ν' hJ').stateSet a')
          (D.placePoint (withActive (OrientedTangleDiagram.bigon a c) T) J' ν' hJ'
            (holeIncl (bigonRetraction a c) T v)) := by
    intro u v huv
    rw [← D.loopCircleEquiv_placeLoop, ← D.loopCircleEquiv_placeLoop]
    exact congrArg _ (D.placeLoop_holeIncl_congr (bigonRetraction a c) T J' ν' hJ' a' hsm huv)
  rcases hu : D.placePoint (withActive (OrientedTangleDiagram.parallel a c) T) J ν hJ u with x | n
  · have hcurve : D.OnCurve (withActive (OrientedTangleDiagram.parallel a c) T) u
        (D.slotPlace (withActive (OrientedTangleDiagram.parallel a c) T) J ν hJ x) := by
      unfold placePoint at hu
      rcases hs : substEndOf D.toPlanarArcCode.toArcDiagram
          (fun i => (withActive (OrientedTangleDiagram.parallel a c) T i).arcs) u with
        (e | ⟨⟨i, k⟩, p⟩) | γ <;> rw [hs] at hu
      · exact e.elim0
      · obtain rfl := Sum.inl_injective hu
        erw [D.slotPlace_dartSlot]
        exact curveSetoid_of_substEndOf_eq_inl _ _ hs
      · exact absurd hu Sum.inr_ne_inl
    refine Eq.trans ?_ (hcongr hcurve).symm
    refine Eq.trans ?_ (congrArg (fun w => closedCircleOf hX _ (D.placePoint _ J' ν' hJ' w))
      (D.slotPlace_crossIncl (bigonRetraction a c) T J ν hJ J' ν' hJ' x))
    obtain ⟨i, k, p, he⟩ := D.exists_dart_eq (withActive (OrientedTangleDiagram.bigon a c) T)
      J' ν' hJ' (Prod.map (D.keptCrossing T J ν hJ J' ν' hJ') id x)
    rw [← D.loopCircleEquiv_placeLoop, ← he, D.slotPlace_dartSlot, placeLoop_dart]
    refine Eq.trans ?_ (OrientedTangleDiagram.loopCircleEquiv_dartLoop _ hX a' _ p).symm
    exact congrArg (closedCircleOf hX _) (congrArg Sum.inl he.symm)
  · rcases D.loopPoint_spec T J ν hJ J' ν' hJ' n with ⟨n', hn', hz⟩ | ⟨q, x, hq, hx, hz⟩
    · refine congrArg (closedCircleOf hX _) (hz.trans (Eq.symm ?_))
      exact (D.placePoint_holeIncl_inr_iff (bigonRetraction a c) T J ν hJ J' ν' hJ' u n').2
        (hu.trans (congrArg Sum.inr hn'.symm))
    · obtain ⟨γ, hγ⟩ := D.exists_seam_of_placePoint_eq_inr
        (withActive (OrientedTangleDiagram.parallel a c) T) J ν hJ hu
      subst hγ
      refine Eq.trans ?_ (hcongr (Quotient.exact
        (((D.placePoint_eq_seam_iff _ J ν hJ _ γ).1 hq).trans
          ((D.placePoint_eq_seam_iff _ J ν hJ u γ).1 hu).symm)))
      exact congrArg (closedCircleOf hX _) (hz.trans hx.symm)

/-- The colour on the left at a place of the composite does not change along its arc. -/
theorem leftColour_eq_of_onCurve {ss : Fin d → List Bool} {s₀ : List Bool}
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
    (P : ∀ i, OrientedTangleDiagram (withActiveString s₀ ss i)) {n : ℕ}
    (K : D.PieceRegion P → Fin n) (μ : Fin (Fintype.card (D.SeamLoop P)) ≃ D.SeamLoop P)
    (hK : D.IsRegionGluing P K) {u v : Place P} (huv : D.OnCurve P u v) :
    (D.composite P K μ hK).leftColour (D.placePoint P K μ hK u) =
      (D.composite P K μ hK).leftColour (D.placePoint P K μ hK v) := by
  rw [leftColour_placePoint, leftColour_placePoint, arcSides_eq_of_curveSetoid hK huv]

/-- The colours on the left at the ends of the hole do not depend on the hole. -/
theorem leftColour_port (q : Fin [a, c, !c, !a].length) :
    (D.bigonComposite T J' ν' hJ').leftColour
        (D.placePoint (withActive (OrientedTangleDiagram.bigon a c) T) J' ν' hJ'
          (holePlace T (OrientedTangleDiagram.bigon a c) q)) =
      (D.flatComposite T J ν hJ).leftColour
        (D.placePoint (withActive (OrientedTangleDiagram.parallel a c) T) J ν hJ
          (holePlace T (OrientedTangleDiagram.parallel a c) q)) := by
  rw [← D.leftColour_eq_of_onCurve _ J' ν' hJ' (D.onCurve_port T _ q),
    ← D.leftColour_eq_of_onCurve _ J ν hJ (D.onCurve_port T _ q)]
  exact D.leftColour_placePoint_inl_eq T J ν hJ J' ν' hJ' _

/-- A free circle that avoids the hole keeps its colour on the left. -/
theorem leftColour_circleIncl (n' : Fin (D.bigonComposite T J' ν' hJ').arcs.loops) :
    (D.bigonComposite T J' ν' hJ').leftColour (Sum.inr n') =
      (D.flatComposite T J ν hJ).leftColour
        (Sum.inr (D.circleIncl (bigonRetraction a c) T J ν hJ J' ν' hJ' n')) := by
  rcases D.exists_loop_cases (withActive (OrientedTangleDiagram.bigon a c) T) J' ν' hJ' n' with
    ⟨l, rfl⟩ | ⟨i, l, rfl⟩ | ⟨γ, rfl⟩
  · rw [circleIncl_arcLoopNumber]
    exact D.leftColour_arcLoopNumber_eq T J ν hJ J' ν' hJ' l
  · cases i using Fin.cases with
    | zero => exact l.elim0
    | succ j =>
      erw [circleIncl_pieceLoopNumber]
      exact D.leftColour_pieceLoopNumber_eq T J ν hJ J' ν' hJ' j l
  · obtain ⟨z, hz⟩ := exists_mk_inl_eq_of_substLoop D.toPlanarArcCode.toArcDiagram _ γ
    have h' := (D.placePoint_eq_seam_iff (withActive (OrientedTangleDiagram.bigon a c) T)
      J' ν' hJ' (Sum.inl z) γ).2 hz
    have h := (D.placePoint_holeIncl_inr_iff (bigonRetraction a c) T J ν hJ J' ν' hJ' (Sum.inl z)
      _).1 h'
    exact ((congrArg _ h').symm.trans (D.leftColour_placePoint_inl_eq T J ν hJ J' ν' hJ' z)).trans
      (congrArg _ h)

/-- The kept points keep the colours on the left. -/
theorem leftColour_keptPoint
    (q : MarkedPoint (D.flatComposite T J ν hJ).linkCode.toUnorientedDiagram) :
    (D.bigonComposite T J' ν' hJ').leftColour (D.keptPoint T J ν hJ J' ν' hJ' q) =
      (D.flatComposite T J ν hJ).leftColour q := by
  rcases q with x | n
  · obtain ⟨i, k, p, rfl⟩ := D.exists_dart_eq (withActive (OrientedTangleDiagram.parallel a c) T)
      J ν hJ x
    cases i using Fin.cases with
    | zero => exact k.elim0
    | succ j =>
      refine Eq.trans (congrArg _ (congrArg Sum.inl
        (D.dartSlot_crossIncl (bigonRetraction a c) T J ν hJ J' ν' hJ' _ p).symm)) ?_
      erw [D.crossIncl_succ (bigonRetraction a c) T J ν hJ J' ν' hJ' j k]
      exact D.leftColour_dart_eq T J ν hJ J' ν' hJ' j k p
  · show (D.bigonComposite T J' ν' hJ').leftColour (D.loopPoint T J ν hJ J' ν' hJ' n) = _
    rcases D.loopPoint_spec T J ν hJ J' ν' hJ' n with ⟨n', hn', hz⟩ | ⟨q, x, hq, hx, hz⟩
    · exact ((congrArg _ hz).trans (D.leftColour_circleIncl T J ν hJ J' ν' hJ' n')).trans
        (congrArg (fun w => (D.flatComposite T J ν hJ).leftColour (Sum.inr w)) hn')
    · exact ((congrArg _ (hz.trans hx.symm)).trans
        (D.leftColour_port T J ν hJ J' ν' hJ' q)).trans (congrArg _ hq)

/-- The inner darts of the hole are on the sides of the bigon of the renumbered code. -/
theorem isInner_dartSlot_bigonCorner {k : Fin 2} {p : Fin 4}
    (h : k = 0 ∧ (p = 2 ∨ p = 3) ∨ k = 1 ∧ (p = 0 ∨ p = 1)) :
    (D.bigonTwoData T J ν hJ J' ν' hJ').IsInner
      (Prod.map (D.bigonLast T J ν hJ J' ν' hJ') id
        ((D.bigonComposite T J' ν' hJ').dartSlot (D.bigonCorner T J' ν' hJ' k) p)) := by
  have h3 : ∀ u : Fin 4, u + ((3 : Fin 4) - 3) = u ∧ u + ((2 : Fin 4) - 3) = u + 3 ∧
      u + 0 = u := by decide
  have hA : D.bigonLast T J ν hJ J' ν' hJ' (D.bigonCorner T J' ν' hJ' 0) =
      (D.bigonTwoData T J ν hJ J' ν' hJ').crossingA :=
    D.bigonLast_corner T J ν hJ J' ν' hJ' 0
  have hB : D.bigonLast T J ν hJ J' ν' hJ' (D.bigonCorner T J' ν' hJ' 1) =
      (D.bigonTwoData T J ν hJ J' ν' hJ').crossingB :=
    D.bigonLast_corner T J ν hJ J' ν' hJ' 1
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · rw [(D.dartSlot_bigonCorner T J' ν' hJ' 2).1, (h3 _).2.1]
    exact .inr (.inl (Prod.ext hA rfl))
  · rw [(D.dartSlot_bigonCorner T J' ν' hJ' 3).1, (h3 _).1]
    exact .inl (Prod.ext hA rfl)
  · rw [(D.dartSlot_bigonCorner T J' ν' hJ' 0).2, (h3 _).2.2]
    exact .inr (.inr (.inl (Prod.ext hB rfl)))
  · rw [(D.dartSlot_bigonCorner T J' ν' hJ' 1).2]
    exact .inr (.inr (.inr (Prod.ext hB rfl)))

/-- Circles of the renumbered code are those of the composite. -/
theorem markedCircle_renumberedPoint_iff
    (hX : (D.bigonComposite T J' ν' hJ').linkTangle.IsPlanar)
    (hS : (Canon.VirtualTangleDiagram.ofLinkDiagram (D.bigonCode T J ν hJ J' ν' hJ')).IsPlanar)
    (B : Finset (Fin (D.bigonComposite T J' ν' hJ').numCrossings))
    (p p' : MarkedPoint (D.bigonComposite T J' ν' hJ').linkCode.toUnorientedDiagram) :
    markedCircle (D.renumberedPoint T J ν hJ J' ν' hJ' p)
        (B.image (D.bigonLast T J ν hJ J' ν' hJ')) =
      markedCircle (D.renumberedPoint T J ν hJ J' ν' hJ' p')
        (B.image (D.bigonLast T J ν hJ J' ν' hJ')) ↔
      closedCircleOf hX B p = closedCircleOf hX B p' := by
  refine (Canon.LinkHomology.closedCircleOf_eq_iff_markedCircle hS _ _).symm.trans ?_
  exact Canon.LinkHomology.closedCircleOf_relabel_iff hX hS
    ((D.bigonComposite T J' ν' hJ').linkCode.renumberRelabelling
      (D.bigonLast T J ν hJ J' ν' hJ')) B p p'

end BarNatan.OrientedPlanarArcCode
