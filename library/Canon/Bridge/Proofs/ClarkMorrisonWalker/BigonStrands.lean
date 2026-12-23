/-
The runs through the bigon of a second move inside a diagram, on the codes.
-/
import Canon.Bridge.Proofs.BarNatan.BigonLinks
import Canon.Bridge.Proofs.BarNatan.CompositeEdges
import Canon.Bridge.Proofs.ClarkMorrisonWalker.KinkStrands
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.BigonStrands

/-!
# The runs through a bigon

Outside the bigon, a run of the code with the bigon follows the arcs of the composite with two
parallel strands: the point carried from a place and the point at that place lie on one run, and
every point off the bigon lies at the place of one.  So the strand of the flat composite below a
point off the bigon is that of its place.

## Main results

* `BarNatan.OrientedPlanarArcCode.runSetoid_keptPoint`;
* `BarNatan.OrientedPlanarArcCode.exists_place_of_isOuter`;
* `BarNatan.OrientedPlanarArcCode.strandBelow_placePoint`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace BarNatan.OrientedPlanarArcCode

open ArcDiagram
open Canon.ClarkMorrisonWalker (cutSetoid IsDisorientedAt)
open Canon.ClarkMorrisonWalker.BigonPoints (runClass strandBelow aSlot across)
open Canon.LinkHomology (MarkedPoint SameThrough)
open OrientedTangleDiagram (bigon parallel)

variable {d : ℕ} {ss : Fin d → List Bool} {a c : Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, c, !c, !a] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (parallel a c) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (parallel a c) T))) ≃
    D.SeamLoop (withActive (parallel a c) T))
  (hJ : D.IsRegionGluing (withActive (parallel a c) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (bigon a c) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (bigon a c) T))) ≃
    D.SeamLoop (withActive (bigon a c) T))
  (hJ' : D.IsRegionGluing (withActive (bigon a c) T) J')

/-- The points of the composite with the bigon on one run through it. -/
def runSetoid : Setoid (MarkedPoint (D.bigonComposite T J' ν' hJ').linkCode.toUnorientedDiagram) :=
  Setoid.ker fun q =>
    runClass (D.bigonTwoData T J ν hJ J' ν' hJ') (D.renumberedPoint T J ν hJ J' ν' hJ' q)

/-- The two ends of an edge are on one run. -/
theorem runSetoid_edge (x : Fin (D.bigonComposite T J' ν' hJ').numCrossings × Fin 4) :
    D.runSetoid T J ν hJ J' ν' hJ' (Sum.inl x)
      (Sum.inl ((D.bigonComposite T J' ν' hJ').linkCode.edge x)) :=
  congrArg Sum.inl (Quotient.sound (.rel _ _ (.inl
    (Canon.LinkDiagram.renumber_edge (D := (D.bigonComposite T J' ν' hJ').linkCode)
      (D.bigonLast T J ν hJ J' ν' hJ') x))))

/-- Points on one edge are on one run. -/
theorem runSetoid_of_sameThrough
    {p q : MarkedPoint (D.bigonComposite T J' ν' hJ').linkCode.toUnorientedDiagram}
    (h : SameThrough (D.bigonComposite T J' ν' hJ').linkCode.toUnorientedDiagram ∅ p q) :
    D.runSetoid T J ν hJ J' ν' hJ' p q := by
  rcases h with rfl | ⟨x, y, rfl, rfl, h⟩
  · exact Setoid.refl' _ _
  induction h with
  | rel x y h =>
    rcases h with rfl | rfl
    · exact D.runSetoid_edge T J ν hJ J' ν' hJ' x
    · simp only [Canon.UnorientedDiagram.passThrough, Finset.notMem_empty, if_false]
      exact Setoid.refl' _ _
  | refl => exact Setoid.refl' _ _
  | symm _ _ _ ih => exact Setoid.symm' _ ih
  | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'

/-- Two names of one place are on one run. -/
theorem runSetoid_of_samePlace
    {p q : MarkedPoint (D.bigonComposite T J' ν' hJ').linkCode.toUnorientedDiagram}
    (h : (D.bigonComposite T J' ν' hJ').linkCode.SamePlace p q) :
    D.runSetoid T J ν hJ J' ν' hJ' p q := by
  rcases h with rfl | ⟨x, rfl, rfl⟩
  · exact Setoid.refl' _ _
  · exact Setoid.symm' _ (D.runSetoid_edge T J ν hJ J' ν' hJ' x)

/-- The two outer slots on one strand through the bigon are on one run. -/
theorem runSetoid_pass {u v : Fin (D.bigonComposite T J' ν' hJ').numCrossings × Fin 4} {i : Fin 4}
    (hi : i = 1 ∨ i = 2)
    (hu : Prod.map (D.bigonLast T J ν hJ J' ν' hJ') id u =
      aSlot (D.bigonTwoData T J ν hJ J' ν' hJ') i)
    (hv : Prod.map (D.bigonLast T J ν hJ J' ν' hJ') id v =
      across (D.bigonTwoData T J ν hJ J' ν' hJ')
        (aSlot (D.bigonTwoData T J ν hJ J' ν' hJ') i)) :
    D.runSetoid T J ν hJ J' ν' hJ' (Sum.inl u) (Sum.inl v) := by
  refine congrArg Sum.inl (Quotient.sound ?_)
  show Canon.generatedSetoid (D.bigonCode T J ν hJ J' ν' hJ').edge
    (D.bigonTwoData T J ν hJ J' ν' hJ').runStep (Prod.map (D.bigonLast T J ν hJ J' ν' hJ') id u)
    (Prod.map (D.bigonLast T J ν hJ J' ν' hJ') id v)
  rw [hu, hv]
  refine .trans _ _ _ (.rel _ _ (.inr (Canon.ClarkMorrisonWalker.BigonPoints.runStep_aSlot _ i).1))
    (.trans _ _ _ (.rel _ _ (.inl (Canon.ClarkMorrisonWalker.BigonPoints.edge_aSlot _ ?_)))
      (.rel _ _ (.inr ?_)))
  · rcases hi with rfl | rfl <;> decide
  · rw [(Canon.ClarkMorrisonWalker.BigonPoints.runStep_aSlot _ (1 - i)).2, sub_sub_cancel]

/-- The two ends of a strand of the hole are on one run. -/
theorem runSetoid_holePlace {q q' : Fin [a, c, !c, !a].length}
    (h : (parallel a c).arcs.pair (Sum.inl q) = Sum.inl q') :
    D.runSetoid T J ν hJ J' ν' hJ'
      (D.placePoint (withActive (bigon a c) T) J' ν' hJ' (holePlace T (bigon a c) q))
      (D.placePoint (withActive (bigon a c) T) J' ν' hJ' (holePlace T (bigon a c) q')) := by
  have hend : ∀ (q : Fin [a, c, !c, !a].length) (k : Fin 2) (p : Fin 4),
      (bigon a c).arcs.pair (Sum.inl q) = Sum.inr ⟨k, p⟩ →
      D.runSetoid T J ν hJ J' ν' hJ'
        (D.placePoint (withActive (bigon a c) T) J' ν' hJ' (holePlace T (bigon a c) q))
        (Sum.inl ((D.bigonComposite T J' ν' hJ').dartSlot (D.bigonCorner T J' ν' hJ' k) p)) :=
    fun q k p e => D.runSetoid_of_sameThrough T J ν hJ J' ν' hJ'
      ((D.sameThrough_placePoint_of_curve (withActive (bigon a c) T) J' ν' hJ'
        ((curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inl (e ▸ rfl)))) ∅).trans
        (D.sameThrough_placePoint_dart (withActive (bigon a c) T) J' ν' hJ' 0 k p ∅))
  have hA : ∀ (p i : Fin 4), p - 3 = i → Prod.map (D.bigonLast T J ν hJ J' ν' hJ') id
      ((D.bigonComposite T J' ν' hJ').dartSlot (D.bigonCorner T J' ν' hJ' 0) p) =
        aSlot (D.bigonTwoData T J ν hJ J' ν' hJ') i := fun p i e => by
    rw [(D.dartSlot_bigonCorner T J' ν' hJ' p).1, e]
    exact Prod.ext (D.bigonLast_corner T J ν hJ J' ν' hJ' 0) rfl
  have hB : ∀ (p i : Fin 4), p = -i → Prod.map (D.bigonLast T J ν hJ J' ν' hJ') id
      ((D.bigonComposite T J' ν' hJ').dartSlot (D.bigonCorner T J' ν' hJ' 1) p) =
        across (D.bigonTwoData T J ν hJ J' ν' hJ')
          (aSlot (D.bigonTwoData T J ν hJ J' ν' hJ') i) := fun p i e => by
    rw [(D.dartSlot_bigonCorner T J' ν' hJ' p).2,
      Canon.ClarkMorrisonWalker.BigonPoints.across_aSlot, e]
    exact Prod.ext (D.bigonLast_corner T J ν hJ J' ν' hJ' 1) (sub_eq_add_neg _ _).symm
  have key : ∀ q q' : Fin 4, TangleDiagram.parallel.arcs.pair (Sum.inl q) = Sum.inl q' →
      q = 0 ∧ q' = 3 ∨ q = 3 ∧ q' = 0 ∨ q = 1 ∧ q' = 2 ∨ q = 2 ∧ q' = 1 := by
    decide +kernel
  have hb : ∀ (q : Fin 4) (k : Fin 2) (p : Fin 4),
      (q = p ∧ (k = 0 ↔ p = 0 ∨ p = 1)) →
        TangleDiagram.bigon.arcs.pair (Sum.inl q) = Sum.inr ⟨k, p⟩ := by
    decide +kernel
  have h₁ := Setoid.trans' _ (hend (0 : Fin 4) 0 0 (hb 0 0 0 (by decide)))
    (Setoid.trans' _ (D.runSetoid_pass T J ν hJ J' ν' hJ' (.inl rfl) (hA 0 1 rfl) (hB 3 1 rfl))
      (Setoid.symm' _ (hend (3 : Fin 4) 1 3 (hb 3 1 3 (by decide)))))
  have h₂ := Setoid.trans' _ (hend (1 : Fin 4) 0 1 (hb 1 0 1 (by decide)))
    (Setoid.trans' _ (D.runSetoid_pass T J ν hJ J' ν' hJ' (.inr rfl) (hA 1 2 rfl) (hB 2 2 rfl))
      (Setoid.symm' _ (hend (2 : Fin 4) 1 2 (hb 2 1 2 (by decide)))))
  rcases key q q' h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [h₁, Setoid.symm' _ h₁, h₂, Setoid.symm' _ h₂]

/-- Places on one edge of the flat composite are on one run. -/
theorem runSetoid_holeIncl_congr {u v : Place (withActive (parallel a c) T)}
    (huv : SameThrough (D.flatComposite T J ν hJ).linkCode.toUnorientedDiagram ∅
      (D.placePoint (withActive (parallel a c) T) J ν hJ u)
      (D.placePoint (withActive (parallel a c) T) J ν hJ v)) :
    D.runSetoid T J ν hJ J' ν' hJ'
      (D.placePoint (withActive (bigon a c) T) J' ν' hJ' (holeIncl (bigonRetraction a c) T u))
      (D.placePoint (withActive (bigon a c) T) J' ν' hJ' (holeIncl (bigonRetraction a c) T v)) := by
  rw [← crossingsIn_empty D (withActive (parallel a c) T) J ν hJ, ← D.placeRel_iff] at huv
  induction huv with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · by_cases hx : ∀ q, x ≠ holePlace T (parallel a c) q
      · rw [D.holeIncl_arc (bigonRetraction a c) T hx]
        exact D.runSetoid_of_sameThrough T J ν hJ J' ν' hJ'
          (D.sameThrough_placePoint_of_curve (withActive (bigon a c) T)
            J' ν' hJ' ((curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inl rfl))) ∅)
      · push Not at hx
        obtain ⟨q, rfl⟩ := hx
        obtain ⟨q', hq'⟩ : ∃ q', (parallel a c).arcs.pair (Sum.inl q) = Sum.inl q' :=
          (by decide +kernel : ∀ q : Fin 4, ∃ q', TangleDiagram.parallel.arcs.pair (Sum.inl q) =
            Sum.inl q') q
        show D.runSetoid T J ν hJ J' ν' hJ' _ (D.placePoint (withActive (bigon a c) T) J' ν' hJ'
          (Sum.inr ⟨0, holeEnd (bigonRetraction a c) T 0
            ((parallel a c).arcs.pair (Sum.inl q))⟩))
        rw [hq']
        exact D.runSetoid_holePlace T J ν hJ J' ν' hJ' hq'
    · rw [passSeam_empty, holeIncl_seam (bigonRetraction a c) T x]
      exact D.runSetoid_of_sameThrough T J ν hJ J' ν' hJ'
        (D.sameThrough_placePoint_of_curve (withActive (bigon a c) T)
          J' ν' hJ' ((curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inr rfl))) ∅)
  | refl => exact Setoid.refl' _ _
  | symm _ _ _ ih => exact Setoid.symm' _ ih
  | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'

/-- **The point carried from a place is on the run of that place.** -/
theorem runSetoid_keptPoint (u : Place (withActive (parallel a c) T)) :
    D.runSetoid T J ν hJ J' ν' hJ'
      (D.keptPoint T J ν hJ J' ν' hJ' (D.placePoint (withActive (parallel a c) T) J ν hJ u))
      (D.placePoint (withActive (bigon a c) T) J' ν' hJ' (holeIncl (bigonRetraction a c) T u)) := by
  rcases hu : D.placePoint (withActive (parallel a c) T) J ν hJ u with x | n
  · refine Setoid.trans' _ ?_ (D.runSetoid_holeIncl_congr T J ν hJ J' ν' hJ'
      (u := D.slotPlace (withActive (parallel a c) T) J ν hJ x) (v := u) (by
        rw [hu]; exact D.sameThrough_slotPlace (withActive (parallel a c) T) J ν hJ x ∅))
    erw [← D.slotPlace_crossIncl (bigonRetraction a c) T J ν hJ J' ν' hJ']
    exact Setoid.symm' _ (D.runSetoid_of_sameThrough T J ν hJ J' ν' hJ'
      (D.sameThrough_slotPlace (withActive (bigon a c) T) J' ν' hJ' _ ∅))
  · rcases D.loopPoint_spec T J ν hJ J' ν' hJ' n with ⟨n', hn', hz⟩ | ⟨q, x, hq, hx, hz⟩
    · show D.runSetoid T J ν hJ J' ν' hJ' (D.loopPoint T J ν hJ J' ν' hJ' n) _
      rw [hz, (D.placePoint_holeIncl_inr_iff (bigonRetraction a c) T J ν hJ J' ν' hJ' u n').2
        (hu.trans (congrArg Sum.inr hn'.symm))]
    · show D.runSetoid T J ν hJ J' ν' hJ' (D.loopPoint T J ν hJ J' ν' hJ' n) _
      rw [hz, ← hx]
      exact D.runSetoid_holeIncl_congr T J ν hJ J' ν' hJ'
        (u := holePlace T (parallel a c) q) (v := u) (by rw [hu, hq]; exact .inl rfl)

/-- Kept points stand over themselves. -/
theorem strandBelow_keptPoint (B : Finset (Fin (D.flatComposite T J ν hJ).numCrossings))
    (p : MarkedPoint (D.flatComposite T J ν hJ).linkCode.toUnorientedDiagram) :
    strandBelow (D.bigonTwoData T J ν hJ J' ν' hJ') B
        (D.renumberedPoint T J ν hJ J' ν' hJ' (D.keptPoint T J ν hJ J' ν' hJ' p)) =
      Quotient.mk _ p := by
  rw [← D.mapPoint_bigonTwoData T J ν hJ J' ν' hJ' p]
  exact Canon.ClarkMorrisonWalker.BigonPoints.strandBelow_identify _ B p

/-- Points on one run stand over one strand. -/
theorem strandBelow_of_runSetoid (B : Finset (Fin (D.flatComposite T J ν hJ).numCrossings))
    {q q' : MarkedPoint (D.bigonComposite T J' ν' hJ').linkCode.toUnorientedDiagram}
    (h : D.runSetoid T J ν hJ J' ν' hJ' q q') :
    strandBelow (D.bigonTwoData T J ν hJ J' ν' hJ') B (D.renumberedPoint T J ν hJ J' ν' hJ' q) =
      strandBelow (D.bigonTwoData T J ν hJ J' ν' hJ') B
        (D.renumberedPoint T J ν hJ J' ν' hJ' q') :=
  Canon.ClarkMorrisonWalker.BigonPoints.strandBelow_congr _ B h

/-- **The strand below the point at a place** is that of the place. -/
theorem strandBelow_placePoint (B : Finset (Fin (D.flatComposite T J ν hJ).numCrossings))
    (u : Place (withActive (parallel a c) T)) :
    strandBelow (D.bigonTwoData T J ν hJ J' ν' hJ') B (D.renumberedPoint T J ν hJ J' ν' hJ'
        (D.placePoint (withActive (bigon a c) T) J' ν' hJ' (holeIncl (bigonRetraction a c) T u))) =
      Quotient.mk _ (D.placePoint (withActive (parallel a c) T) J ν hJ u) :=
  (D.strandBelow_of_runSetoid T J ν hJ J' ν' hJ' B
    (D.runSetoid_keptPoint T J ν hJ J' ν' hJ' u)).symm.trans
      (D.strandBelow_keptPoint T J ν hJ J' ν' hJ' B _)

/-- **A point off the bigon** is a point outside the hole or at a place of the flat composite. -/
theorem exists_place_of_isOuter
    {q : MarkedPoint (D.bigonComposite T J' ν' hJ').linkCode.toUnorientedDiagram}
    (hq : D.IsOuter T J ν hJ J' ν' hJ' q) :
    (∃ (j : Fin d) (k : Fin (T j).numCrossings) (v : Fin 4), q = Sum.inl
        ((D.bigonComposite T J' ν' hJ').dartSlot (finSigmaFinEquiv
        (⟨j.succ, k⟩ : Σ i, Fin (withActive (bigon a c) T i).numCrossings)) v)) ∨
    (∃ l, q = Sum.inr (D.arcLoopNumber (withActive (bigon a c) T) J' ν' hJ' l)) ∨
    (∃ (j : Fin d) (l : Fin (T j).arcs.loops),
      q = Sum.inr (D.pieceLoopNumber (withActive (bigon a c) T) J' ν' hJ' j.succ l)) ∨
    ∃ u, (D.bigonComposite T J' ν' hJ').linkCode.SamePlace
      (D.placePoint (withActive (bigon a c) T) J' ν' hJ' (holeIncl (bigonRetraction a c) T u))
      q := by
  rcases q with x | n
  · obtain ⟨i, k, v, rfl⟩ := D.exists_dart_eq (withActive (bigon a c) T) J' ν' hJ' x
    cases i using Fin.cases with
    | succ j => exact .inl ⟨j, k, v, rfl⟩
    | zero =>
      have key : ∀ (e : Fin 2) (p : Fin 4),
          (e = 0 ∧ (p = 2 ∨ p = 3) ∨ e = 1 ∧ (p = 0 ∨ p = 1)) ∨
            ∃ q : Fin 4, TangleDiagram.bigon.arcs.pair (Sum.inl q) = Sum.inr ⟨e, p⟩ := by
        decide +kernel
      rcases key k v with hin | ⟨r, hr⟩
      · exact absurd ⟨_, rfl, D.isInner_dartSlot_bigonCorner T J ν hJ J' ν' hJ' hin⟩ hq
      · refine .inr (.inr (.inr ⟨holePlace T (parallel a c) r, ?_⟩))
        refine (D.samePlace_placePoint_inl_iff (withActive (bigon a c) T) J' ν' hJ' _ _).2 ?_
        rw [D.slotPlace_dartSlot]
        exact (curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inl (congrArg (fun w =>
          (Sum.inr ⟨0, w⟩ : Place (withActive (bigon a c) T))) hr.symm)))
  · rcases D.exists_loop_cases (withActive (bigon a c) T) J' ν' hJ' n with
      ⟨l, rfl⟩ | ⟨i, l, rfl⟩ | ⟨γ, rfl⟩
    · exact .inr (.inl ⟨l, rfl⟩)
    · cases i using Fin.cases with
      | zero => exact l.elim0
      | succ j => exact .inr (.inr (.inl ⟨j, l, rfl⟩))
    · obtain ⟨z, hz⟩ := exists_mk_inl_eq_of_substLoop D.toPlanarArcCode.toArcDiagram _ γ
      exact .inr (.inr (.inr ⟨Sum.inl z,
        .inl ((D.placePoint_eq_seam_iff _ J' ν' hJ' (Sum.inl z) γ).2 hz)⟩))

end BarNatan.OrientedPlanarArcCode
