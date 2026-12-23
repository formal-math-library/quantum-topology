/-
The first move between the codes underlies a first move of records and keeps the colours.
-/
import Canon.Bridge.Proofs.BarNatan.KinkData
import Canon.Bridge.Proofs.BarNatan.Reading
import Canon.Bridge.Proofs.BarNatan.RecordColour

/-!
# The relations of a first move

A first move of records relates the darts and free circles outside the hole, and a free circle
through the hole to the component of the curl that it becomes.  These are the relations of the
move `kinkData` between renumberings, and the colours on the left agree along it.

## Main definitions and results

* `BarNatan.OrientedPlanarArcCode.kinkStep`, `unkinkStep`: the dressed steps;
* `BarNatan.OrientedPlanarArcCode.underlies_kinkStep`, `underlies_unkinkStep`;
* `BarNatan.OrientedPlanarArcCode.leftColour_kinkImage`: the colours are kept.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Canon.LinkHomology

theorem SameThrough.eq_inr {E : UnorientedDiagram} {S : Finset (Fin E.numCrossings)}
    {p : MarkedPoint E} {n : Fin E.numFreeCircles} (h : SameThrough E S p (.inr n)) :
    p = .inr n := by
  rcases h with h | ⟨_, _, _, h, -⟩
  · exact h
  · exact absurd h Sum.inr_ne_inl

theorem colour_eq_of_sameThrough {E : LinkDiagram} {c : MarkedPoint E.toUnorientedDiagram → Bool}
    (hc : E.IsLeftColouring c) {p q : MarkedPoint E.toUnorientedDiagram}
    (h : SameThrough E.toUnorientedDiagram ∅ p q) : c p = c q := by
  rcases h with rfl | ⟨x, y, rfl, rfl, h⟩
  · rfl
  induction h with
  | rel x y h =>
    rcases h with rfl | rfl
    · exact (hc.edge x).symm
    · simp [Canon.UnorientedDiagram.passThrough]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end Canon.LinkHomology

namespace BarNatan.OrientedPlanarArcCode

open ArcDiagram
open Canon.LinkHomology (MarkedPoint SameThrough DressedStep)
open OrientedTangleDiagram (kink strand)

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

/-- The first move between the codes that puts the curl in. -/
def kinkStep : DressedStep ((D.composite (withActive (strand a) T) J ν hJ)).linkCode ((D.composite
    (withActive (kink b a) T) J' ν' hJ')).linkCode where
  source := ((D.composite (withActive (strand a) T) J ν hJ)).linkCode
  target := D.kinkCode T J ν hJ J' ν' hJ'
  pre := D.circleRelabelling T J ν hJ J' ν' hJ'
  step := .move (.one (D.kinkData T J ν hJ J' ν' hJ'))
  post := D.orderBack T J ν hJ J' ν' hJ'

/-- The first move between the codes that takes the curl out. -/
def unkinkStep : DressedStep ((D.composite (withActive (kink b a) T) J' ν' hJ')).linkCode
    ((D.composite (withActive (strand a) T) J ν hJ)).linkCode where
  source := D.kinkCode T J ν hJ J' ν' hJ'
  target := ((D.composite (withActive (strand a) T) J ν hJ)).linkCode
  pre := ((D.composite (withActive (kink b a) T) J' ν' hJ')).linkCode.renumberRelabelling
      (D.kinkOrder T J ν hJ J' ν' hJ').symm
  step := .unmove (.one (D.kinkData T J ν hJ J' ν' hJ'))
  post := D.circleRelabellingBack T J ν hJ J' ν' hJ'

theorem slotDart_keptCrossing (x : Fin ((D.composite (withActive (strand a) T) J ν
    hJ)).numCrossings × Fin 4) :
    (OrientedTangleDiagram.toPD (D.composite (withActive (kink b a) T) J' ν' hJ')).slotDart
        (OrientedTangleDiagram.toOrientation (D.composite (withActive (kink b a) T) J' ν' hJ'))
        (Prod.map (D.keptKinkCrossing T J ν hJ J' ν' hJ') id x) =
      (D.keptKinkCrossing T J ν hJ J' ν' hJ'
          ((OrientedTangleDiagram.toPD (D.composite (withActive (strand a) T) J ν hJ)).slotDart
            (OrientedTangleDiagram.toOrientation (D.composite (withActive (strand a) T) J ν hJ))
                x).1,
        ((OrientedTangleDiagram.toPD (D.composite (withActive (strand a) T) J ν hJ)).slotDart
          (OrientedTangleDiagram.toOrientation (D.composite (withActive (strand a) T) J ν hJ))
              x).2) := by
  obtain ⟨c, p, rfl⟩ := ((D.composite (withActive (strand a) T) J ν hJ)).exists_dartSlot_eq x
  erw [← D.dartSlot_crossIncl (kinkRetraction b a) T J ν hJ J' ν' hJ' c p,
    ((D.composite (withActive (kink b a) T) J' ν' hJ')).slotDart_dartSlot, ((D.composite
        (withActive (strand a) T) J ν hJ)).slotDart_dartSlot]

theorem slotDart_pair_iff (x : Fin ((D.composite (withActive (strand a) T) J ν hJ)).numCrossings ×
    Fin 4)
    (y : Fin ((D.composite (withActive (kink b a) T) J' ν' hJ')).numCrossings × Fin 4) :
    (((OrientedTangleDiagram.toPD (D.composite (withActive (kink b a) T) J' ν' hJ')).slotDart
          (OrientedTangleDiagram.toOrientation (D.composite (withActive (kink b a) T) J' ν' hJ'))
              y).1 =
        D.keptKinkCrossing T J ν hJ J' ν' hJ' ((OrientedTangleDiagram.toPD (D.composite (withActive
            (strand a) T) J ν hJ)).slotDart
          (OrientedTangleDiagram.toOrientation (D.composite (withActive (strand a) T) J ν hJ)) x).1
              ∧
      ((OrientedTangleDiagram.toPD (D.composite (withActive (kink b a) T) J' ν' hJ')).slotDart
          (OrientedTangleDiagram.toOrientation (D.composite (withActive (kink b a) T) J' ν' hJ'))
              y).2 =
        ((OrientedTangleDiagram.toPD (D.composite (withActive (strand a) T) J ν hJ)).slotDart
          (OrientedTangleDiagram.toOrientation (D.composite (withActive (strand a) T) J ν hJ))
              x).2) ↔
      y.1 = D.keptKinkCrossing T J ν hJ J' ν' hJ' x.1 ∧ y.2 = x.2 := by
  refine Iff.trans ?_ (Prod.ext_iff (x := y)
    (y := Prod.map (D.keptKinkCrossing T J ν hJ J' ν' hJ') id x))
  refine Iff.trans ?_ ((OrientedTangleDiagram.toPD (D.composite (withActive (kink b a) T) J' ν'
      hJ')).slotDart
    (OrientedTangleDiagram.toOrientation (D.composite (withActive (kink b a) T) J' ν'
        hJ'))).apply_eq_iff_eq
  rw [D.slotDart_keptCrossing T J ν hJ J' ν' hJ' x]
  exact (Prod.ext_iff (y := (_, _))).symm

/-- Both ends of the hole are on the component of the curl. -/
theorem placeRel_kinkDart (q : Fin [a, !a].length) (S : Finset (Fin (d + 1)))
    (hS : (0 : Fin (d + 1)) ∈ S) :
    D.PlaceRel (withActive (kink b a) T) S (holePlace T (kink b a) q)
      (Sum.inr ⟨0, Sum.inr ⟨(0 : Fin 1), 3⟩⟩) := by
  have h := (kinkRetraction b a).rep_leads (0 : Fin 1) (3 : Fin 4)
  have h1 : D.PlaceRel (withActive (kink b a) T) S (holePlace T (kink b a) (1 : Fin 2))
      (Sum.inr ⟨0, Sum.inr ⟨(0 : Fin 1), 3⟩⟩) :=
    .symm _ _ (D.placeRel_of_leadsTo T hS h)
  rcases (show q = (0 : Fin 2) ∨ q = (1 : Fin 2) from
    (by decide : ∀ q : Fin 2, q = 0 ∨ q = 1) q) with rfl | rfl
  · exact .trans _ _ _ (D.placeRel_pair (kinkRetraction b a) T hS rfl) h1
  · exact h1

/-- The points at which a free circle through the hole comes to lie are on the component of the
curl. -/
theorem sameThrough_of_not_mem {n : Fin ((D.composite (withActive (strand a) T) J ν hJ)).arcs.loops}
    (hn : n ∉ Set.range (D.keptCircle T J ν hJ J' ν' hJ')) {u : Place (withActive (strand a) T)}
    (hu : D.placePoint (withActive (strand a) T) J ν hJ u = Sum.inr n) :
    SameThrough ((D.composite (withActive (kink b a) T) J' ν' hJ')).linkCode.toUnorientedDiagram
        Finset.univ
      (D.placePoint (withActive (kink b a) T) J' ν' hJ' (holeIncl (kinkRetraction b a) T u))
      (Sum.inl (((D.composite (withActive (kink b a) T) J' ν' hJ')).dartSlot (D.kinkCrossing T J'
          ν' hJ') 3)) := by
  obtain ⟨q, hq⟩ := D.exists_hole_of_not_mem_range (kinkRetraction b a) T J ν hJ J' ν' hJ' hn
  have h0 : D.PlaceRel (withActive (strand a) T) Finset.univ u (holePlace T (strand a) q) := by
    rw [D.placeRel_iff (withActive (strand a) T) J ν hJ]
    exact .inl (hu.trans hq.symm)
  have h1 : D.PlaceRel (withActive (kink b a) T) Finset.univ
      (holeIncl (kinkRetraction b a) T u) (Sum.inr ⟨0, Sum.inr ⟨(0 : Fin 1), 3⟩⟩) :=
    .trans _ _ _ (D.placeRel_holeIncl (kinkRetraction b a) T (Finset.mem_univ _) h0)
      (D.placeRel_kinkDart T q _ (Finset.mem_univ _))
  rw [D.placeRel_iff (withActive (kink b a) T) J' ν' hJ', crossingsIn_univ] at h1
  exact h1.trans (D.sameThrough_placePoint_dart (withActive (kink b a) T) J' ν' hJ' 0 (0 : Fin 1) 3
      _)

theorem circle_iff (n : Fin ((D.composite (withActive (strand a) T) J ν hJ)).arcs.loops) (l : Fin
    ((D.composite (withActive (kink b a) T) J' ν' hJ')).arcs.loops) :
    n = D.keptCircle T J ν hJ J' ν' hJ' l ↔
      D.kinkImage T J ν hJ J' ν' hJ' (Sum.inr n) = Sum.inr l := by
  constructor
  · rintro rfl
    exact D.kinkImage_keptCircle T J ν hJ J' ν' hJ' l
  · intro h
    by_cases hn : n ∈ Set.range (D.keptCircle T J ν hJ J' ν' hJ')
    · obtain ⟨l', rfl⟩ := hn
      rw [D.kinkImage_keptCircle] at h
      rw [Sum.inr_injective h]
    · rw [D.kinkImage_of_not_mem T J ν hJ J' ν' hJ' hn] at h
      exact absurd h Sum.inl_ne_inr

theorem kinkPoint_circle_iff (n : Fin ((D.composite (withActive (strand a) T) J ν hJ)).arcs.loops)
    (l : Fin ((D.composite (withActive (kink b a) T) J' ν' hJ')).arcs.loops) :
    Canon.LinkHomology.kinkPoint (D := ((D.composite (withActive (strand a) T) J ν
        hJ)).linkCode.toUnorientedDiagram)
        (D' := (D.kinkCode T J ν hJ J' ν' hJ').toUnorientedDiagram)
        (D.kinkData T J ν hJ J' ν' hJ').crossing (D.kinkData T J ν hJ J' ν' hJ').s
        (D.circleOrder T J ν hJ J' ν' hJ' n) = Sum.inr l ↔
      n = D.keptCircle T J ν hJ J' ν' hJ' l := by
  rw [D.circle_iff T J ν hJ J' ν' hJ']
  constructor
  · intro h
    exact congrArg (D.orderBack T J ν hJ J' ν' hJ').point h
  · intro h
    rcases hp : Canon.LinkHomology.kinkPoint (D := ((D.composite (withActive (strand a) T) J ν
        hJ)).linkCode.toUnorientedDiagram)
      (D' := (D.kinkCode T J ν hJ J' ν' hJ').toUnorientedDiagram)
      (D.kinkData T J ν hJ J' ν' hJ').crossing (D.kinkData T J ν hJ J' ν' hJ').s
      (D.circleOrder T J ν hJ J' ν' hJ' n) with x | j
    · have h' : (D.orderBack T J ν hJ J' ν' hJ').point (Sum.inl x) = Sum.inr l := hp ▸ h
      exact absurd h' Sum.inl_ne_inr
    · have h' : (D.orderBack T J ν hJ J' ν' hJ').point (Sum.inr j) = Sum.inr l := hp ▸ h
      exact congrArg Sum.inr (Sum.inr_injective h')

/-- The component to which a free circle is tied. -/
theorem loopOnStrand_iff_onComponent (n : Fin ((D.composite (withActive (strand a) T) J ν
    hJ)).arcs.loops)
    (y : Fin ((D.composite (withActive (kink b a) T) J' ν' hJ')).numCrossings × Fin 4) :
    D.toPlanarArcCode.toArcDiagram.LoopOnStrand (pieces (strand a) T) (pieces (kink b a) T) ν true n
        ((OrientedTangleDiagram.toPD (D.composite (withActive (kink b a) T) J' ν' hJ')).slotDart
          (OrientedTangleDiagram.toOrientation (D.composite (withActive (kink b a) T) J' ν' hJ'))
              y) ↔
      (D.kinkCode T J ν hJ J' ν' hJ').OnComponent
        (Canon.LinkHomology.kinkPoint (D := ((D.composite (withActive (strand a) T) J ν
            hJ)).linkCode.toUnorientedDiagram)
          (D' := (D.kinkCode T J ν hJ J' ν' hJ').toUnorientedDiagram)
          (D.kinkData T J ν hJ J' ν' hJ').crossing (D.kinkData T J ν hJ J' ν' hJ').s
          (D.circleOrder T J ν hJ J' ν' hJ' n))
        ((D.kinkOrder T J ν hJ J' ν' hJ').symm y.1, y.2) := by
  rw [D.loopOnStrand_hole_iff (kinkRetraction b a) T J ν hJ J' ν' hJ']
  by_cases hn : n ∈ Set.range (D.keptCircle T J ν hJ J' ν' hJ')
  · obtain ⟨l, rfl⟩ := hn
    rw [(D.kinkPoint_circle_iff T J ν hJ J' ν' hJ' _ l).2 rfl]
    refine iff_of_false ?_ fun ⟨z, hz, _⟩ => Sum.inr_ne_inl hz
    rintro ⟨u, hu, h⟩
    rw [(D.placePoint_holeIncl_inr_iff (kinkRetraction b a) T J ν hJ J' ν' hJ' u l).2 hu] at h
    exact Sum.inl_ne_inr h.symm.eq_inr
  · have hspec : ¬(D.circleOrder T J ν hJ J' ν' hJ' n : ℕ) < ((D.composite (withActive (kink b a)
      T) J' ν' hJ')).arcs.loops :=
      (D.exists_circleOrder T J ν hJ J' ν' hJ').choose_spec.2 n hn
    have hpt : Canon.LinkHomology.kinkPoint (D := ((D.composite (withActive (strand a) T) J ν
        hJ)).linkCode.toUnorientedDiagram)
        (D' := (D.kinkCode T J ν hJ J' ν' hJ').toUnorientedDiagram)
        (D.kinkData T J ν hJ J' ν' hJ').crossing (D.kinkData T J ν hJ J' ν' hJ').s
        (D.circleOrder T J ν hJ J' ν' hJ' n) =
        (D.kinkData T J ν hJ J' ν' hJ').strandPoint := dif_neg hspec
    rw [hpt]
    let e : Fin ((D.composite (withActive (kink b a) T) J' ν' hJ')).numCrossings × Fin 4 ≃
        Fin (D.kinkCode T J ν hJ J' ν' hJ').numCrossings × Fin 4 :=
      ((D.kinkOrder T J ν hJ J' ν' hJ').symm).prodCongr (Equiv.refl _)
    set x₀ := ((D.composite (withActive (kink b a) T) J' ν' hJ')).dartSlot (D.kinkCrossing T J' ν'
        hJ') 3
    have hx₀ : e x₀ = (D.kinkCode T J ν hJ J' ν' hJ').opposite
        ((D.kinkData T J ν hJ J' ν' hJ').crossing, (D.kinkData T J ν hJ J' ν' hJ').s) := by
      show e (((D.composite (withActive (kink b a) T) J' ν' hJ')).dartSlot _ 3) = _
      rw [D.dartSlot_kinkCrossing T J' ν' hJ' 3]
      exact Prod.ext ((Equiv.symm_apply_eq _).2 (D.kinkOrder_last T J ν hJ J' ν' hJ').symm) rfl
    have hcl := Canon.closureUnder_map e (f := ((D.composite (withActive (kink b a) T) J' ν'
        hJ')).linkCode.edge)
      (f' := (D.kinkCode T J ν hJ J' ν' hJ').edge) (g := ((D.composite (withActive (kink b a) T) J'
          ν' hJ')).linkCode.opposite)
      (g' := (D.kinkCode T J ν hJ J' ν' hJ').opposite)
      (fun z => (Canon.LinkDiagram.renumber_edge (D := ((D.composite (withActive (kink b a) T) J'
          ν' hJ')).linkCode) _ z).symm)
      (fun _ => rfl) x₀
    rw [hx₀] at hcl
    constructor
    · rintro ⟨u, hu, h⟩
      refine ⟨_, rfl, ?_⟩
      rw [← hcl]
      refine Finset.mem_image_of_mem e ?_
      rw [Canon.UnorientedDiagram.mem_closureUnder_opposite_iff]
      have h' := (D.sameThrough_of_not_mem T J ν hJ J' ν' hJ' hn hu).symm.trans h
      rcases h' with h' | ⟨x, z, hx, hz, h'⟩
      · rw [show y = x₀ from (Sum.inl_injective h').symm]
      · obtain rfl := Sum.inl_injective hx
        obtain rfl := Sum.inl_injective hz
        unfold Canon.UnorientedDiagram.throughSetoid at h'
        rwa [passThrough_univ] at h'
    · rintro ⟨z, hz, h⟩
      obtain rfl := Sum.inl_injective hz
      rw [← hcl] at h
      obtain ⟨w, hw, hwy⟩ := Finset.mem_image.1 h
      obtain rfl : w = y := e.injective hwy
      rw [Canon.UnorientedDiagram.mem_closureUnder_opposite_iff] at hw
      obtain ⟨q, hq⟩ := D.exists_hole_of_not_mem_range (kinkRetraction b a) T J ν hJ J' ν' hJ' hn
      refine ⟨_, hq, (D.sameThrough_of_not_mem T J ν hJ J' ν' hJ' hn hq).trans
        (.inr ⟨_, _, rfl, rfl, ?_⟩)⟩
      unfold Canon.UnorientedDiagram.throughSetoid
      rw [passThrough_univ]
      exact hw

/-- **The move between the codes underlies the first move that puts the curl in.** -/
theorem underlies_kinkStep :
    (D.kinkStep T J ν hJ J' ν' hJ').Underlies
      (MovieStep.act D (.r1Inv b a) T J ν hJ J' ν' hJ').toKnot := by
  refine ⟨rfl, fun x y => ?_, fun k l => ?_, fun k y => ?_, fun x l => ?_⟩
  · show actDart (strand a) (kink b a) T _ _ ↔ _
    rw [D.actDart_hole_iff (kinkRetraction b a) T J ν hJ J' ν' hJ',
      Canon.LinkHomology.DressedStep.stepRel_crossing_iff]
    refine (D.slotDart_pair_iff T J ν hJ J' ν' hJ' x y).trans (and_congr_left' ?_)
    constructor
    · intro h
      exact ⟨_, rfl, (D.kinkOrder_castSucc T J ν hJ J' ν' hJ' x.1).trans h.symm⟩
    · rintro ⟨_, rfl, h⟩
      exact h.symm.trans (D.kinkOrder_castSucc T J ν hJ J' ν' hJ' x.1)
  · show actLoop D.toPlanarArcCode.toArcDiagram (strand a) (kink b a) T ν ν' k l ↔ _
    rw [D.actLoop_hole_iff (kinkRetraction b a) T J ν hJ J' ν' hJ',
      Canon.LinkHomology.DressedStep.stepRel_circle_iff]
    constructor
    · intro h
      exact ⟨l, (D.kinkPoint_circle_iff T J ν hJ J' ν' hJ' k l).2 h, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact (D.kinkPoint_circle_iff T J ν hJ J' ν' hJ' k j).1 hj
  · show D.toPlanarArcCode.toArcDiagram.LoopOnStrand (pieces (strand a) T) (pieces (kink b a) T) ν
      true k _ ↔ _
    refine (D.loopOnStrand_iff_onComponent T J ν hJ J' ν' hJ' k y).trans
      (Iff.trans ?_ (Canon.LinkHomology.DressedStep.stepRel_circleSlot_iff _ _ _).symm)
    constructor
    · intro h
      exact ⟨_, h, Equiv.apply_symm_apply _ _⟩
    · rintro ⟨c, hc, h⟩
      rw [show (D.kinkOrder T J ν hJ J' ν' hJ').symm y.1 = c from
        (Equiv.symm_apply_eq _).2 h.symm]
      exact hc
  · show D.toPlanarArcCode.toArcDiagram.LoopOnStrand (pieces (kink b a) T) (pieces (strand a) T) ν'
      true l _ ↔ _
    refine iff_of_false
      (D.not_loopOnStrand_hole_back (kinkRetraction b a) T J ν hJ J' ν' hJ' l x) ?_
    rintro (⟨_, ⟨_, h, -⟩ | ⟨_, -, h⟩, -⟩ | ⟨_, -, h⟩) <;> exact h.elim

/-- **The move between the codes underlies the first move that takes the curl out.** -/
theorem underlies_unkinkStep :
    (D.unkinkStep T J ν hJ J' ν' hJ').Underlies
      (MovieStep.act D (.r1 b a) T J' ν' hJ' J ν hJ).toKnot := by
  refine ⟨rfl, fun x y => ?_, fun k l => ?_, fun k y => ?_, fun x l => ?_⟩
  · show actDart (kink b a) (strand a) T _ _ ↔ _
    rw [D.actDart_hole_back_iff (kinkRetraction b a) T J ν hJ J' ν' hJ',
      Canon.LinkHomology.DressedStep.stepRel_crossing_iff]
    refine Iff.trans ?_ ((D.slotDart_pair_iff T J ν hJ J' ν' hJ' y x).trans
      (and_congr ?_ eq_comm))
    · exact and_congr_right' eq_comm
    constructor
    · intro h
      refine ⟨y.1, ?_, rfl⟩
      show (D.kinkOrder T J ν hJ J' ν' hJ').symm x.1 = y.1.castSucc
      exact (Equiv.symm_apply_eq _).2 (h.trans (D.kinkOrder_castSucc T J ν hJ J' ν' hJ' y.1).symm)
    · rintro ⟨c, hc, hy⟩
      obtain rfl : c = y.1 := hy
      exact ((Equiv.symm_apply_eq _).1 hc).trans (D.kinkOrder_castSucc T J ν hJ J' ν' hJ' y.1)
  · show actLoop D.toPlanarArcCode.toArcDiagram (kink b a) (strand a) T ν' ν k l ↔ _
    rw [D.actLoop_hole_back_iff (kinkRetraction b a) T J ν hJ J' ν' hJ',
      Canon.LinkHomology.DressedStep.stepRel_circle_iff]
    constructor
    · intro h
      exact ⟨_, (D.kinkPoint_circle_iff T J ν hJ J' ν' hJ' l k).2 h, Equiv.symm_apply_apply _ _⟩
    · rintro ⟨j, hj, rfl⟩
      refine (D.kinkPoint_circle_iff T J ν hJ J' ν' hJ' _ k).1 ?_
      erw [Equiv.apply_symm_apply]
      exact hj
  · show D.toPlanarArcCode.toArcDiagram.LoopOnStrand (pieces (kink b a) T) (pieces (strand a) T) ν'
      true k _ ↔ _
    refine iff_of_false
      (D.not_loopOnStrand_hole_back (kinkRetraction b a) T J ν hJ J' ν' hJ' k y) ?_
    rw [Canon.LinkHomology.DressedStep.stepRel_circleSlot_iff]
    rintro ⟨_, h, -⟩
    exact h.elim
  · show D.toPlanarArcCode.toArcDiagram.LoopOnStrand (pieces (strand a) T) (pieces (kink b a) T) ν
      true l _ ↔ _
    refine (D.loopOnStrand_iff_onComponent T J ν hJ J' ν' hJ' l x).trans ?_
    constructor
    · intro h
      exact .inl ⟨_, .inr ⟨_, rfl, h⟩, (Equiv.symm_apply_apply _ l).symm⟩
    · rintro (⟨j, ⟨_, h, -⟩ | ⟨c, hc, hj⟩, hl⟩ | ⟨_, -, h⟩)
      · exact h.elim
      · obtain rfl : c = _ := hc
        rw [show D.circleOrder T J ν hJ J' ν' hJ' l = j from (Equiv.eq_symm_apply _).1 hl]
        exact hj
      · exact h.elim

/-- **The colours on the left are kept.** -/
theorem leftColour_kinkImage (p : MarkedPoint ((D.composite (withActive (strand a) T) J ν
    hJ)).linkCode.toUnorientedDiagram) :
    ((D.composite (withActive (kink b a) T) J' ν' hJ')).leftColour (D.kinkImage T J ν hJ J' ν' hJ'
        p) = ((D.composite (withActive (strand a) T) J ν hJ)).leftColour p := by
  rcases p with x | n
  · obtain ⟨k, p, rfl⟩ := ((D.composite (withActive (strand a) T) J ν hJ)).exists_dartSlot_eq x
    obtain ⟨j, c, rfl⟩ := D.exists_succ_eq (kinkRetraction b a) T J ν hJ k
    rw [kinkImage_inl]
    erw [← D.dartSlot_crossIncl (kinkRetraction b a) T J ν hJ J' ν' hJ', crossIncl_succ]
    exact D.leftColour_dart_eq T J ν hJ J' ν' hJ' j c p
  by_cases hn : n ∈ Set.range (D.keptCircle T J ν hJ J' ν' hJ')
  · obtain ⟨l, rfl⟩ := hn
    rw [kinkImage_keptCircle]
    rcases D.exists_loop_cases (withActive (kink b a) T) J' ν' hJ' l with
      ⟨l, rfl⟩ | ⟨i, l, rfl⟩ | ⟨γ, rfl⟩
    · unfold keptCircle
      rw [circleIncl_arcLoopNumber]
      exact D.leftColour_arcLoopNumber_eq T J ν hJ J' ν' hJ' l
    · cases i using Fin.cases with
      | zero => exact l.elim0
      | succ j =>
        unfold keptCircle
        erw [circleIncl_pieceLoopNumber]
        exact D.leftColour_pieceLoopNumber_eq T J ν hJ J' ν' hJ' j l
    · obtain ⟨z, hz⟩ := exists_mk_inl_eq_of_substLoop D.toPlanarArcCode.toArcDiagram _ γ
      have h' : D.placePoint (withActive (kink b a) T) J' ν' hJ' (Sum.inl z) =
          Sum.inr (D.seamNumber (withActive (kink b a) T) J' ν' hJ' γ) :=
        (D.placePoint_eq_seam_iff (withActive (kink b a) T) J' ν' hJ' _ γ).2 hz
      have h := (D.placePoint_holeIncl_inr_iff (kinkRetraction b a) T J ν hJ J' ν' hJ'
        (Sum.inl z) _).1 h'
      rw [← h', ← h]
      exact D.leftColour_placePoint_inl_eq T J ν hJ J' ν' hJ' z
  · rw [D.kinkImage_of_not_mem T J ν hJ J' ν' hJ' hn]
    obtain ⟨q, hq⟩ := D.exists_hole_of_not_mem_range (kinkRetraction b a) T J ν hJ J' ν' hJ' hn
    have hX : D.placePoint (withActive (strand a) T) J ν hJ
        (Sum.inl (Sum.inr ⟨0, (1 : Fin 2)⟩)) = Sum.inr n := by
      have h1 : D.PlaceRel (withActive (strand a) T) Finset.univ
          (Sum.inl (Sum.inr ⟨0, (1 : Fin 2)⟩)) (holePlace T (strand a) q) := by
        refine .trans _ (holePlace T (strand a) (1 : Fin 2)) _ (.rel _ _ (.inr rfl)) ?_
        rcases (show q = (0 : Fin 2) ∨ q = (1 : Fin 2) from
          (by decide : ∀ q : Fin 2, q = 0 ∨ q = 1) q) with rfl | rfl
        · exact .rel _ _ (.inl rfl)
        · exact .refl _
      rw [D.placeRel_iff (withActive (strand a) T) J ν hJ, hq] at h1
      exact h1.eq_inr
    rw [← hX, ← D.leftColour_placePoint_inl_eq T J ν hJ J' ν' hJ']
    refine Canon.LinkHomology.colour_eq_of_sameThrough
      ((D.composite (withActive (kink b a) T) J' ν' hJ')).isLeftColouring_leftColour ?_
    refine ((D.sameThrough_placePoint_of_curve (withActive (kink b a) T) J' ν' hJ' ?_ ∅).trans
      (D.sameThrough_placePoint_dart (withActive (kink b a) T) J' ν' hJ' 0 (0 : Fin 1) 3 ∅)).symm
    refine (curveSetoid_iff_eqvGen _ _ _ _).2
      (.trans _ (holePlace T (kink b a) (1 : Fin 2)) _ (.rel _ _ (.inr rfl)) (.rel _ _ (.inl ?_)))
    exact (show ∀ b a : Bool, (kink b a).arcs.pair (Sum.inl (1 : Fin 2)) =
      Sum.inr ⟨(0 : Fin 1), 3⟩ by decide +kernel) b a ▸ rfl

theorem compat_kinkStep :
    (D.kinkStep T J ν hJ J' ν' hJ').Compat ((D.composite (withActive (strand a) T) J ν
        hJ)).leftColour ((D.composite (withActive (kink b a) T) J' ν' hJ')).leftColour := by
  refine ⟨fun q => ((D.composite (withActive (strand a) T) J ν hJ)).leftColour
      ((D.circleRelabellingBack T J ν hJ J' ν' hJ').point q),
    fun q => ((D.composite (withActive (kink b a) T) J' ν' hJ')).leftColour ((D.orderBack T J ν hJ
        J' ν' hJ').point q), fun p => ?_,
    fun q => ?_, fun _ => rfl⟩
  · refine congrArg _ ?_
    rcases p with x | k
    · rfl
    · exact congrArg Sum.inr (Equiv.symm_apply_apply _ k)
  · have hq : (D.circleRelabelling T J ν hJ J' ν' hJ').point
        ((D.circleRelabellingBack T J ν hJ J' ν' hJ').point q) = q := by
      rcases q with x | k
      · rfl
      · exact congrArg Sum.inr (Equiv.apply_symm_apply _ k)
    have h := D.leftColour_kinkImage T J ν hJ J' ν' hJ'
      ((D.circleRelabellingBack T J ν hJ J' ν' hJ').point q)
    unfold kinkImage at h
    rwa [hq] at h

theorem compat_unkinkStep :
    (D.unkinkStep T J ν hJ J' ν' hJ').Compat ((D.composite (withActive (kink b a) T) J' ν'
        hJ')).leftColour ((D.composite (withActive (strand a) T) J ν hJ)).leftColour := by
  refine ⟨fun q => ((D.composite (withActive (kink b a) T) J' ν' hJ')).leftColour ((D.orderBack T J
      ν hJ J' ν' hJ').point q),
    fun q => ((D.composite (withActive (strand a) T) J ν hJ)).leftColour ((D.circleRelabellingBack
        T J ν hJ J' ν' hJ').point q),
    fun p => ?_, fun q => ?_, fun _ => rfl⟩
  · refine congrArg _ ?_
    rcases p with ⟨c, v⟩ | k
    · exact congrArg Sum.inl (Prod.ext (Equiv.apply_symm_apply _ c) rfl)
    · rfl
  · have hq : (D.circleRelabelling T J ν hJ J' ν' hJ').point
        ((D.circleRelabellingBack T J ν hJ J' ν' hJ').point q) = q := by
      rcases q with x | k
      · rfl
      · exact congrArg Sum.inr (Equiv.apply_symm_apply _ k)
    have h := D.leftColour_kinkImage T J ν hJ J' ν' hJ'
      ((D.circleRelabellingBack T J ν hJ J' ν' hJ').point q)
    unfold kinkImage at h
    rwa [hq] at h

end BarNatan.OrientedPlanarArcCode
