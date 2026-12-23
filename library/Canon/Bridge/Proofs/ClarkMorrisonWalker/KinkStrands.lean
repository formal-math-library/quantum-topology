/-
The strands of the states at a first move inside a diagram, on the codes.
-/
import Canon.Bridge.Proofs.BarNatan.KinkSurface
import Canon.Bridge.Proofs.BarNatan.SaddlePieces
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.StrandPoints

/-!
# The strands at a curl

In a state that resolves the crossing of the curl along the directions, the two ends of the hole
lie on one strand, so the image of a point of the composite with the strand lies on the strand of
the place at that point.

## Main results

* `BarNatan.OrientedPlanarArcCode.isPositive_kinkCrossing`;
* `BarNatan.OrientedPlanarArcCode.cutSetoid_kinkImage`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace BarNatan.OrientedPlanarArcCode

open ArcDiagram
open Canon.ClarkMorrisonWalker (cutSetoid cutSetoid_edge cutSetoid_orientedPartner orientedPartner)
open Canon.LinkHomology (MarkedPoint SameThrough)
open OrientedTangleDiagram (kink strand)

/-- Points on one edge are on one strand of every state. -/
theorem cutSetoid_of_sameThrough {E : Canon.LinkDiagram} {P : Fin E.numCrossings → Prop}
    {p q : MarkedPoint E.toUnorientedDiagram} (h : SameThrough E.toUnorientedDiagram ∅ p q) :
    cutSetoid E P p q := by
  rcases h with rfl | ⟨x, y, rfl, rfl, h⟩
  · exact Setoid.refl' _ _
  induction h with
  | rel x y h =>
    rcases h with rfl | rfl
    · exact cutSetoid_edge x
    · simp only [Canon.UnorientedDiagram.passThrough, Finset.notMem_empty, if_false]
      exact Setoid.refl' _ _
  | refl => exact Setoid.refl' _ _
  | symm _ _ _ ih => exact Setoid.symm' _ ih
  | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'

/-- Two names of one place are on one strand of every state. -/
theorem cutSetoid_of_samePlace {E : Canon.LinkDiagram} {P : Fin E.numCrossings → Prop}
    {p q : MarkedPoint E.toUnorientedDiagram} (h : E.SamePlace p q) : cutSetoid E P p q := by
  rcases h with rfl | ⟨x, rfl, rfl⟩
  · exact Setoid.refl' _ _
  · exact Setoid.symm' _ (cutSetoid_edge x)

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

/-- The crossing of the curl is positive unless the curl is negative. -/
theorem isPositive_kinkCrossing :
    (D.composite (withActive (kink b a) T) J' ν' hJ').linkCode.isPositive
      (D.kinkCrossing T J' ν' hJ') = !b := by
  have h : ∀ b a : Bool, positiveBit ((kink b a).oddOver (0 : Fin 1))
      ((kink b a).start (Sum.inr ⟨(0 : Fin 1), 0⟩))
      ((kink b a).start (Sum.inr ⟨(0 : Fin 1), 1⟩)) = !b := by
    decide +kernel
  exact (D.isPositive_composite (withActive (kink b a) T) J' ν' hJ' 0 (0 : Fin 1)).trans (h b a)

/-- Resolved along the directions, the curl joins its darts `0` and `3`. -/
theorem orientedPartner_kinkCrossing :
    orientedPartner (D.composite (withActive (kink b a) T) J' ν' hJ').linkCode
        ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J' ν' hJ')
          0) =
      (D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J' ν' hJ')
          3 := by
  have hp := D.isPositive_kinkCrossing T J' ν' hJ'
  have hs := D.kinkSlot_parity T J' ν' hJ'
  have key : ∀ (s : Fin 4) (b : Bool), ((s : ℕ) % 2 = 0 ↔ b = false) →
      (if b = true then ![3, 2, 1, 0] (s + (0 - 1)) else ![1, 0, 3, 2] (s + (0 - 1)) : Fin 4) =
        s + (3 - 1) := by
    decide
  rw [D.dartSlot_kinkCrossing T J' ν' hJ' 0, D.dartSlot_kinkCrossing T J' ν' hJ' 3]
  refine Prod.ext rfl (Eq.trans ?_ (key _ b hs))
  show (if _ ∈ Finset.univ.filter _ then _ else _) = _
  refine if_congr ?_ rfl rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hp]
  simp

variable {P : Fin (D.composite (withActive (kink b a) T) J' ν' hJ').numCrossings → Prop}
  (hP : ¬P (D.kinkCrossing T J' ν' hJ'))
include hP

/-- Both ends of the hole are on the strand through the curl. -/
theorem cutSetoid_holePlace (q : Fin [a, !a].length) :
    cutSetoid (D.composite (withActive (kink b a) T) J' ν' hJ').linkCode P
      (D.placePoint (withActive (kink b a) T) J' ν' hJ' (holePlace T (kink b a) q))
      (Sum.inl ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot
        (D.kinkCrossing T J' ν' hJ') 3)) := by
  have hend : ∀ (q : Fin [a, !a].length) (p : Fin 4),
      (kink b a).arcs.pair (Sum.inl q) = Sum.inr ⟨(0 : Fin 1), p⟩ →
      cutSetoid (D.composite (withActive (kink b a) T) J' ν' hJ').linkCode P
        (D.placePoint (withActive (kink b a) T) J' ν' hJ' (holePlace T (kink b a) q))
        (Sum.inl ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot
          (D.kinkCrossing T J' ν' hJ') p)) := fun q p h =>
    cutSetoid_of_sameThrough
      ((D.sameThrough_placePoint_of_curve (withActive (kink b a) T) J' ν' hJ'
        ((curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inl (h ▸ rfl)))) ∅).trans
        (D.sameThrough_placePoint_dart (withActive (kink b a) T) J' ν' hJ' 0 (0 : Fin 1) p ∅))
  rcases (show q = (0 : Fin 2) ∨ q = (1 : Fin 2) from
    (by decide : ∀ q : Fin 2, q = 0 ∨ q = 1) q) with rfl | rfl
  · refine Setoid.trans' _ (hend (0 : Fin 2) 0 ((show ∀ b a : Bool, (kink b a).arcs.pair
      (Sum.inl (0 : Fin 2)) = Sum.inr ⟨(0 : Fin 1), 0⟩ by decide +kernel) b a)) ?_
    rw [← D.orientedPartner_kinkCrossing T J' ν' hJ']
    exact cutSetoid_orientedPartner hP
  · exact hend (1 : Fin 2) 3 ((show ∀ b a : Bool, (kink b a).arcs.pair
      (Sum.inl (1 : Fin 2)) = Sum.inr ⟨(0 : Fin 1), 3⟩ by decide +kernel) b a)

include J ν hJ in
/-- Places on one edge of the composite with the strand are on one strand of the state. -/
theorem cutSetoid_holeIncl_congr {u v : Place (withActive (strand a) T)}
    (huv : SameThrough (D.composite (withActive (strand a) T) J ν hJ).linkCode.toUnorientedDiagram ∅
      (D.placePoint (withActive (strand a) T) J ν hJ u)
      (D.placePoint (withActive (strand a) T) J ν hJ v)) :
    cutSetoid (D.composite (withActive (kink b a) T) J' ν' hJ').linkCode P
      (D.placePoint (withActive (kink b a) T) J' ν' hJ' (holeIncl (kinkRetraction b a) T u))
      (D.placePoint (withActive (kink b a) T) J' ν' hJ' (holeIncl (kinkRetraction b a) T v)) := by
  rw [← crossingsIn_empty D (withActive (strand a) T) J ν hJ, ← D.placeRel_iff] at huv
  induction huv with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · by_cases hx : ∀ q, x ≠ holePlace T (strand a) q
      · rw [D.holeIncl_arc (kinkRetraction b a) T hx]
        exact cutSetoid_of_sameThrough (D.sameThrough_placePoint_of_curve (withActive (kink b a) T)
          J' ν' hJ' ((curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inl rfl))) ∅)
      · push Not at hx
        obtain ⟨q, rfl⟩ := hx
        refine Setoid.trans' _ (D.cutSetoid_holePlace T J' ν' hJ' hP q) (Setoid.symm' _ ?_)
        show cutSetoid _ P (D.placePoint (withActive (kink b a) T) J' ν' hJ'
          (Sum.inr ⟨0, holeEnd (kinkRetraction b a) T 0
            ((strand a).arcs.pair (Sum.inl q))⟩)) _
        rw [show (strand a).arcs.pair (Sum.inl q) = _ from TangleDiagram.pair_strand q]
        exact D.cutSetoid_holePlace T J' ν' hJ' hP _
    · rw [passSeam_empty, holeIncl_seam (kinkRetraction b a) T x]
      exact cutSetoid_of_sameThrough (D.sameThrough_placePoint_of_curve (withActive (kink b a) T)
        J' ν' hJ' ((curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inr rfl))) ∅)
  | refl => exact Setoid.refl' _ _
  | symm _ _ _ ih => exact Setoid.symm' _ ih
  | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'

/-- **The image of the point at a place is on the strand of that place.** -/
theorem cutSetoid_kinkImage (u : Place (withActive (strand a) T)) :
    cutSetoid (D.composite (withActive (kink b a) T) J' ν' hJ').linkCode P
      (D.kinkImage T J ν hJ J' ν' hJ' (D.placePoint (withActive (strand a) T) J ν hJ u))
      (D.placePoint (withActive (kink b a) T) J' ν' hJ' (holeIncl (kinkRetraction b a) T u)) := by
  rcases hu : D.placePoint (withActive (strand a) T) J ν hJ u with x | n
  · rw [kinkImage_inl]
    refine Setoid.trans' _ ?_ (D.cutSetoid_holeIncl_congr T J ν hJ J' ν' hJ' hP
      (u := D.slotPlace (withActive (strand a) T) J ν hJ x) (v := u) (by
        rw [hu]; exact D.sameThrough_slotPlace (withActive (strand a) T) J ν hJ x ∅))
    erw [← D.slotPlace_crossIncl (kinkRetraction b a) T J ν hJ J' ν' hJ']
    exact Setoid.symm' _ (cutSetoid_of_sameThrough
      (D.sameThrough_slotPlace (withActive (kink b a) T) J' ν' hJ' _ ∅))
  · by_cases hn : n ∈ Set.range (D.keptCircle T J ν hJ J' ν' hJ')
    · obtain ⟨l, rfl⟩ := hn
      rw [kinkImage_keptCircle,
        (D.placePoint_holeIncl_inr_iff (kinkRetraction b a) T J ν hJ J' ν' hJ' u l).2 hu]
    · rw [D.kinkImage_of_not_mem T J ν hJ J' ν' hJ' hn]
      obtain ⟨q, hq⟩ := D.exists_hole_of_not_mem_range (kinkRetraction b a) T J ν hJ J' ν' hJ' hn
      refine Setoid.trans' _ (Setoid.symm' _ (D.cutSetoid_holePlace T J' ν' hJ' hP q))
        (Setoid.symm' _ ?_)
      exact D.cutSetoid_holeIncl_congr T J ν hJ J' ν' hJ' hP
        (u := u) (v := holePlace T (strand a) q) (by rw [hu, hq]; exact .inl rfl)

end BarNatan.OrientedPlanarArcCode
