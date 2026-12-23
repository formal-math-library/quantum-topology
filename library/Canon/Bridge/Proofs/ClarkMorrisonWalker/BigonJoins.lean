/-
The joins of a second move inside a diagram, on the codes.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.BigonStrands
import Canon.Bridge.Proofs.ClarkMorrisonWalker.KinkJoins

/-!
# The joins of a second move

At any two states the joins of a second move inside a diagram, which has none in its hole, and
those of the second move of the codes put the same points on one region: a point off the bigon
lies on a region with the strand of the flat composite below it.

## Main definitions and results

* `ClarkMorrisonWalker.bigonLink`, `ClarkMorrisonWalker.bigonActJoin`: the two kinds of joins;
* `ClarkMorrisonWalker.regionPoints_of_actJoin_bigon`,
  `ClarkMorrisonWalker.regionPoints_of_bigonLink`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

open BarNatan BarNatan.OrientedPlanarArcCode
open BarNatan.OrientedTangleDiagram (bigon parallel)
open Canon.ClarkMorrisonWalker (EndPoint IsDisorientedAt bigonJoin cutSetoid exists_bigonJoin
  regionPoints)
open Canon.ClarkMorrisonWalker.BigonPoints (strandBelow regionKey pieces_sup_join)
open Canon.LinkHomology (MarkedPoint)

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

/-- The points of the two codes that a second move of the codes joins. -/
abbrev bigonLink (p q : EndPoint (D.flatComposite T J ν hJ).linkCode
    (D.bigonComposite T J' ν' hJ').linkCode) : Prop :=
  bigonJoin (D.bigonTwoData T J ν hJ J' ν' hJ')
    (Sum.map id (D.renumberedPoint T J ν hJ J' ν' hJ') p)
    (Sum.map id (D.renumberedPoint T J ν hJ J' ν' hJ') q)

/-- The joins of a second move inside a diagram, read on the codes. -/
abbrev bigonActJoin (p q : EndPoint (D.flatComposite T J ν hJ).linkCode
    (D.bigonComposite T J' ν' hJ').linkCode) : Prop :=
  ActJoin D T J ν hJ J' ν' hJ' (fun _ _ => False)
    (Sum.map (codePoint _) (codePoint _) p) (Sum.map (codePoint _) (codePoint _) q)

/-- The strand of the flat composite below a point of the composite with the bigon. -/
abbrev strandUnder (B : Finset (Fin (D.flatComposite T J ν hJ).numCrossings))
    (q : MarkedPoint (D.bigonComposite T J' ν' hJ').linkCode.toUnorientedDiagram) :
    Quotient (cutSetoid (D.flatComposite T J ν hJ).linkCode
      (IsDisorientedAt (D.flatComposite T J ν hJ).linkCode B)) :=
  strandBelow (D.bigonTwoData T J ν hJ J' ν' hJ') B (D.renumberedPoint T J ν hJ J' ν' hJ' q)

variable {B : Finset (Fin (D.flatComposite T J ν hJ).numCrossings)}
  {B' : Finset (Fin (D.bigonComposite T J' ν' hJ').numCrossings)}

/-- A joined pair stands over the strand of its lower point, off the bigon. -/
theorem exists_of_bigonLink {p q : EndPoint (D.flatComposite T J ν hJ).linkCode
      (D.bigonComposite T J' ν' hJ').linkCode} (h : bigonLink D T J ν hJ J' ν' hJ' p q) :
    ∃ P Q, p = Sum.inl P ∧ q = Sum.inr Q ∧ D.IsOuter T J ν hJ J' ν' hJ' Q ∧
      strandUnder D T J ν hJ J' ν' hJ' B Q = Quotient.mk _ P := by
  rcases p with P | P
  swap
  · exact h.elim
  rcases q with Q | Q
  · rcases P with P | P <;> exact h.elim
  obtain ⟨_, _, -, eQ, hout, -⟩ := Canon.ClarkMorrisonWalker.bigonJoin_spec h
  obtain rfl := Sum.inr_injective eQ
  refine ⟨P, Q, rfl, rfl, hout, ?_⟩
  have e : regionKey (D.bigonTwoData T J ν hJ J' ν' hJ') B (Sum.inl P) =
      regionKey (D.bigonTwoData T J ν hJ J' ν' hJ') B
        (Sum.inr (D.renumberedPoint T J ν hJ J' ν' hJ' Q)) := by
    have hj : Relation.EqvGen.setoid (bigonJoin (D.bigonTwoData T J ν hJ J' ν' hJ')) ≤
        Setoid.ker (regionKey (D.bigonTwoData T J ν hJ J' ν' hJ') B) :=
      le_sup_right.trans (pieces_sup_join (D.bigonTwoData T J ν hJ J' ν' hJ') B).le
    exact hj (Relation.EqvGen.rel _ _ h)
  rw [regionKey, regionKey, if_neg hout] at e
  exact (Sum.inl_injective e).symm

/-- A point off the bigon is on a region with the strand below it, by the move of the codes. -/
theorem regionPoints_bigonLink_of_strandUnder
    {P : MarkedPoint (D.flatComposite T J ν hJ).linkCode.toUnorientedDiagram}
    {Q : MarkedPoint (D.bigonComposite T J' ν' hJ').linkCode.toUnorientedDiagram}
    (hQ : D.IsOuter T J ν hJ J' ν' hJ' Q)
    (h : strandUnder D T J ν hJ J' ν' hJ' B Q = Quotient.mk _ P) :
    regionPoints B B' (bigonLink D T J ν hJ J' ν' hJ') (Sum.inl P) (Sum.inr Q) := by
  obtain ⟨P', hP'⟩ := exists_bigonJoin hQ
  obtain ⟨_, _, e, e', -, h'⟩ := exists_of_bigonLink D T J ν hJ J' ν' hJ' (B := B)
    (p := Sum.inl P') (q := Sum.inr Q) hP'
  obtain rfl := Sum.inl_injective e
  obtain rfl := Sum.inr_injective e'
  exact Setoid.trans' _ (regionPoints_lower (Quotient.exact (h.symm.trans h')))
    (regionPoints_join hP')

/-- **What the second move inside a diagram joins** is on one region by the move of the codes. -/
theorem regionPoints_of_actJoin_bigon
    {p q : EndPoint (D.flatComposite T J ν hJ).linkCode
      (D.bigonComposite T J' ν' hJ').linkCode} (h : bigonActJoin D T J ν hJ J' ν' hJ' p q) :
    regionPoints B B' (bigonLink D T J ν hJ J' ν' hJ') p q := by
  rcases h with ⟨u, v, z, hp, hq, hu, hv⟩ | ⟨x, hp, hq⟩ | ⟨_, _, hf, -, -⟩
  · rcases p with p | p
    swap
    · exact absurd hp Sum.inr_ne_inl
    rcases q with q | q
    · exact absurd hq Sum.inl_ne_inr
    obtain rfl := Sum.inl_injective hp
    obtain rfl := Sum.inr_injective hq
    rw [isAtMarkedPoint_iff] at hu hv
    refine Setoid.trans' _ (regionPoints_lower (cutSetoid_of_samePlace hu.symm))
      (Setoid.trans' _ (regionPoints_bigonLink_of_strandUnder D T J ν hJ J' ν' hJ' ?_ ?_)
        (regionPoints_upper (cutSetoid_of_samePlace hv)))
    · exact D.isOuter_placePoint T J ν hJ J' ν' hJ' (Sum.inl z)
    · exact D.strandBelow_placePoint T J ν hJ J' ν' hJ' B (Sum.inl z)
  · rw [outsidePoint_eq] at hp hq
    rcases p with p | p
    swap
    · exact absurd hp Sum.inr_ne_inl
    rcases q with q | q
    · exact absurd hq Sum.inl_ne_inr
    obtain rfl := (codePoint _).injective (Sum.inl_injective hp)
    obtain rfl := (codePoint _).injective (Sum.inr_injective hq)
    have e : D.keptPoint T J ν hJ J' ν' hJ' (D.kindPoint T J ν hJ (outsideKind D T x)) =
        D.kindPoint T J' ν' hJ' (outsideKind D T x) := by
      rcases x with ⟨j, k, v⟩ | l | ⟨j, l⟩
      · exact D.keptPoint_dart T J ν hJ J' ν' hJ' j k v
      · exact D.keptPoint_arcLoop T J ν hJ J' ν' hJ' l
      · exact D.keptPoint_pieceLoop T J ν hJ J' ν' hJ' j l
    rw [← e]
    exact regionPoints_bigonLink_of_strandUnder D T J ν hJ J' ν' hJ'
      (D.isOuter_keptPoint T J ν hJ J' ν' hJ' _)
      (D.strandBelow_keptPoint T J ν hJ J' ν' hJ' B _)
  · exact hf.elim

/-- An outside point is joined to itself. -/
theorem regionPoints_bigonActJoin_outside (x) :
    regionPoints B B' (bigonActJoin D T J ν hJ J' ν' hJ')
      (Sum.inl (D.kindPoint T J ν hJ (outsideKind D T x)))
      (Sum.inr (D.kindPoint T J' ν' hJ' (outsideKind D T x))) :=
  regionPoints_join (.inr (.inl ⟨x, congrArg Sum.inl (outsidePoint_eq D T J ν hJ x).symm,
    congrArg Sum.inr (outsidePoint_eq D T J' ν' hJ' x).symm⟩))

/-- The two points at a place are on one region by the move inside a diagram. -/
theorem regionPoints_bigonActJoin_place (u : Place (withActive (parallel a c) T)) :
    regionPoints B B' (bigonActJoin D T J ν hJ J' ν' hJ')
      (Sum.inl (D.placePoint (withActive (parallel a c) T) J ν hJ u))
      (Sum.inr (D.placePoint (withActive (bigon a c) T) J' ν' hJ'
        (holeIncl (bigonRetraction a c) T u))) := by
  have marked : ∀ z, regionPoints B B' (bigonActJoin D T J ν hJ J' ν' hJ')
      (Sum.inl (D.placePoint (withActive (parallel a c) T) J ν hJ (Sum.inl z)))
      (Sum.inr (D.placePoint (withActive (bigon a c) T) J' ν' hJ' (Sum.inl z))) := fun z => by
    refine regionPoints_join (.inl ⟨_, _, z, rfl, rfl, ?_, ?_⟩) <;>
      rw [isAtMarkedPoint_iff] <;> exact .inl rfl
  rcases u with z | ⟨i, r | ⟨k, v⟩⟩
  · exact marked z
  · refine Setoid.trans' _ (regionPoints_lower ?_) (Setoid.trans' _ (marked (Sum.inr ⟨i, r⟩))
      (regionPoints_upper ?_))
    · exact cutSetoid_of_sameThrough (D.sameThrough_placePoint_of_curve
        (withActive (parallel a c) T) J ν hJ
        ((curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inr rfl))) ∅)
    · cases i using Fin.cases <;>
        exact cutSetoid_of_sameThrough (D.sameThrough_placePoint_of_curve
          (withActive (bigon a c) T) J' ν' hJ'
          ((curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inr rfl))) ∅)
  · cases i using Fin.cases with
    | zero => exact k.elim0
    | succ j =>
      exact Setoid.trans' _
        (regionPoints_lower (cutSetoid_of_sameThrough
          (D.sameThrough_placePoint_dart (withActive (parallel a c) T) J ν hJ j.succ k v ∅)))
        (Setoid.trans' _ (regionPoints_bigonActJoin_outside D T J ν hJ J' ν' hJ'
            (.inl ⟨j, k, v⟩))
          (regionPoints_upper (cutSetoid_of_sameThrough
            (D.sameThrough_placePoint_dart (withActive (bigon a c) T) J' ν' hJ' j.succ k v
              ∅).symm)))

/-- **What the second move of the codes joins** is on one region by the move inside a diagram. -/
theorem regionPoints_of_bigonLink
    {p q : EndPoint (D.flatComposite T J ν hJ).linkCode
      (D.bigonComposite T J' ν' hJ').linkCode} (h : bigonLink D T J ν hJ J' ν' hJ' p q) :
    regionPoints B B' (bigonActJoin D T J ν hJ J' ν' hJ') p q := by
  obtain ⟨P, Q, rfl, rfl, hQ, hs⟩ := exists_of_bigonLink D T J ν hJ J' ν' hJ' (B := B) h
  suffices ∃ P', strandUnder D T J ν hJ J' ν' hJ' B Q = Quotient.mk _ P' ∧
      regionPoints B B' (bigonActJoin D T J ν hJ J' ν' hJ') (Sum.inl P') (Sum.inr Q) by
    obtain ⟨P', hP', hj⟩ := this
    exact Setoid.trans' _ (regionPoints_lower (Quotient.exact (hs.symm.trans hP'))) hj
  rcases D.exists_place_of_isOuter T J ν hJ J' ν' hJ' hQ with
    ⟨j, k, v, rfl⟩ | ⟨l, rfl⟩ | ⟨j, l, rfl⟩ | ⟨u, hu⟩
  · refine ⟨_, ?_, regionPoints_bigonActJoin_outside D T J ν hJ J' ν' hJ' (.inl ⟨j, k, v⟩)⟩
    rw [← D.keptPoint_dart T J ν hJ J' ν' hJ' j k v]
    exact D.strandBelow_keptPoint T J ν hJ J' ν' hJ' B _
  · refine ⟨_, ?_, regionPoints_bigonActJoin_outside D T J ν hJ J' ν' hJ' (.inr (.inl l))⟩
    rw [← D.keptPoint_arcLoop T J ν hJ J' ν' hJ' l]
    exact D.strandBelow_keptPoint T J ν hJ J' ν' hJ' B _
  · refine ⟨_, ?_, regionPoints_bigonActJoin_outside D T J ν hJ J' ν' hJ' (.inr (.inr ⟨j, l⟩))⟩
    rw [← D.keptPoint_pieceLoop T J ν hJ J' ν' hJ' j l]
    exact D.strandBelow_keptPoint T J ν hJ J' ν' hJ' B _
  · exact ⟨_, (D.strandBelow_of_runSetoid T J ν hJ J' ν' hJ' B
        (D.runSetoid_of_samePlace T J ν hJ J' ν' hJ' hu)).symm.trans
        (D.strandBelow_placePoint T J ν hJ J' ν' hJ' B u),
      Setoid.trans' _ (regionPoints_bigonActJoin_place D T J ν hJ J' ν' hJ' u)
        (regionPoints_upper (cutSetoid_of_samePlace hu))⟩

end ClarkMorrisonWalker
