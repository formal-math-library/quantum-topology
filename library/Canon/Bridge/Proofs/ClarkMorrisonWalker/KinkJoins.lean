/-
The joins of a first move inside a diagram, on the codes.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ActJoins
import Canon.Bridge.Proofs.ClarkMorrisonWalker.KinkStrands
import Canon.ClarkMorrisonWalker.MoveOneTwo
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.BoundaryCurves

/-!
# The joins of a first move

Between states of which the second resolves the crossing of the curl along the directions, the
joins of a first move inside a diagram put on one region what the first move of the codes does:
each point with its image, and at a positive curl the loop with the strand.

## Main definitions and results

* `ClarkMorrisonWalker.kinkHoleJoin`, `kinkLink`: the joins in the hole and on the codes;
* `ClarkMorrisonWalker.regionPoints_of_actJoin_kink`, `regionPoints_of_kinkLink`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ClarkMorrisonWalker

open BarNatan BarNatan.OrientedPlanarArcCode
open BarNatan.OrientedTangleDiagram (kink strand)
open Canon.ClarkMorrisonWalker (EndPoint IsDisorientedAt cutSetoid cutSetoid_orientedPartner
  isEndAt_iff regionPoints)
open Canon.LinkHomology (MarkedPoint)

section generic

variable {E E' : Canon.LinkDiagram} {B : Finset (Fin E.numCrossings)}
  {B' : Finset (Fin E'.numCrossings)} {r : EndPoint E E' → EndPoint E E' → Prop}

/-- A strand of the first state lies on one region. -/
theorem regionPoints_lower {p p' : MarkedPoint E.toUnorientedDiagram}
    (h : cutSetoid E (IsDisorientedAt E B) p p') : regionPoints B B' r (.inl p) (.inl p') :=
  .rel _ _ (.inl ⟨_, _, rfl, rfl, h⟩)

/-- A strand of the second state lies on one region. -/
theorem regionPoints_upper {q q' : MarkedPoint E'.toUnorientedDiagram}
    (h : cutSetoid E' (IsDisorientedAt E' B') q q') : regionPoints B B' r (.inr q) (.inr q') :=
  .rel _ _ (.inr (.inl ⟨_, _, rfl, rfl, h⟩))

/-- Joined points lie on one region. -/
theorem regionPoints_join {z z' : EndPoint E E'} (h : r z z') : regionPoints B B' r z z' :=
  .rel _ _ (.inr (.inr ⟨z, z', isEndAt_iff.2 rfl, isEndAt_iff.2 rfl, h⟩))

end generic

/-- The joins that a first move adds in the hole. -/
abbrev kinkHoleJoin (b a : Bool) :
    HolePoint (strand a) (kink b a) → HolePoint (strand a) (kink b a) → Prop :=
  fun x y => ∃ c, (kink b a).sign c = 1 ∧ x = Sum.inr (Sum.inl (c, 0)) ∧
    y = Sum.inr (Sum.inl (c, 1))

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

/-- The points of the two codes that a first move joins. -/
abbrev kinkLink (p q : EndPoint (D.composite (withActive (strand a) T) J ν hJ).linkCode
    (D.composite (withActive (kink b a) T) J' ν' hJ').linkCode) : Prop :=
  (∃ x, p = Sum.inl x ∧ q = Sum.inr (D.kinkImage T J ν hJ J' ν' hJ' x)) ∨
    b = false ∧ p = Sum.inr (Sum.inl ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot
        (D.kinkCrossing T J' ν' hJ') 1)) ∧
      q = Sum.inr (Sum.inl ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot
        (D.kinkCrossing T J' ν' hJ') 3))

/-- The joins of a first move inside a diagram, read on the codes. -/
abbrev kinkActJoin (p q : EndPoint (D.composite (withActive (strand a) T) J ν hJ).linkCode
    (D.composite (withActive (kink b a) T) J' ν' hJ').linkCode) : Prop :=
  ActJoin D T J ν hJ J' ν' hJ' (kinkHoleJoin b a)
    (Sum.map (codePoint _) (codePoint _) p) (Sum.map (codePoint _) (codePoint _) q)

theorem holePoint_kink (v : Fin 4) :
    ClarkMorrisonWalker.holePoint D T J' ν' hJ' (Sum.inl ((0 : Fin 1), v)) =
      codePoint (D.composite (withActive (kink b a) T) J' ν' hJ')
        (Sum.inl ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot
        (D.kinkCrossing T J' ν' hJ') v)) :=
  congrArg Sum.inl (OrientedTangleDiagram.slotDart_dartSlot
    (D.composite (withActive (kink b a) T) J' ν' hJ') (D.kinkCrossing T J' ν' hJ') v).symm

theorem sign_kink (b a : Bool) : (kink b a).sign (0 : Fin 1) = 1 ↔ b = false := by
  revert b a; decide +kernel

variable {B : Finset (Fin (D.composite (withActive (strand a) T) J ν hJ).numCrossings)}
  {B' : Finset (Fin (D.composite (withActive (kink b a) T) J' ν' hJ').numCrossings)}
  (hB' : ¬IsDisorientedAt (D.composite (withActive (kink b a) T) J' ν' hJ').linkCode B'
    (D.kinkCrossing T J' ν' hJ'))
include hB'

/-- The darts `0` and `3` of the curl are on one region. -/
theorem regionPoints_kink_darts {r} :
    regionPoints (D := (D.composite (withActive (strand a) T) J ν hJ).linkCode)
      (D' := (D.composite (withActive (kink b a) T) J' ν' hJ').linkCode) B B' r
      (Sum.inr (Sum.inl ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot
        (D.kinkCrossing T J' ν' hJ') 0)))
      (Sum.inr (Sum.inl ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot
        (D.kinkCrossing T J' ν' hJ') 3))) := by
  refine regionPoints_upper ?_
  rw [← D.orientedPartner_kinkCrossing T J' ν' hJ']
  exact cutSetoid_orientedPartner hB'

/-- **What the first move inside a diagram joins** is on one region by the move of the codes. -/
theorem regionPoints_of_actJoin_kink
    {p q : EndPoint (D.composite (withActive (strand a) T) J ν hJ).linkCode
      (D.composite (withActive (kink b a) T) J' ν' hJ').linkCode}
    (h : kinkActJoin D T J ν hJ J' ν' hJ' p q) :
    regionPoints B B' (kinkLink D T J ν hJ J' ν' hJ') p q := by
  rcases h with ⟨u, v, z, hp, hq, hu, hv⟩ | ⟨x, hp, hq⟩ | ⟨x, y, ⟨c, hc, rfl, rfl⟩, hp, hq⟩
  · rcases p with p | p
    swap
    · exact absurd hp Sum.inr_ne_inl
    rcases q with q | q
    · exact absurd hq Sum.inl_ne_inr
    obtain rfl := Sum.inl_injective hp
    obtain rfl := Sum.inr_injective hq
    rw [isAtMarkedPoint_iff] at hu hv
    refine Setoid.trans' _ (regionPoints_lower (cutSetoid_of_samePlace hu.symm))
      (Setoid.trans' _ (regionPoints_join (.inl ⟨_, rfl, rfl⟩)) (regionPoints_upper ?_))
    exact Setoid.trans' _ (D.cutSetoid_kinkImage T J ν hJ J' ν' hJ' hB' (Sum.inl z))
      (cutSetoid_of_samePlace hv)
  · rw [outsidePoint_eq] at hp hq
    rcases p with p | p
    swap
    · exact absurd hp Sum.inr_ne_inl
    rcases q with q | q
    · exact absurd hq Sum.inl_ne_inr
    obtain rfl := (codePoint _).injective (Sum.inl_injective hp)
    obtain rfl := (codePoint _).injective (Sum.inr_injective hq)
    refine regionPoints_join (.inl ⟨_, rfl, congrArg Sum.inr ?_⟩)
    rcases x with ⟨j, c, v⟩ | l | ⟨j, l⟩
    · exact (D.kinkImage_dartSlot T J ν hJ J' ν' hJ' j c v).symm
    · exact (D.kinkImage_arcLoopNumber T J ν hJ J' ν' hJ' l).symm
    · exact (D.kinkImage_pieceLoopNumber T J ν hJ J' ν' hJ' j l).symm
  · obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) c 0
    rcases p with p | p
    · exact absurd hp Sum.inl_ne_inr
    rcases q with q | q
    · exact absurd hq Sum.inl_ne_inr
    obtain rfl := (codePoint _).injective
      ((Sum.inr_injective hp).trans (holePoint_kink D T J' ν' hJ' 0))
    obtain rfl := (codePoint _).injective
      ((Sum.inr_injective hq).trans (holePoint_kink D T J' ν' hJ' 1))
    exact Setoid.trans' _ (regionPoints_kink_darts D T J ν hJ J' ν' hJ' hB')
      (Setoid.symm' _ (regionPoints_join (.inr ⟨(sign_kink b a).1 hc, rfl, rfl⟩)))

/-- **What the first move of the codes joins** is on one region by the move inside a diagram. -/
theorem regionPoints_of_kinkLink
    {p q : EndPoint (D.composite (withActive (strand a) T) J ν hJ).linkCode
      (D.composite (withActive (kink b a) T) J' ν' hJ').linkCode}
    (h : kinkLink D T J ν hJ J' ν' hJ' p q) :
    regionPoints B B' (kinkActJoin D T J ν hJ J' ν' hJ') p q := by
  rcases h with ⟨x, rfl, rfl⟩ | ⟨hb, rfl, rfl⟩
  · have outside : ∀ k, kinkActJoin D T J ν hJ J' ν' hJ'
        (Sum.inl (D.kindPoint T J ν hJ (outsideKind D T k)))
        (Sum.inr (D.kindPoint T J' ν' hJ' (outsideKind D T k))) := fun k =>
      .inr (.inl ⟨k, congrArg Sum.inl (outsidePoint_eq D T J ν hJ k).symm,
        congrArg Sum.inr (outsidePoint_eq D T J' ν' hJ' k).symm⟩)
    rcases D.exists_generator T J ν hJ x with ⟨j, c, v, rfl⟩ | ⟨l, rfl⟩ | ⟨j, l, rfl⟩ | ⟨z, rfl⟩
    · rw [D.kinkImage_dartSlot]
      exact regionPoints_join (outside (.inl ⟨j, c, v⟩))
    · rw [D.kinkImage_arcLoopNumber]
      exact regionPoints_join (outside (.inr (.inl l)))
    · rw [D.kinkImage_pieceLoopNumber]
      exact regionPoints_join (outside (.inr (.inr ⟨j, l⟩)))
    · refine Setoid.trans' _ (regionPoints_join (z' := Sum.inr
        (D.placePoint (withActive (kink b a) T) J' ν' hJ' (Sum.inl z))) ?_) (regionPoints_upper
          (Setoid.symm' _ (D.cutSetoid_kinkImage T J ν hJ J' ν' hJ' hB' (Sum.inl z))))
      refine .inl ⟨_, _, z, rfl, rfl, ?_, ?_⟩ <;> rw [isAtMarkedPoint_iff] <;> exact .inl rfl
  · refine Setoid.trans' _ (Setoid.symm' _ (regionPoints_join (z := Sum.inr (Sum.inl
      ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot (D.kinkCrossing T J' ν' hJ') 0)))
      ?_)) (regionPoints_kink_darts D T J ν hJ J' ν' hJ' hB')
    exact .inr (.inr ⟨_, _, ⟨(0 : Fin 1), (sign_kink b a).2 hb, rfl, rfl⟩,
      congrArg Sum.inr (holePoint_kink D T J' ν' hJ' 0).symm,
      congrArg Sum.inr (holePoint_kink D T J' ν' hJ' 1).symm⟩)

end ClarkMorrisonWalker
