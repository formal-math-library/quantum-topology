/-
The crossings and free circles that a step in one hole keeps.
-/
import Canon.Bridge.Proofs.BarNatan.ActSurface
import Canon.Bridge.Proofs.BarNatan.CompositeColour
import Canon.Bridge.Proofs.BarNatan.EqualArcs
import Canon.Bridge.Proofs.BarNatan.HoleCircles

/-!
# Kept crossings and circles

When the piece in the hole `0` has no crossings, the crossings outside persist with their states
and darts.  A free circle that a step in the hole `0` keeps is a closed arc, a closed curve of a
piece outside the hole, or the closed curve through a marked point of the arc diagram, on both
sides alike.

## Main results

* `BarNatan.OrientedPlanarArcCode.actCob_rel_crossing`: the glued surface joins a kept dart;
* `BarNatan.OrientedPlanarArcCode.eq_numbers_of_actLoop`: the three kinds of kept circles;
* `BarNatan.OrientedPlanarArcCode.leftColour_actLoop`: they keep their colour;
* `BarNatan.OrientedPlanarArcCode.actCob_rel_actLoop`: the glued surface joins them.
-/

set_option backward.isDefEq.respectTransparency false

namespace BarNatan.OrientedPlanarArcCode

open ArcDiagram

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- The kinds of kept circles. -/
theorem eq_numbers_of_actLoop {n : Fin (D.composite (withActive L T) J ν hJ).arcs.loops}
    {n' : Fin (D.composite (withActive L' T) J' ν' hJ').arcs.loops}
    (hn : actLoop D.toPlanarArcCode.toArcDiagram L L' T ν ν' n n') :
    (∃ l, n = D.arcLoopNumber (withActive L T) J ν hJ l ∧
        n' = D.arcLoopNumber (withActive L' T) J' ν' hJ' l) ∨
      (∃ (j : Fin d) (l : Fin (T j).arcs.loops),
        n = D.pieceLoopNumber (withActive L T) J ν hJ j.succ l ∧
          n' = D.pieceLoopNumber (withActive L' T) J' ν' hJ' j.succ l) ∨
      ∃ z, Sum.inr n = D.placePoint (withActive L T) J ν hJ (Sum.inl z) ∧
        Sum.inr n' = D.placePoint (withActive L' T) J' ν' hJ' (Sum.inl z) := by
  rcases hn with ⟨h1, h2⟩ | ⟨j, l, h1, h2⟩ | ⟨q, q', z, h1, h2, hz, hz', -⟩
  · exact .inl ⟨⟨n, h1⟩, Fin.ext rfl, Fin.ext h2⟩
  · exact .inr (.inl ⟨j, l, Fin.ext h1, Fin.ext h2⟩)
  · refine .inr (.inr ⟨z, ?_, ?_⟩)
    · rw [D.val_seamNumber T J ν hJ q h1]
      exact ((D.placePoint_eq_seam_iff _ J ν hJ _ _).2 hz).symm
    · rw [D.val_seamNumber T J' ν' hJ' q' h2]
      exact ((D.placePoint_eq_seam_iff _ J' ν' hJ' _ _).2 hz').symm

/-- A kept circle keeps the colour on its left. -/
theorem leftColour_actLoop {n : Fin (D.composite (withActive L T) J ν hJ).arcs.loops}
    {n' : Fin (D.composite (withActive L' T) J' ν' hJ').arcs.loops}
    (hn : actLoop D.toPlanarArcCode.toArcDiagram L L' T ν ν' n n') :
    (D.composite (withActive L' T) J' ν' hJ').leftColour (Sum.inr n') =
      (D.composite (withActive L T) J ν hJ).leftColour (Sum.inr n) := by
  rcases D.eq_numbers_of_actLoop T J ν hJ J' ν' hJ' hn with
    ⟨l, rfl, rfl⟩ | ⟨j, l, rfl, rfl⟩ | ⟨z, e, e'⟩
  · exact D.leftColour_arcLoopNumber_eq T J ν hJ J' ν' hJ' l
  · exact D.leftColour_pieceLoopNumber_eq T J ν hJ J' ν' hJ' j l
  · erw [e, e']
    exact D.leftColour_placePoint_inl_eq T J ν hJ J' ν' hJ' z

variable (a : (D.composite (withActive L T) J ν hJ).State)
  (a' : (D.composite (withActive L' T) J' ν' hJ').State)
  (C₀ : Cobordism (L.smoothing (pieceState (withActive L T) a 0))
    (L'.smoothing (pieceState (withActive L' T) a' 0)))
  (hX : (D.composite (withActive L T) J ν hJ).linkTangle.IsPlanar)
  (hY : (D.composite (withActive L' T) J' ν' hJ').linkTangle.IsPlanar)
  (ha : ∀ j : Fin d,
    pieceState (withActive L T) a j.succ = pieceState (withActive L' T) a' j.succ)

include ha in
/-- The glued surface joins a kept circle to itself. -/
theorem actCob_rel_actLoop {n : Fin (D.composite (withActive L T) J ν hJ).arcs.loops}
    {n' : Fin (D.composite (withActive L' T) J' ν' hJ').arcs.loops}
    (hn : actLoop D.toPlanarArcCode.toArcDiagram L L' T ν ν' n n') :
    (D.actCob T J ν hJ J' ν' hJ' a a' C₀).rel.r
      (D.botAt T J ν hJ J' ν' hJ' a a' hX (Sum.inr n))
      (D.topAt T J ν hJ J' ν' hJ' a a' hY (Sum.inr n')) := by
  rcases D.eq_numbers_of_actLoop T J ν hJ J' ν' hJ' hn with
    ⟨l, rfl, rfl⟩ | ⟨j, l, rfl, rfl⟩ | ⟨z, e, e'⟩
  · exact D.actCob_rel_arcLoop T J ν hJ J' ν' hJ' a a' C₀ hX hY l
  · exact D.actCob_rel_pieceLoop T J ν hJ J' ν' hJ' a a' C₀ hX hY ha j l
  · erw [e, e']
    exact D.actCob_rel_curve T J ν hJ J' ν' hJ' a a' C₀ hX hY z

/-! ### Kept crossings -/

variable (h : L.numCrossings = L'.numCrossings)

omit ha in
/-- A crossing outside the hole is the crossing of the same name. -/
theorem actCrossingEquiv_succ (j : Fin d) (c : Fin (T j).numCrossings) :
    actCrossingEquiv (L := L) (L' := L') T h
        (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive L T i).numCrossings)) =
      finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive L' T i).numCrossings) :=
  actCrossingEquiv_apply T h j.succ c

omit ha in
theorem pieceState_succ_eq (haa : ∀ c, a' (actCrossingEquiv T h c) = a c) (j : Fin d) :
    pieceState (withActive L T) a j.succ = pieceState (withActive L' T) a' j.succ :=
  funext fun c => (haa _).symm.trans (congrArg a' (actCrossingEquiv_succ T h j c))

variable (hL : L.numCrossings = 0)

omit ha in
include hL in
theorem exists_pieceState_succ_ne (hne : ¬∀ c, a' (actCrossingEquiv T h c) = a c) :
    ∃ j : Fin d,
      pieceState (withActive L T) a j.succ ≠ pieceState (withActive L' T) a' j.succ := by
  by_contra hne'
  refine hne fun c => ?_
  obtain ⟨⟨i, c⟩, rfl⟩ := finSigmaFinEquiv.surjective c
  cases i using Fin.cases with
  | zero => exact (Fin.cast hL c).elim0
  | succ j =>
    exact (congrArg a' (actCrossingEquiv_succ T h j c)).trans
      (congrFun (not_not.1 (not_exists.1 hne' j)) c).symm

omit ha in
include hL in
/-- A dart outside the hole is the dart of the same name. -/
theorem map_dartSlot_succ (j : Fin d) (c : Fin (T j).numCrossings) (q : Fin 4) :
    Prod.map (actCrossingEquiv T h) id ((D.composite (withActive L T) J ν hJ).dartSlot
        (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive L T i).numCrossings)) q) =
      (D.composite (withActive L' T) J' ν' hJ').dartSlot
        (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive L' T i).numCrossings)) q :=
  (D.dartSlot_actCrossingEquiv (h := h) J ν hJ J' ν' hJ' hL _ q).symm.trans
    (congrArg (fun y => (D.composite (withActive L' T) J' ν' hJ').dartSlot y q)
      (actCrossingEquiv_succ T h j c))

omit ha in
include hL in
/-- A kept dart keeps the colour on its left. -/
theorem leftColour_crossing (x : Fin (D.composite (withActive L T) J ν hJ).numCrossings × Fin 4) :
    (D.composite (withActive L' T) J' ν' hJ').leftColour
        (Sum.inl (Prod.map (actCrossingEquiv T h) id x)) =
      (D.composite (withActive L T) J ν hJ).leftColour (Sum.inl x) := by
  obtain ⟨i, c, q, rfl⟩ := D.exists_dart_eq _ J ν hJ x
  cases i using Fin.cases with
  | zero => exact (Fin.cast hL c).elim0
  | succ j =>
    exact (congrArg (fun y => (D.composite (withActive L' T) J' ν' hJ').leftColour (Sum.inl y))
      (D.map_dartSlot_succ T J ν hJ J' ν' hJ' h hL j c q)).trans
      (D.leftColour_dart_eq T J ν hJ J' ν' hJ' j c q)

include ha hL in
/-- The glued surface joins a kept dart to itself. -/
theorem actCob_rel_crossing
    (x : Fin (D.composite (withActive L T) J ν hJ).numCrossings × Fin 4) :
    (D.actCob T J ν hJ J' ν' hJ' a a' C₀).rel.r
      (D.botAt T J ν hJ J' ν' hJ' a a' hX (Sum.inl x))
      (D.topAt T J ν hJ J' ν' hJ' a a' hY
        (Sum.inl (Prod.map (actCrossingEquiv T h) id x))) := by
  obtain ⟨i, c, q, rfl⟩ := D.exists_dart_eq _ J ν hJ x
  cases i using Fin.cases with
  | zero => exact (Fin.cast hL c).elim0
  | succ j =>
    rw [D.map_dartSlot_succ T J ν hJ J' ν' hJ' h hL j c q]
    exact D.actCob_rel_dart T J ν hJ J' ν' hJ' a a' C₀ hX hY ha j c q

end BarNatan.OrientedPlanarArcCode
