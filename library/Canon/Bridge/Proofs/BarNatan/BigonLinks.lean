/-
The surfaces of a second move in a hole, as surfaces of links between marked points.
-/
import Canon.Bridge.Proofs.BarNatan.ActSurface
import Canon.Bridge.Proofs.BarNatan.BigonRelations
import Canon.Lemmas.BarNatan.BigonEntryValues

/-!
# The surfaces at a second move in a hole

In the two mixed smoothings of the bigon the entry in the hole is made of disks, and the glued
surface links a point outside the bigon to the points of the flat composite with the same circle in
the smoothing with parallel strands.

## Main results

* `BarNatan.OrientedPlanarArcCode.outer_cases`: the points outside the bigon;
* `BarNatan.OrientedPlanarArcCode.closedCircleOf_keptPoint_iff`: kept points keep circles apart;
* `BarNatan.OrientedPlanarArcCode.codeEntry_bigonDisks`, `codeEntry_bigonDisksInv`.
-/

noncomputable section

namespace BarNatan

open CategoryTheory

open ArcDiagram

/-- The two mixed smoothings: what the disks join. -/
theorem bigonDisks_cases {s : Fin 2 → Bool} (hs : s = ![false, true] ∨ s = ![true, false])
    (t : TangleDiagram.parallel.State) :
    (Cobordism.disks (TangleDiagram.bigon.smoothing s) (TangleDiagram.parallel.smoothing t)).closed
        = 0 ∧
      ((Finset.univ : Finset ((TangleDiagram.bigon.smoothing s).Loop ⊕
          (TangleDiagram.parallel.smoothing t).Loop)).card : ℤ) ≤
        (Cobordism.disks (TangleDiagram.bigon.smoothing s)
          (TangleDiagram.parallel.smoothing t)).degree + 1 ∧
      ∀ x y, (Cobordism.disks (TangleDiagram.bigon.smoothing s)
          (TangleDiagram.parallel.smoothing t)).rel.r x y → x = y ∨
        ∃ q q', x = Sum.inl q ∧ y = Sum.inl q' ∧ (q' = q ∨
          q' = (TangleDiagram.bigon.smoothing s).pair q ∨
          q' = (TangleDiagram.parallel.smoothing t).pair q ∨
          q' = (TangleDiagram.bigon.smoothing s).pair
            ((TangleDiagram.parallel.smoothing t).pair q)) := by
  obtain rfl : t = Fin.elim0 := funext fun i => Fin.elim0 i
  rcases hs with rfl | rfl <;> decide +kernel

/-- The two mixed smoothings: what the disks backwards join. -/
theorem bigonDisksInv_cases {s : Fin 2 → Bool} (hs : s = ![false, true] ∨ s = ![true, false])
    (t : TangleDiagram.parallel.State) :
    (Cobordism.disks (TangleDiagram.parallel.smoothing t) (TangleDiagram.bigon.smoothing s)).closed
        = 0 ∧
      ((Finset.univ : Finset ((TangleDiagram.parallel.smoothing t).Loop ⊕
          (TangleDiagram.bigon.smoothing s).Loop)).card : ℤ) ≤
        (Cobordism.disks (TangleDiagram.parallel.smoothing t)
          (TangleDiagram.bigon.smoothing s)).degree + 1 ∧
      ∀ x y, (Cobordism.disks (TangleDiagram.parallel.smoothing t)
          (TangleDiagram.bigon.smoothing s)).rel.r x y → x = y ∨
        ∃ q q', x = Sum.inl q ∧ y = Sum.inl q' ∧ (q' = q ∨
          q' = (TangleDiagram.parallel.smoothing t).pair q ∨
          q' = (TangleDiagram.bigon.smoothing s).pair q ∨
          q' = (TangleDiagram.parallel.smoothing t).pair
            ((TangleDiagram.bigon.smoothing s).pair q)) := by
  obtain rfl : t = Fin.elim0 := funext fun i => Fin.elim0 i
  rcases hs with rfl | rfl <;> decide +kernel

namespace OrientedPlanarArcCode

open Canon.LinkHomology (MarkedPoint markedCircle pointSurface mapPoint ReidemeisterMove)
open Canon.UnorientedVirtualTangleDiagram (closedCircleOf)

section Hole

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')
  (a : (D.composite (withActive L T) J ν hJ).State)
  (a' : (D.composite (withActive L' T) J' ν' hJ').State)
  (hX : (D.composite (withActive L T) J ν hJ).linkTangle.IsPlanar)
  (hY : (D.composite (withActive L' T) J' ν' hJ').linkTangle.IsPlanar)

/-- The loop at an end of a hole is that at the other end of its arc in the smoothing. -/
theorem curveLoop_pair {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} (E : ArcDiagram ι ks 0)
    (O : ∀ i, Smoothing (ks i)) (i : ι) (q : Fin (ks i)) :
    E.curveLoop O (Sum.inl (Sum.inr ⟨i, q⟩)) =
      E.curveLoop O (Sum.inl (Sum.inr ⟨i, (O i).pair q⟩)) :=
  Subtype.ext (Quotient.sound ((curveSetoid_iff_eqvGen _ _ _ _).2
    (.trans _ (Sum.inr ⟨i, Sum.inl q⟩) _ (.rel _ _ (.inr rfl))
      (.trans _ (Sum.inr ⟨i, Sum.inl ((O i).pair q)⟩) _ (.rel _ _ (.inl rfl))
        (.rel _ _ (.inr rfl))))))

/-- When a cobordism in the hole joins no more than the arcs of its two smoothings do, links at
the places of the arc diagram join whatever it joins. -/
theorem circleLink_hole
    (C₀ : Cobordism (L.smoothing (pieceState (withActive L T) a 0))
      (L'.smoothing (pieceState (withActive L' T) a' 0)))
    (P : MarkedPoint (D.composite (withActive L T) J ν hJ).linkCode.toUnorientedDiagram →
      MarkedPoint (D.composite (withActive L' T) J' ν' hJ').linkCode.toUnorientedDiagram → Prop)
    (hC : ∀ x y, C₀.rel.r x y → x = y ∨ ∃ q q', x = Sum.inl q ∧ y = Sum.inl q' ∧ (q' = q ∨
      q' = (L.smoothing (pieceState (withActive L T) a 0)).pair q ∨
      q' = (L'.smoothing (pieceState (withActive L' T) a' 0)).pair q ∨
      q' = (L.smoothing (pieceState (withActive L T) a 0)).pair
        ((L'.smoothing (pieceState (withActive L' T) a' 0)).pair q)))
    (hcurve : ∀ z, D.CircleLink T J ν hJ J' ν' hJ' a a' hX hY P
      (Sum.inl (closedCircleOf hX _ (D.placePoint (withActive L T) J ν hJ (Sum.inl z))))
      (Sum.inr (Sum.inl (closedCircleOf hY _
        (D.placePoint (withActive L' T) J' ν' hJ' (Sum.inl z))))))
    (x y : Port (L.smoothing (pieceState (withActive L T) a 0))
      (L'.smoothing (pieceState (withActive L' T) a' 0))) (hxy : C₀.rel.r x y) :
    D.CircleLink T J ν hJ J' ν' hJ' a a' hX hY P
      (D.actAtom T J ν hJ J' ν' hJ' a a' hX hY (D.toPlanarArcCode.toArcDiagram.holeLoop 0 x))
      (D.actAtom T J ν hJ J' ν' hJ' a a' hX hY (D.toPlanarArcCode.toArcDiagram.holeLoop 0 y)) := by
  let at0 : Fin s₀.length → ArcEnd (Fin (d + 1))
      (fun j => (withActiveString s₀ ss j).length) 0 := fun q => Sum.inr ⟨0, q⟩
  let lower : Fin s₀.length → Canon.BarNatan.Atom
      (Canon.UnorientedVirtualTangleDiagram.stateSmoothing hX
        ((D.composite (withActive L T) J ν hJ).stateSet a))
      (Canon.UnorientedVirtualTangleDiagram.stateSmoothing hY
        ((D.composite (withActive L' T) J' ν' hJ').stateSet a')) := fun q =>
    D.actAtom T J ν hJ J' ν' hJ' a a' hX hY
      (D.toPlanarArcCode.toArcDiagram.holeLoop 0 (Sum.inl q))
  have hlower : ∀ q, lower q =
      Sum.inl (closedCircleOf hX _ (D.placePoint (withActive L T) J ν hJ (Sum.inl (at0 q)))) :=
    fun q => congrArg Sum.inl (D.worldCircle_curve (withActive L T) J ν hJ a hX (at0 q))
  have hA : ∀ q, lower ((L.smoothing (pieceState (withActive L T) a 0)).pair q) = lower q :=
    fun q => congrArg (fun γ => D.actAtom T J ν hJ J' ν' hJ' a a' hX hY
      (Sum.inr (Sum.inl (Sum.inr (Sum.inr γ)))))
      (curveLoop_pair D.toPlanarArcCode.toArcDiagram
        (fun j => (withActive L T j).smoothing (pieceState (withActive L T) a j)) 0 q).symm
  have hB : ∀ q, D.CircleLink T J ν hJ J' ν' hJ' a a' hX hY P (lower q)
      (lower ((L'.smoothing (pieceState (withActive L' T) a' 0)).pair q)) := by
    intro q
    rw [hlower, hlower]
    refine .trans _ _ _ (hcurve _) (.symm _ _ ?_)
    have hc := congrArg (fun γ => D.worldCircle (withActive L' T) J' ν' hJ' a' hY
      (Sum.inr (Sum.inr γ))) (curveLoop_pair D.toPlanarArcCode.toArcDiagram
        (fun j => (withActive L' T j).smoothing (pieceState (withActive L' T) a' j)) 0 q)
    simp only [D.worldCircle_curve (withActive L' T) J' ν' hJ' a' hY] at hc
    rw [hc]
    exact hcurve _
  rcases hC x y hxy with rfl | ⟨q, q', rfl, rfl, h⟩
  · exact .refl _
  show D.CircleLink T J ν hJ J' ν' hJ' a a' hX hY P (lower q) (lower q')
  rcases h with rfl | rfl | rfl | rfl
  · exact .refl _
  · rw [hA]
    exact .refl _
  · exact hB q
  · rw [hA]
    exact hB q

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

/-- A free circle that avoids the hole is kept. -/
theorem keptPoint_circleIncl (n' : Fin (D.bigonComposite T J' ν' hJ').arcs.loops) :
    D.keptPoint T J ν hJ J' ν' hJ'
        (Sum.inr (D.circleIncl (bigonRetraction a c) T J ν hJ J' ν' hJ' n')) = Sum.inr n' := by
  have h := (D.freeCircle_eq_inr_iff T J ν hJ J' ν' hJ' _ n').2 rfl
  show D.loopPoint T J ν hJ J' ν' hJ' _ = _
  rcases hz : D.loopPoint T J ν hJ J' ν' hJ'
      (D.circleIncl (bigonRetraction a c) T J ν hJ J' ν' hJ' n') with x | e
  · exact absurd ((congrArg (D.renumberedPoint T J ν hJ J' ν' hJ') hz).symm.trans h) Sum.inl_ne_inr
  · have he : e = n' :=
      Sum.inr_injective ((congrArg (D.renumberedPoint T J ν hJ J' ν' hJ') hz).symm.trans h)
    exact congrArg Sum.inr he

/-- A closed arc of the arc diagram is kept. -/
theorem keptPoint_arcLoop (l : Fin D.toPlanarArcCode.toArcDiagram.loops) :
    D.keptPoint T J ν hJ J' ν' hJ'
        (Sum.inr (D.arcLoopNumber (withActive (OrientedTangleDiagram.parallel a c) T) J ν hJ l)) =
      Sum.inr (D.arcLoopNumber (withActive (OrientedTangleDiagram.bigon a c) T) J' ν' hJ' l) :=
  (congrArg (fun n => D.keptPoint T J ν hJ J' ν' hJ' (Sum.inr n))
      (D.circleIncl_arcLoopNumber (bigonRetraction a c) T J ν hJ J' ν' hJ' l).symm).trans
    (D.keptPoint_circleIncl T J ν hJ J' ν' hJ' _)

/-- A closed arc of a piece outside the hole is kept. -/
theorem keptPoint_pieceLoop (j : Fin d) (l : Fin (T j).arcs.loops) :
    D.keptPoint T J ν hJ J' ν' hJ' (Sum.inr
        (D.pieceLoopNumber (withActive (OrientedTangleDiagram.parallel a c) T) J ν hJ j.succ l)) =
      Sum.inr
        (D.pieceLoopNumber (withActive (OrientedTangleDiagram.bigon a c) T) J' ν' hJ' j.succ l) :=
  (congrArg (fun n => D.keptPoint T J ν hJ J' ν' hJ' (Sum.inr n))
      (D.circleIncl_pieceLoopNumber (bigonRetraction a c) T J ν hJ J' ν' hJ' j l).symm).trans
    (D.keptPoint_circleIncl T J ν hJ J' ν' hJ' _)

/-- A dart outside the hole is kept. -/
theorem keptPoint_dart (j : Fin d) (k : Fin (T j).numCrossings) (p : Fin 4) :
    D.keptPoint T J ν hJ J' ν' hJ'
        (Sum.inl ((D.flatComposite T J ν hJ).dartSlot (finSigmaFinEquiv
          (⟨j.succ, k⟩ : Σ i, Fin (withActive (OrientedTangleDiagram.parallel a c) T
              i).numCrossings))
          p)) =
      Sum.inl ((D.bigonComposite T J' ν' hJ').dartSlot (finSigmaFinEquiv
        (⟨j.succ, k⟩ : Σ i, Fin (withActive (OrientedTangleDiagram.bigon a c) T i).numCrossings))
        p) :=
  congrArg Sum.inl ((D.dartSlot_crossIncl (bigonRetraction a c) T J ν hJ J' ν' hJ' _ p).symm.trans
    (congrArg (fun k => (D.bigonComposite T J' ν' hJ').dartSlot k p)
      (D.crossIncl_succ (bigonRetraction a c) T J ν hJ J' ν' hJ' j k)))

/-- A point of the composite with the bigon is outside the bigon. -/
def IsOuter (p : MarkedPoint (D.bigonComposite T J' ν' hJ').linkCode.toUnorientedDiagram) : Prop :=
  ¬ (D.bigonTwoData T J ν hJ J' ν' hJ').IsInnerPoint (D.renumberedPoint T J ν hJ J' ν' hJ' p)

/-- Kept points are outside the bigon. -/
theorem isOuter_keptPoint
    (q : MarkedPoint (D.flatComposite T J ν hJ).linkCode.toUnorientedDiagram) :
    D.IsOuter T J ν hJ J' ν' hJ' (D.keptPoint T J ν hJ J' ν' hJ' q) := by
  unfold IsOuter
  rw [← D.mapPoint_bigonTwoData T J ν hJ J' ν' hJ' q]
  rintro ⟨x, hx, hin⟩
  rcases q with ⟨k, u⟩ | n
  · obtain rfl := Sum.inl_injective hx
    exact (D.bigonTwoData T J ν hJ J' ν' hJ').not_isInner_old k u hin
  · exact D.bigonTwoData_outer T J ν hJ J' ν' hJ' n x hx
      ((Canon.LinkHomology.ReidemeisterTwoData.isNewSide_iff _ _).2 hin)

/-- A place of the arc diagram gives a point outside the bigon. -/
theorem isOuter_placePoint (v : Place (withActive (OrientedTangleDiagram.parallel a c) T)) :
    D.IsOuter T J ν hJ J' ν' hJ' (D.placePoint (withActive (OrientedTangleDiagram.bigon a c) T)
      J' ν' hJ' (holeIncl (bigonRetraction a c) T v)) := by
  rintro ⟨x, hx, hin⟩
  unfold placePoint at hx
  rcases hs : substEndOf D.toPlanarArcCode.toArcDiagram
      (fun i => (withActive (OrientedTangleDiagram.bigon a c) T i).arcs)
      (holeIncl (bigonRetraction a c) T v) with (e | ⟨⟨i, k⟩, p⟩) | γ <;> rw [hs] at hx
  · exact e.elim0
  · obtain rfl := Sum.inl_injective hx
    have hcurve := curveSetoid_of_substEndOf_eq_inl _ _ hs
    cases i using Fin.cases with
    | zero =>
      have key : ∀ (u : Fin 2) (p : Fin 4),
          (u = 0 ∧ (p = 2 ∨ p = 3) ∨ u = 1 ∧ (p = 0 ∨ p = 1)) ∨
            ∃ q : Fin 4, TangleDiagram.bigon.arcs.pair (Sum.inl q) = Sum.inr ⟨u, p⟩ := by
        decide +kernel
      rcases key k p with hk | ⟨q, hq⟩
      · exact D.not_onCurve_inner T v k p hk hcurve
      · have hne : ∀ (u : Fin 2) (p : Fin 4) (q : Fin 4),
            TangleDiagram.bigon.arcs.pair (Sum.inl q) = Sum.inr ⟨u, p⟩ →
            ¬ (u = 0 ∧ (bigonSlotA c + (p - 3) = bigonSlotA c ∨
                bigonSlotA c + (p - 3) = bigonSlotA c + 3) ∨
              u = 1 ∧ (bigonSlotB c + p = bigonSlotB c ∨
                bigonSlotB c + p = bigonSlotB c + 1)) := by
          cases c <;> decide +kernel
        apply hne k p q hq
        have hcase : ∀ u : Fin 2, u = 0 ∨ u = 1 := by decide
        have hAB := (D.bigonTwoData T J ν hJ J' ν' hJ').crossingA_ne_crossingB
        have hA : D.bigonLast T J ν hJ J' ν' hJ' (D.bigonCorner T J' ν' hJ' 0) =
            (D.bigonTwoData T J ν hJ J' ν' hJ').crossingA :=
          D.bigonLast_corner T J ν hJ J' ν' hJ' 0
        have hB : D.bigonLast T J ν hJ J' ν' hJ' (D.bigonCorner T J' ν' hJ' 1) =
            (D.bigonTwoData T J ν hJ J' ν' hJ').crossingB :=
          D.bigonLast_corner T J ν hJ J' ν' hJ' 1
        rcases hcase k with rfl | rfl
        · change (D.bigonTwoData T J ν hJ J' ν' hJ').IsInner (Prod.map _ id
            ((D.bigonComposite T J' ν' hJ').dartSlot (D.bigonCorner T J' ν' hJ' 0) p)) at hin
          rw [(D.dartSlot_bigonCorner T J' ν' hJ' p).1] at hin
          refine .inl ⟨rfl, ?_⟩
          rcases hin with h | h | h | h
          · exact .inl (congrArg Prod.snd h)
          · exact .inr (congrArg Prod.snd h)
          · exact absurd (hA.symm.trans (congrArg Prod.fst h)) hAB
          · exact absurd (hA.symm.trans (congrArg Prod.fst h)) hAB
        · change (D.bigonTwoData T J ν hJ J' ν' hJ').IsInner (Prod.map _ id
            ((D.bigonComposite T J' ν' hJ').dartSlot (D.bigonCorner T J' ν' hJ' 1) p)) at hin
          rw [(D.dartSlot_bigonCorner T J' ν' hJ' p).2] at hin
          refine .inr ⟨rfl, ?_⟩
          rcases hin with h | h | h | h
          · exact absurd (hB.symm.trans (congrArg Prod.fst h)) hAB.symm
          · exact absurd (hB.symm.trans (congrArg Prod.fst h)) hAB.symm
          · exact .inl (congrArg Prod.snd h)
          · exact .inr (congrArg Prod.snd h)
    | succ j =>
      refine (D.bigonTwoData T J ν hJ J' ν' hJ').not_isInner_old
        (finSigmaFinEquiv (⟨j.succ, k⟩ :
          Σ i, Fin (withActive (OrientedTangleDiagram.parallel a c) T i).numCrossings))
        ((D.bigonComposite T J' ν' hJ').dartSlot (finSigmaFinEquiv (⟨j.succ, k⟩ :
          Σ i, Fin (withActive (OrientedTangleDiagram.bigon a c) T i).numCrossings)) p).2 ?_
      have h : D.bigonLast T J ν hJ J' ν' hJ' (finSigmaFinEquiv (⟨j.succ, k⟩ :
          Σ i, Fin (withActive (OrientedTangleDiagram.bigon a c) T i).numCrossings)) =
            (D.bigonTwoData T J ν hJ J' ν' hJ').old (finSigmaFinEquiv (⟨j.succ, k⟩ :
              Σ i, Fin (withActive (OrientedTangleDiagram.parallel a c) T i).numCrossings)) :=
        (congrArg (D.bigonLast T J ν hJ J' ν' hJ')
          (D.crossIncl_succ (bigonRetraction a c) T J ν hJ J' ν' hJ' j k).symm).trans
          (D.bigonLast_keptCrossing T J ν hJ J' ν' hJ' _)
      exact (congrArg (fun e => (D.bigonTwoData T J ν hJ J' ν' hJ').IsInner
        (e, ((D.bigonComposite T J' ν' hJ').dartSlot (finSigmaFinEquiv (⟨j.succ, k⟩ :
          Σ i, Fin (withActive (OrientedTangleDiagram.bigon a c) T i).numCrossings))
              p).2)) h).mp hin
  · exact Sum.inr_ne_inl hx

/-- A point outside the bigon is a kept free circle or dart, or has the circles of a place of the
arc diagram. -/
theorem outer_cases (hX : (D.bigonComposite T J' ν' hJ').linkTangle.IsPlanar)
    {p : MarkedPoint (D.bigonComposite T J' ν' hJ').linkCode.toUnorientedDiagram}
    (hp : D.IsOuter T J ν hJ J' ν' hJ' p) :
    (∃ l, p = Sum.inr (D.arcLoopNumber (withActive (OrientedTangleDiagram.bigon a c) T) J' ν' hJ'
      l)) ∨
    (∃ (j : Fin d) (l : Fin (T j).arcs.loops), p = Sum.inr
      (D.pieceLoopNumber (withActive (OrientedTangleDiagram.bigon a c) T) J' ν' hJ' j.succ l)) ∨
    (∃ (j : Fin d) (k : Fin (T j).numCrossings) (u : Fin 4),
      p = Sum.inl ((D.bigonComposite T J' ν' hJ').dartSlot (finSigmaFinEquiv
        (⟨j.succ, k⟩ : Σ i, Fin (withActive (OrientedTangleDiagram.bigon a c) T i).numCrossings))
        u)) ∨
    ∃ z, ∀ s : (D.bigonComposite T J' ν' hJ').State,
      closedCircleOf hX ((D.bigonComposite T J' ν' hJ').stateSet s) p =
        closedCircleOf hX ((D.bigonComposite T J' ν' hJ').stateSet s)
          (D.placePoint (withActive (OrientedTangleDiagram.bigon a c) T) J' ν' hJ'
            (Sum.inl z)) := by
  rcases p with x | n
  · obtain ⟨i, k, u, rfl⟩ := D.exists_dart_eq (withActive (OrientedTangleDiagram.bigon a c) T)
      J' ν' hJ' x
    cases i using Fin.cases with
    | succ j => exact .inr (.inr (.inl ⟨j, k, u, rfl⟩))
    | zero =>
      have key : ∀ (e : Fin 2) (p : Fin 4),
          (e = 0 ∧ (p = 2 ∨ p = 3) ∨ e = 1 ∧ (p = 0 ∨ p = 1)) ∨
            ∃ q : Fin 4, TangleDiagram.bigon.arcs.pair (Sum.inl q) = Sum.inr ⟨e, p⟩ := by
        decide +kernel
      rcases key k u with hin | ⟨q, hq⟩
      · exact absurd ⟨_, rfl, D.isInner_dartSlot_bigonCorner T J ν hJ J' ν' hJ' hin⟩ hp
      · refine .inr (.inr (.inr ⟨Sum.inr ⟨0, q⟩, fun s => ?_⟩))
        refine (D.closedCircleOf_placePoint_dart _ J' ν' hJ' hX s 0 k u).symm.trans ?_
        rw [← D.loopCircleEquiv_placeLoop, ← D.loopCircleEquiv_placeLoop]
        refine congrArg _ (D.placeLoop_congr _ J' ν' hJ' s ?_)
        refine (curveSetoid_iff_eqvGen _ _ _ _).2 (.symm _ _
          (.trans _ (Sum.inr ⟨0, Sum.inl q⟩) _ (.rel _ _ (.inr rfl)) (.rel _ _ (.inl ?_))))
        exact congrArg (fun v => (Sum.inr ⟨0, v⟩ :
          Place (withActive (OrientedTangleDiagram.bigon a c) T))) hq.symm
  · rcases D.exists_loop_cases (withActive (OrientedTangleDiagram.bigon a c) T) J' ν' hJ' n with
      ⟨l, rfl⟩ | ⟨i, l, rfl⟩ | ⟨γ, rfl⟩
    · exact .inl ⟨l, rfl⟩
    · cases i using Fin.cases with
      | zero => exact l.elim0
      | succ j => exact .inr (.inl ⟨j, l, rfl⟩)
    · obtain ⟨z, hz⟩ := exists_mk_inl_eq_of_substLoop D.toPlanarArcCode.toArcDiagram _ γ
      exact .inr (.inr (.inr ⟨z, fun s => congrArg (closedCircleOf hX _)
        ((D.placePoint_eq_seam_iff _ J' ν' hJ' (Sum.inl z) γ).2 hz).symm⟩))

variable (hX : (D.bigonComposite T J' ν' hJ').linkTangle.IsPlanar)
  (hY : (D.flatComposite T J ν hJ).linkTangle.IsPlanar)
  (b₁ : (D.bigonComposite T J' ν' hJ').State) (t : (D.flatComposite T J ν hJ).State)
  (hb₁ : pieceState (withActive (OrientedTangleDiagram.bigon a c) T) b₁ 0 =
    (![false, true] : Fin 2 → Bool))
  (himage : ((D.bigonComposite T J' ν' hJ').stateSet b₁).image (D.bigonLast T J ν hJ J' ν' hJ') =
    (D.bigonTwoData T J ν hJ J' ν' hJ').liftState ((D.flatComposite T J ν hJ).stateSet t))

include himage in
/-- Kept points lie on one circle exactly when the points do. -/
theorem closedCircleOf_keptPoint_iff
    (q q' : MarkedPoint (D.flatComposite T J ν hJ).linkCode.toUnorientedDiagram) :
    closedCircleOf hX ((D.bigonComposite T J' ν' hJ').stateSet b₁)
        (D.keptPoint T J ν hJ J' ν' hJ' q) =
      closedCircleOf hX ((D.bigonComposite T J' ν' hJ').stateSet b₁)
        (D.keptPoint T J ν hJ J' ν' hJ' q') ↔
      closedCircleOf hY ((D.flatComposite T J ν hJ).stateSet t) q =
        closedCircleOf hY ((D.flatComposite T J ν hJ).stateSet t) q' := by
  refine (D.markedCircle_renumberedPoint_iff T J ν hJ J' ν' hJ' hX
    (D.isPlanar_bigonCode T J ν hJ J' ν' hJ' hX) _ _ _).symm.trans ?_
  refine ((show ∀ {S S' : Finset (Fin (D.bigonCode T J ν hJ J' ν' hJ').numCrossings)}
      {p p' : MarkedPoint (D.bigonCode T J ν hJ J' ν' hJ').toUnorientedDiagram},
      S = S' → (markedCircle p S = markedCircle p' S ↔ markedCircle p S' = markedCircle p' S')
    from fun e => e ▸ Iff.rfl) himage).trans ?_
  rw [← D.mapPoint_bigonTwoData T J ν hJ J' ν' hJ' q,
    ← D.mapPoint_bigonTwoData T J ν hJ J' ν' hJ' q']
  exact ((D.bigonTwoData T J ν hJ J' ν' hJ').circlesAgree_identify _ q q').trans
    (Canon.LinkHomology.closedCircleOf_eq_iff_markedCircle hY _ _).symm

variable (s : (D.bigonComposite T J' ν' hJ').State)
  (hs : pieceState (withActive (OrientedTangleDiagram.bigon a c) T) s 0 =
      (![false, true] : Fin 2 → Bool) ∨
    pieceState (withActive (OrientedTangleDiagram.bigon a c) T) s 0 =
      (![true, false] : Fin 2 → Bool))
  (ha : ∀ j : Fin d, pieceState (withActive (OrientedTangleDiagram.bigon a c) T) s j.succ =
    pieceState (withActive (OrientedTangleDiagram.parallel a c) T) t j.succ)
  (P : MarkedPoint (D.bigonComposite T J' ν' hJ').linkCode.toUnorientedDiagram →
    MarkedPoint (D.flatComposite T J ν hJ).linkCode.toUnorientedDiagram → Prop)
  (hP : ∀ p q, P p q → D.IsOuter T J ν hJ J' ν' hJ' p ∧
    closedCircleOf hX ((D.bigonComposite T J' ν' hJ').stateSet b₁) p =
      closedCircleOf hX ((D.bigonComposite T J' ν' hJ').stateSet b₁)
        (D.keptPoint T J ν hJ J' ν' hJ' q))
  (hkept : ∀ q, P (D.keptPoint T J ν hJ J' ν' hJ' q) q)
  (hplace : ∀ z, ∃ p q, P p q ∧
    closedCircleOf hX ((D.bigonComposite T J' ν' hJ').stateSet s) p =
      closedCircleOf hX ((D.bigonComposite T J' ν' hJ').stateSet s)
        (D.placePoint (withActive (OrientedTangleDiagram.bigon a c) T) J' ν' hJ' (Sum.inl z)) ∧
    closedCircleOf hY ((D.flatComposite T J ν hJ).stateSet t) q =
      closedCircleOf hY ((D.flatComposite T J ν hJ).stateSet t)
        (D.placePoint (withActive (OrientedTangleDiagram.parallel a c) T) J ν hJ (Sum.inl z)))

include hb₁ himage hP in
/-- A linked pair has the circles of a kept pair or of a place of the arc diagram. -/
theorem linked_cases {p : MarkedPoint (D.bigonComposite T J' ν' hJ').linkCode.toUnorientedDiagram}
    {q : MarkedPoint (D.flatComposite T J ν hJ).linkCode.toUnorientedDiagram} (h : P p q) :
    (∃ l, p = Sum.inr (D.arcLoopNumber (withActive (OrientedTangleDiagram.bigon a c) T) J' ν' hJ'
        l) ∧
      closedCircleOf hY ((D.flatComposite T J ν hJ).stateSet t) q =
        closedCircleOf hY ((D.flatComposite T J ν hJ).stateSet t) (Sum.inr
          (D.arcLoopNumber (withActive (OrientedTangleDiagram.parallel a c) T) J ν hJ l))) ∨
    (∃ (j : Fin d) (l : Fin (T j).arcs.loops), p = Sum.inr
        (D.pieceLoopNumber (withActive (OrientedTangleDiagram.bigon a c) T) J' ν' hJ' j.succ l) ∧
      closedCircleOf hY ((D.flatComposite T J ν hJ).stateSet t) q =
        closedCircleOf hY ((D.flatComposite T J ν hJ).stateSet t) (Sum.inr
          (D.pieceLoopNumber (withActive (OrientedTangleDiagram.parallel a c) T) J ν hJ j.succ
            l))) ∨
    (∃ (j : Fin d) (k : Fin (T j).numCrossings) (u : Fin 4),
      p = Sum.inl ((D.bigonComposite T J' ν' hJ').dartSlot (finSigmaFinEquiv
        (⟨j.succ, k⟩ : Σ i, Fin (withActive (OrientedTangleDiagram.bigon a c) T i).numCrossings))
        u) ∧
      closedCircleOf hY ((D.flatComposite T J ν hJ).stateSet t) q =
        closedCircleOf hY ((D.flatComposite T J ν hJ).stateSet t)
          (Sum.inl ((D.flatComposite T J ν hJ).dartSlot (finSigmaFinEquiv (⟨j.succ, k⟩ :
            Σ i, Fin (withActive (OrientedTangleDiagram.parallel a c) T i).numCrossings)) u))) ∨
    ∃ z, closedCircleOf hX ((D.bigonComposite T J' ν' hJ').stateSet s) p =
        closedCircleOf hX ((D.bigonComposite T J' ν' hJ').stateSet s)
          (D.placePoint (withActive (OrientedTangleDiagram.bigon a c) T) J' ν' hJ' (Sum.inl z)) ∧
      closedCircleOf hY ((D.flatComposite T J ν hJ).stateSet t) q =
        closedCircleOf hY ((D.flatComposite T J ν hJ).stateSet t)
          (D.placePoint (withActive (OrientedTangleDiagram.parallel a c) T) J ν hJ
            (Sum.inl z)) := by
  obtain ⟨hout, hpq⟩ := hP p q h
  have hq : ∀ q₀, closedCircleOf hX ((D.bigonComposite T J' ν' hJ').stateSet b₁) p =
      closedCircleOf hX ((D.bigonComposite T J' ν' hJ').stateSet b₁)
        (D.keptPoint T J ν hJ J' ν' hJ' q₀) →
      closedCircleOf hY ((D.flatComposite T J ν hJ).stateSet t) q =
        closedCircleOf hY ((D.flatComposite T J ν hJ).stateSet t) q₀ := fun q₀ e =>
    (D.closedCircleOf_keptPoint_iff T J ν hJ J' ν' hJ' hX hY b₁ t himage q q₀).1
      (hpq.symm.trans e)
  rcases D.outer_cases T J ν hJ J' ν' hJ' hX hout with
    ⟨l, rfl⟩ | ⟨j, l, rfl⟩ | ⟨j, k, u, rfl⟩ | ⟨z, hz⟩
  · refine .inl ⟨l, rfl, hq _ ?_⟩
    exact congrArg (closedCircleOf hX _) (D.keptPoint_arcLoop T J ν hJ J' ν' hJ' l).symm
  · refine .inr (.inl ⟨j, l, rfl, hq _ ?_⟩)
    exact congrArg (closedCircleOf hX _) (D.keptPoint_pieceLoop T J ν hJ J' ν' hJ' j l).symm
  · refine .inr (.inr (.inl ⟨j, k, u, rfl, hq _ ?_⟩))
    exact congrArg (closedCircleOf hX _) (D.keptPoint_dart T J ν hJ J' ν' hJ' j k u).symm
  · refine .inr (.inr (.inr ⟨z, hz s, hq _ ?_⟩))
    exact (hz b₁).trans
      (D.closedCircleOf_keptPoint T J ν hJ J' ν' hJ' hX b₁ hb₁ (Sum.inl z)).symm

include hs ha hb₁ himage hP hkept hplace in
/-- The entry with the disks from a mixed smoothing is the surface of the links. -/
theorem codeEntry_bigonDisks :
    OrientedTangleDiagram.codeEntry hX hY
      (Cob3l.homMk (Cobordism.ofRel
          (D.SameCurve (withActive (OrientedTangleDiagram.bigon a c) T) J' ν' hJ' s)) ≫
        D.toPlanarArcCode.toArcDiagram.coblMap D.toPlanarArcCode.isRegions.1
          (X := fun j => Cob3l.of ((withActive (OrientedTangleDiagram.bigon a c) T j).smoothing
            (pieceState (withActive (OrientedTangleDiagram.bigon a c) T) s j)))
          (Y := fun j => Cob3l.of ((withActive (OrientedTangleDiagram.parallel a c) T j).smoothing
            (pieceState (withActive (OrientedTangleDiagram.parallel a c) T) t j)))
          (Fin.cases
            (motive := fun j =>
              Cob3l.of ((withActive (OrientedTangleDiagram.bigon a c) T j).smoothing
                (pieceState (withActive (OrientedTangleDiagram.bigon a c) T) s j)) ⟶
              Cob3l.of ((withActive (OrientedTangleDiagram.parallel a c) T j).smoothing
                (pieceState (withActive (OrientedTangleDiagram.parallel a c) T) t j)))
            (Cob3l.homMk (Cobordism.disks
              ((OrientedTangleDiagram.bigon a c).smoothing
                (pieceState (withActive (OrientedTangleDiagram.bigon a c) T) s 0))
              ((OrientedTangleDiagram.parallel a c).smoothing
                (pieceState (withActive (OrientedTangleDiagram.parallel a c) T) t 0))))
            (fun j => cubeDelta (fun u => Cob3l.of ((T j).smoothing u))
              (pieceState (withActive (OrientedTangleDiagram.bigon a c) T) s j.succ)
              (pieceState (withActive (OrientedTangleDiagram.parallel a c) T) t j.succ))) ≫
        Cob3l.homMk (Cobordism.ofRel (Function.swap
          (D.SameCurve (withActive (OrientedTangleDiagram.parallel a c) T) J ν hJ t)))) =
      pointSurface ℤ (D := (D.bigonComposite T J' ν' hJ').linkCode)
        (D' := (D.flatComposite T J ν hJ).linkCode) hX hY
        ((D.bigonComposite T J' ν' hJ').stateSet s) ((D.flatComposite T J ν hJ).stateSet t) P := by
  classical
  obtain ⟨hc, hd, hC⟩ := bigonDisks_cases hs
    (pieceState (withActive (OrientedTangleDiagram.parallel a c) T) t 0)
  have hcurve : ∀ z, D.CircleLink T J' ν' hJ' J ν hJ s t hX hY P
      (Sum.inl (closedCircleOf hX _
        (D.placePoint (withActive (OrientedTangleDiagram.bigon a c) T) J' ν' hJ' (Sum.inl z))))
      (Sum.inr (Sum.inl (closedCircleOf hY _
        (D.placePoint (withActive (OrientedTangleDiagram.parallel a c) T) J ν hJ
          (Sum.inl z))))) := by
    intro z
    obtain ⟨p, q, hpq, hp, hq⟩ := hplace z
    exact .rel _ _ ⟨_, _, rfl, rfl, p, q, hpq, hp, hq⟩
  refine D.codeEntry_actCob T J' ν' hJ' J ν hJ s t _ hX hY ha P hc Finset.univ
    (fun l hl => absurd (Finset.mem_univ l) hl) hd hcurve (fun l => ?_) (fun j l => ?_)
    (fun j k u => ?_) (D.circleLink_hole T J' ν' hJ' J ν hJ s t hX hY _ P hC hcurve)
    fun p q hpq => ?_
  · refine .rel _ _ ⟨_, _, rfl, rfl, _, _, hkept _, ?_, rfl⟩
    exact congrArg (closedCircleOf hX _) (D.keptPoint_arcLoop T J ν hJ J' ν' hJ' l)
  · refine .rel _ _ ⟨_, _, rfl, rfl, _, _, hkept _, ?_, rfl⟩
    exact congrArg (closedCircleOf hX _) (D.keptPoint_pieceLoop T J ν hJ J' ν' hJ' j l)
  · refine .rel _ _ ⟨_, _, rfl, rfl, _, _, hkept _, ?_, rfl⟩
    exact congrArg (closedCircleOf hX _) (D.keptPoint_dart T J ν hJ J' ν' hJ' j k u)
  · have hbot : ∀ {p p' : MarkedPoint (D.bigonComposite T J' ν' hJ').linkCode.toUnorientedDiagram},
        closedCircleOf hX ((D.bigonComposite T J' ν' hJ').stateSet s) p =
          closedCircleOf hX ((D.bigonComposite T J' ν' hJ').stateSet s) p' →
        D.botAt T J' ν' hJ' J ν hJ s t hX p = D.botAt T J' ν' hJ' J ν hJ s t hX p' := fun e => by
      unfold botAt
      erw [e]
    have htop : ∀ {q q' : MarkedPoint (D.flatComposite T J ν hJ).linkCode.toUnorientedDiagram},
        closedCircleOf hY ((D.flatComposite T J ν hJ).stateSet t) q =
          closedCircleOf hY ((D.flatComposite T J ν hJ).stateSet t) q' →
        D.topAt T J' ν' hJ' J ν hJ s t hY q = D.topAt T J' ν' hJ' J ν hJ s t hY q' := fun e => by
      unfold topAt
      erw [e]
    rcases D.linked_cases T J ν hJ J' ν' hJ' hX hY b₁ t hb₁ himage s P hP hpq with
      ⟨l, rfl, hq⟩ | ⟨j, l, rfl, hq⟩ | ⟨j, k, u, rfl, hq⟩ | ⟨z, hp, hq⟩
    · rw [htop hq]
      exact D.actCob_rel_arcLoop T J' ν' hJ' J ν hJ s t _ hX hY l
    · rw [htop hq]
      exact D.actCob_rel_pieceLoop T J' ν' hJ' J ν hJ s t _ hX hY ha j l
    · rw [htop hq]
      exact D.actCob_rel_dart T J' ν' hJ' J ν hJ s t _ hX hY ha j k u
    · rw [hbot hp, htop hq]
      exact D.actCob_rel_curve T J' ν' hJ' J ν hJ s t _ hX hY z

include hs ha hb₁ himage hP hkept hplace in
/-- The entry with the disks to a mixed smoothing is the surface of the links read backwards. -/
theorem codeEntry_bigonDisksInv :
    OrientedTangleDiagram.codeEntry hY hX
      (Cob3l.homMk (Cobordism.ofRel
          (D.SameCurve (withActive (OrientedTangleDiagram.parallel a c) T) J ν hJ t)) ≫
        D.toPlanarArcCode.toArcDiagram.coblMap D.toPlanarArcCode.isRegions.1
          (X := fun j => Cob3l.of ((withActive (OrientedTangleDiagram.parallel a c) T j).smoothing
            (pieceState (withActive (OrientedTangleDiagram.parallel a c) T) t j)))
          (Y := fun j => Cob3l.of ((withActive (OrientedTangleDiagram.bigon a c) T j).smoothing
            (pieceState (withActive (OrientedTangleDiagram.bigon a c) T) s j)))
          (Fin.cases
            (motive := fun j =>
              Cob3l.of ((withActive (OrientedTangleDiagram.parallel a c) T j).smoothing
                (pieceState (withActive (OrientedTangleDiagram.parallel a c) T) t j)) ⟶
              Cob3l.of ((withActive (OrientedTangleDiagram.bigon a c) T j).smoothing
                (pieceState (withActive (OrientedTangleDiagram.bigon a c) T) s j)))
            (Cob3l.homMk (Cobordism.disks
              ((OrientedTangleDiagram.parallel a c).smoothing
                (pieceState (withActive (OrientedTangleDiagram.parallel a c) T) t 0))
              ((OrientedTangleDiagram.bigon a c).smoothing
                (pieceState (withActive (OrientedTangleDiagram.bigon a c) T) s 0))))
            (fun j => cubeDelta (fun u => Cob3l.of ((T j).smoothing u))
              (pieceState (withActive (OrientedTangleDiagram.parallel a c) T) t j.succ)
              (pieceState (withActive (OrientedTangleDiagram.bigon a c) T) s j.succ))) ≫
        Cob3l.homMk (Cobordism.ofRel (Function.swap
          (D.SameCurve (withActive (OrientedTangleDiagram.bigon a c) T) J' ν' hJ' s)))) =
      pointSurface ℤ (D := (D.flatComposite T J ν hJ).linkCode)
        (D' := (D.bigonComposite T J' ν' hJ').linkCode) hY hX
        ((D.flatComposite T J ν hJ).stateSet t) ((D.bigonComposite T J' ν' hJ').stateSet s)
        (Function.swap P) := by
  classical
  obtain ⟨hc, hd, hC⟩ := bigonDisksInv_cases hs
    (pieceState (withActive (OrientedTangleDiagram.parallel a c) T) t 0)
  have ha' := fun j => (ha j).symm
  have hcurve : ∀ z, D.CircleLink T J ν hJ J' ν' hJ' t s hY hX (Function.swap P)
      (Sum.inl (closedCircleOf hY _
        (D.placePoint (withActive (OrientedTangleDiagram.parallel a c) T) J ν hJ (Sum.inl z))))
      (Sum.inr (Sum.inl (closedCircleOf hX _
        (D.placePoint (withActive (OrientedTangleDiagram.bigon a c) T) J' ν' hJ'
          (Sum.inl z))))) := by
    intro z
    obtain ⟨p, q, hpq, hp, hq⟩ := hplace z
    exact .rel _ _ ⟨_, _, rfl, rfl, q, p, hpq, hq, hp⟩
  refine D.codeEntry_actCob T J ν hJ J' ν' hJ' t s _ hY hX ha' (Function.swap P) hc Finset.univ
    (fun l hl => absurd (Finset.mem_univ l) hl) hd hcurve (fun l => ?_) (fun j l => ?_)
    (fun j k u => ?_) (D.circleLink_hole T J ν hJ J' ν' hJ' t s hY hX _ _ hC hcurve)
    fun q p hpq => ?_
  · refine .rel _ _ ⟨_, _, rfl, rfl, _, _, hkept _, rfl, ?_⟩
    exact congrArg (closedCircleOf hX _) (D.keptPoint_arcLoop T J ν hJ J' ν' hJ' l)
  · refine .rel _ _ ⟨_, _, rfl, rfl, _, _, hkept _, rfl, ?_⟩
    exact congrArg (closedCircleOf hX _) (D.keptPoint_pieceLoop T J ν hJ J' ν' hJ' j l)
  · refine .rel _ _ ⟨_, _, rfl, rfl, _, _, hkept _, rfl, ?_⟩
    exact congrArg (closedCircleOf hX _) (D.keptPoint_dart T J ν hJ J' ν' hJ' j k u)
  · have hbot : ∀ {q q' : MarkedPoint (D.flatComposite T J ν hJ).linkCode.toUnorientedDiagram},
        closedCircleOf hY ((D.flatComposite T J ν hJ).stateSet t) q =
          closedCircleOf hY ((D.flatComposite T J ν hJ).stateSet t) q' →
        D.botAt T J ν hJ J' ν' hJ' t s hY q = D.botAt T J ν hJ J' ν' hJ' t s hY q' := fun e => by
      unfold botAt
      erw [e]
    have htop : ∀ {p p' : MarkedPoint (D.bigonComposite T J' ν' hJ').linkCode.toUnorientedDiagram},
        closedCircleOf hX ((D.bigonComposite T J' ν' hJ').stateSet s) p =
          closedCircleOf hX ((D.bigonComposite T J' ν' hJ').stateSet s) p' →
        D.topAt T J ν hJ J' ν' hJ' t s hX p = D.topAt T J ν hJ J' ν' hJ' t s hX p' := fun e => by
      unfold topAt
      erw [e]
    rcases D.linked_cases T J ν hJ J' ν' hJ' hX hY b₁ t hb₁ himage s P hP hpq with
      ⟨l, rfl, hq⟩ | ⟨j, l, rfl, hq⟩ | ⟨j, k, u, rfl, hq⟩ | ⟨z, hp, hq⟩
    · rw [hbot hq]
      exact D.actCob_rel_arcLoop T J ν hJ J' ν' hJ' t s _ hY hX l
    · rw [hbot hq]
      exact D.actCob_rel_pieceLoop T J ν hJ J' ν' hJ' t s _ hY hX ha' j l
    · rw [hbot hq]
      exact D.actCob_rel_dart T J ν hJ J' ν' hJ' t s _ hY hX ha' j k u
    · rw [htop hp, hbot hq]
      exact D.actCob_rel_curve T J ν hJ J' ν' hJ' t s _ hY hX z

end OrientedPlanarArcCode

end BarNatan
