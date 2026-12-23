/-
Entries in a hole from the marked points outside it.
-/
import Canon.Bridge.Proofs.BarNatan.ActTransfer
import Canon.Bridge.Proofs.BarNatan.SameSurface
import Canon.Bridge.Proofs.BarNatan.BigonLinks

/-!
# Links outside a hole

The marked points of a composite that matter outside the hole `0` are the closed arcs of the arc
diagram, the closed curves and darts of the other pieces and the places of the arc diagram.  Links
between two composites that join each of them to its counterpart, and nothing else, span the
surface of the disks in the hole.

## Main definitions and results

* `BarNatan.OrientedPlanarArcCode.Kind`, `kindPoint`: these points;
* `BarNatan.OrientedPlanarArcCode.LinksKinds`: links that join counterparts;
* `BarNatan.OrientedPlanarArcCode.codeEntry_disks_of_linksKinds`: the surface of the disks;
* `BarNatan.OrientedPlanarArcCode.circleMap_kindPoint`: counterparts in equal smoothings;
* `BarNatan.OrientedPlanarArcCode.closedCircleOf_kindPoint_ne`: they miss circles in the hole.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace BarNatan.OrientedPlanarArcCode

open CategoryTheory ArcDiagram
open OrientedTangleDiagram (codeEntry)
open Canon.LinkHomology (MarkedPoint pointSurface)
open Canon.UnorientedVirtualTangleDiagram (closedCircleOf)

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))

/-- A marked point outside the hole `0`, named without the diagram in the hole. -/
inductive Kind
  /-- A closed arc of the arc diagram. -/
  | arc (l : Fin D.toPlanarArcCode.toArcDiagram.loops)
  /-- A closed curve of another piece. -/
  | piece (j : Fin d) (l : Fin (T j).arcs.loops)
  /-- A dart of another piece. -/
  | dart (j : Fin d) (c : Fin (T j).numCrossings) (p : Fin 4)
  /-- A place of the arc diagram. -/
  | place (z : ArcEnd (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length) 0)

variable {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)

/-- The marked point of a composite named by a point outside the hole. -/
def kindPoint : D.Kind T →
    MarkedPoint (D.composite (withActive L T) J ν hJ).linkCode.toUnorientedDiagram
  | .arc l => Sum.inr (D.arcLoopNumber (withActive L T) J ν hJ l)
  | .piece j l => Sum.inr (D.pieceLoopNumber (withActive L T) J ν hJ j.succ l)
  | .dart j c p => Sum.inl ((D.composite (withActive L T) J ν hJ).dartSlot
      (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive L T i).numCrossings)) p)
  | .place z => D.placePoint (withActive L T) J ν hJ (Sum.inl z)

/-- The marked point at a dart of the hole `0`. -/
def holePoint (x : Σ _ : Fin L.numCrossings, Fin 4) :
    MarkedPoint (D.composite (withActive L T) J ν hJ).linkCode.toUnorientedDiagram :=
  Sum.inl ((D.composite (withActive L T) J ν hJ).dartSlot
    (finSigmaFinEquiv (⟨0, x.1⟩ : Σ i, Fin (withActive L T i).numCrossings)) x.2)

/-- A marked point is a dart of the hole `0` or is named outside it. -/
theorem exists_holePoint_or_kindPoint (h0 : L.arcs.loops = 0)
    (p : MarkedPoint (D.composite (withActive L T) J ν hJ).linkCode.toUnorientedDiagram) :
    (∃ x, p = D.holePoint T J ν hJ x) ∨ ∃ k, p = D.kindPoint T J ν hJ k := by
  rcases p with y | n
  · obtain ⟨i, c, u, rfl⟩ := D.exists_dart_eq (withActive L T) J ν hJ y
    cases i using Fin.cases with
    | zero => exact .inl ⟨⟨c, u⟩, rfl⟩
    | succ j => exact .inr ⟨.dart j c u, rfl⟩
  · rcases D.exists_loop_cases (withActive L T) J ν hJ n with ⟨l, rfl⟩ | ⟨i, l, rfl⟩ | ⟨γ, rfl⟩
    · exact .inr ⟨.arc l, rfl⟩
    · cases i using Fin.cases with
      | zero => exact absurd l.2 (by show ¬(l : ℕ) < L.arcs.loops; omega)
      | succ j => exact .inr ⟨.piece j l, rfl⟩
    · obtain ⟨z, hz⟩ := exists_mk_inl_eq_of_substLoop D.toPlanarArcCode.toArcDiagram _ γ
      exact .inr ⟨.place z,
        ((D.placePoint_eq_seam_iff (withActive L T) J ν hJ (Sum.inl z) γ).2 hz).symm⟩

variable (a : (D.composite (withActive L T) J ν hJ).State)
  (hX : (D.composite (withActive L T) J ν hJ).linkTangle.IsPlanar)

/-- A dart of the hole on the arc to an end of the hole has the circle of that end. -/
theorem closedCircleOf_holePoint {x : Σ _ : Fin L.numCrossings, Fin 4} {q : Fin s₀.length}
    (h : (L.arcs.smoothingCurve fun c =>
      crossingSmoothing (L.oddOver c) (pieceState (withActive L T) a 0 c)).r
        (Sum.inl (Sum.inr x)) (Sum.inl (Sum.inl q))) :
    closedCircleOf hX ((D.composite (withActive L T) J ν hJ).stateSet a)
        (D.holePoint T J ν hJ x) =
      closedCircleOf hX ((D.composite (withActive L T) J ν hJ).stateSet a)
        (D.kindPoint T J ν hJ (.place (Sum.inr ⟨0, q⟩))) :=
  D.closedCircleOf_dartSlot_of_boundary (withActive L T) J ν hJ a hX 0 x.1 x.2 q h

/-- A point named outside the hole is on no closed curve inside it. -/
theorem closedCircleOf_kindPoint_ne {x : Σ _ : Fin L.numCrossings, Fin 4}
    (hx : ∀ q : Fin s₀.length, ¬ (L.arcs.smoothingCurve fun c =>
      crossingSmoothing (L.oddOver c) (pieceState (withActive L T) a 0 c)).r
        (Sum.inl (Sum.inr x)) (Sum.inl (Sum.inl q)))
    (k : D.Kind T) :
    closedCircleOf hX ((D.composite (withActive L T) J ν hJ).stateSet a)
        (D.kindPoint T J ν hJ k) ≠
      closedCircleOf hX ((D.composite (withActive L T) J ν hJ).stateSet a)
        (D.holePoint T J ν hJ x) := by
  obtain ⟨δ, hδ⟩ : ∃ δ : (L.arcs.SubstLoop fun c =>
      (crossingSmoothing (L.oddOver c) (pieceState (withActive L T) a 0 c)).toArcDiagram),
      Quotient.mk _ (Sum.inl (Sum.inr x)) = δ.1 := by
    rcases he : L.arcs.smoothingEndOf (fun c =>
        crossingSmoothing (L.oddOver c) (pieceState (withActive L T) a 0 c))
        (Sum.inl (Sum.inr x)) with q | δ
    · exact absurd (smoothingCurve_of_smoothingEndOf_eq_inl _ _ he) (hx q)
    · exact ⟨δ, (smoothingEndOf_eq_inr_iff _ _).1 he⟩
  intro h
  have hinner := D.worldCircle_inner (withActive L T) J ν hJ a hX 0 x.1 x.2 δ hδ
  have hinj : Function.Injective (D.worldCircle (withActive L T) J ν hJ a hX) :=
    ((D.composite (withActive L T) J ν hJ).loopCircleEquiv hX a).injective.comp
      (D.worldIso (withActive L T) J ν hJ a).loop.symm.injective
  cases k with
  | arc l =>
    exact absurd (hinj ((D.worldCircle_arcLoop (withActive L T) J ν hJ a hX l).trans
      (h.trans hinner.symm))) Sum.inl_ne_inr
  | piece j l =>
    exact Fin.succ_ne_zero j (congrArg Sigma.fst (Sum.inl_injective (Sum.inr_injective
      (hinj ((D.worldCircle_pieceLoop (withActive L T) J ν hJ a hX j.succ l).trans
        (h.trans hinner.symm))))))
  | dart j c p =>
    rcases (T j).rel_cubeCob_dart (u := pieceState (withActive L T) a j.succ) rfl c p with
      ⟨δ', -, hδ', -, -⟩ | ⟨q, hq, -⟩
    · exact Fin.succ_ne_zero j (congrArg Sigma.fst (Sum.inl_injective (Sum.inr_injective
        (hinj ((D.worldCircle_inner (withActive L T) J ν hJ a hX j.succ c p δ' hδ').trans
          (h.trans hinner.symm))))))
    · exact absurd (hinj (((D.worldCircle_curve (withActive L T) J ν hJ a hX _).trans
        (D.closedCircleOf_dartSlot_of_boundary (withActive L T) J ν hJ a hX j.succ c p q hq).symm
        ).trans (h.trans hinner.symm)) |> Sum.inr_injective) Sum.inr_ne_inl
  | place z =>
    exact absurd (hinj ((D.worldCircle_curve (withActive L T) J ν hJ a hX z).trans
      (h.trans hinner.symm)) |> Sum.inr_injective) Sum.inr_ne_inl

variable {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')
  (a' : (D.composite (withActive L' T) J' ν' hJ').State)
  (hY : (D.composite (withActive L' T) J' ν' hJ').linkTangle.IsPlanar)

/-- Counterparts outside the hole correspond in equal smoothings. -/
theorem circleMap_kindPoint (h : SameSmoothing D T J ν hJ J' ν' hJ' a a') (k : D.Kind T) :
    D.circleMap T J ν hJ J' ν' hJ' a a' hX hY h
        (closedCircleOf hX ((D.composite (withActive L T) J ν hJ).stateSet a)
          (D.kindPoint T J ν hJ k)) =
      closedCircleOf hY ((D.composite (withActive L' T) J' ν' hJ').stateSet a')
        (D.kindPoint T J' ν' hJ' k) := by
  cases k with
  | arc l => exact D.circleMap_arcLoop T J ν hJ J' ν' hJ' a a' hX hY h l
  | piece j l => exact D.circleMap_pieceLoop T J ν hJ J' ν' hJ' a a' hX hY h j l
  | dart j c p => exact D.circleMap_dart T J ν hJ J' ν' hJ' a a' hX hY h j c p
  | place z => exact D.circleMap_curve T J ν hJ J' ν' hJ' a a' hX hY h z

/-- Two marked points that have the circles of one point named outside the hole. -/
def IsKindPair (p : MarkedPoint (D.composite (withActive L T) J ν hJ).linkCode.toUnorientedDiagram)
    (q : MarkedPoint (D.composite (withActive L' T) J' ν' hJ').linkCode.toUnorientedDiagram) :
    Prop :=
  ∃ k, closedCircleOf hX ((D.composite (withActive L T) J ν hJ).stateSet a) p =
      closedCircleOf hX ((D.composite (withActive L T) J ν hJ).stateSet a)
        (D.kindPoint T J ν hJ k) ∧
    closedCircleOf hY ((D.composite (withActive L' T) J' ν' hJ').stateSet a') q =
      closedCircleOf hY ((D.composite (withActive L' T) J' ν' hJ').stateSet a')
        (D.kindPoint T J' ν' hJ' k)

/-- The links join the circles of counterparts, and only these. -/
structure LinksKinds
    (P : MarkedPoint (D.composite (withActive L T) J ν hJ).linkCode.toUnorientedDiagram →
      MarkedPoint (D.composite (withActive L' T) J' ν' hJ').linkCode.toUnorientedDiagram → Prop) :
    Prop where
  /-- Linked points are counterparts. -/
  isKindPair : ∀ p q, P p q → D.IsKindPair T J ν hJ a hX J' ν' hJ' a' hY p q
  /-- Counterparts are linked. -/
  exists_link : ∀ k, ∃ p q, P p q ∧
    closedCircleOf hX ((D.composite (withActive L T) J ν hJ).stateSet a) p =
      closedCircleOf hX ((D.composite (withActive L T) J ν hJ).stateSet a)
        (D.kindPoint T J ν hJ k) ∧
    closedCircleOf hY ((D.composite (withActive L' T) J' ν' hJ').stateSet a') q =
      closedCircleOf hY ((D.composite (withActive L' T) J' ν' hJ').stateSet a')
        (D.kindPoint T J' ν' hJ' k)

variable {P : MarkedPoint (D.composite (withActive L T) J ν hJ).linkCode.toUnorientedDiagram →
  MarkedPoint (D.composite (withActive L' T) J' ν' hJ').linkCode.toUnorientedDiagram → Prop}

/-- The links read backwards. -/
theorem LinksKinds.swap (hP : D.LinksKinds T J ν hJ a hX J' ν' hJ' a' hY P) :
    D.LinksKinds T J' ν' hJ' a' hY J ν hJ a hX (Function.swap P) where
  isKindPair q p h := (hP.isKindPair p q h).imp fun _ hk => ⟨hk.2, hk.1⟩
  exists_link k :=
    let ⟨p, q, h, hp, hq⟩ := hP.exists_link k
    ⟨q, p, h, hq, hp⟩

/-- **Disks in the hole.**  Links of counterparts span the surface of the disks, when these join
no more than the arcs of the two smoothings do. -/
theorem codeEntry_disks_of_linksKinds
    (ha : ∀ j : Fin d,
      pieceState (withActive L T) a j.succ = pieceState (withActive L' T) a' j.succ)
    (hd : (Fintype.card ((L.smoothing (pieceState (withActive L T) a 0)).Loop ⊕
        (L'.smoothing (pieceState (withActive L' T) a' 0)).Loop) : ℤ) ≤
      (D.holeDisks T J ν hJ J' ν' hJ' a a').degree + 1)
    (hC : ∀ x y, (D.holeDisks T J ν hJ J' ν' hJ' a a').rel.r x y → x = y ∨
      ∃ q q', x = Sum.inl q ∧ y = Sum.inl q' ∧ (q' = q ∨
        q' = (L.smoothing (pieceState (withActive L T) a 0)).pair q ∨
        q' = (L'.smoothing (pieceState (withActive L' T) a' 0)).pair q ∨
        q' = (L.smoothing (pieceState (withActive L T) a 0)).pair
          ((L'.smoothing (pieceState (withActive L' T) a' 0)).pair q)))
    (hP : D.LinksKinds T J ν hJ a hX J' ν' hJ' a' hY P) :
    codeEntry hX hY (Cob3l.homMk (Cobordism.ofRel (D.SameCurve (withActive L T) J ν hJ a)) ≫
      D.toPlanarArcCode.toArcDiagram.coblMap D.toPlanarArcCode.isRegions.1
        (X := fun j => Cob3l.of
          ((withActive L T j).smoothing (pieceState (withActive L T) a j)))
        (Y := fun j => Cob3l.of
          ((withActive L' T j).smoothing (pieceState (withActive L' T) a' j)))
        (Fin.cases
          (motive := fun j =>
            Cob3l.of ((withActive L T j).smoothing (pieceState (withActive L T) a j)) ⟶
              Cob3l.of ((withActive L' T j).smoothing (pieceState (withActive L' T) a' j)))
          (Cob3l.homMk (D.holeDisks T J ν hJ J' ν' hJ' a a'))
          (fun j => cubeDelta (fun u => Cob3l.of ((T j).smoothing u))
            (pieceState (withActive L T) a j.succ)
            (pieceState (withActive L' T) a' j.succ))) ≫
      Cob3l.homMk (Cobordism.ofRel
        (Function.swap (D.SameCurve (withActive L' T) J' ν' hJ' a')))) =
      pointSurface ℤ (D := (D.composite (withActive L T) J ν hJ).linkCode)
        (D' := (D.composite (withActive L' T) J' ν' hJ').linkCode) hX hY
        ((D.composite (withActive L T) J ν hJ).stateSet a)
        ((D.composite (withActive L' T) J' ν' hJ').stateSet a') P := by
  classical
  have hlink : ∀ k, D.CircleLink T J ν hJ J' ν' hJ' a a' hX hY P
      (Sum.inl (closedCircleOf hX _ (D.kindPoint T J ν hJ k)))
      (Sum.inr (Sum.inl (closedCircleOf hY _ (D.kindPoint T J' ν' hJ' k)))) := fun k => by
    obtain ⟨p, q, h, hp, hq⟩ := hP.exists_link k
    exact .rel _ _ ⟨_, _, rfl, rfl, p, q, h, hp, hq⟩
  refine D.codeEntry_actCob T J ν hJ J' ν' hJ' a a' _ hX hY ha P rfl Finset.univ
    (fun l hl => absurd (Finset.mem_univ l) hl) (by simpa using hd) (fun z => hlink (.place z))
    (fun l => hlink (.arc l)) (fun j l => hlink (.piece j l))
    (fun j c p => hlink (.dart j c p))
    (D.circleLink_hole T J ν hJ J' ν' hJ' a a' hX hY _ P hC fun z => hlink (.place z))
    fun p q h => ?_
  obtain ⟨k, hp, hq⟩ := hP.isKindPair p q h
  unfold botAt topAt
  erw [hp, hq]
  cases k with
  | arc l => exact D.actCob_rel_arcLoop T J ν hJ J' ν' hJ' a a' _ hX hY l
  | piece j l => exact D.actCob_rel_pieceLoop T J ν hJ J' ν' hJ' a a' _ hX hY ha j l
  | dart j c p => exact D.actCob_rel_dart T J ν hJ J' ν' hJ' a a' _ hX hY ha j c p
  | place z => exact D.actCob_rel_curve T J ν hJ J' ν' hJ' a a' _ hX hY z

end BarNatan.OrientedPlanarArcCode
