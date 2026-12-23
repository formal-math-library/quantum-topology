/-
An entry of a local step inside a diagram, read on the codes of the two composites.
-/
import Canon.Bridge.Proofs.BarNatan.CompositePlaces
import Canon.Bridge.Proofs.BarNatan.ProductPiece
import Canon.Lemmas.BarNatan.PlanarOperation

/-!
# Local cobordisms inside a diagram

A cobordism in the hole `0`, with products in the other holes, is carried to the surface of links
between marked points of the two codes as soon as these links join what the cobordism joins and
the cobordism has degree large enough to leave no room for handles.

## Main results

* `BarNatan.OrientedPlanarArcCode.actCob_rel_*`: what the glued surface joins;
* `BarNatan.OrientedPlanarArcCode.codeEntry_actCob`: the comparison.
-/

namespace BarNatan.OrientedPlanarArcCode

open CategoryTheory ArcDiagram
open OrientedTangleDiagram (codeEntry)
open Canon.BarNatan.Cobordism (LinkStep)
open Canon.LinkHomology (MarkedPoint pointSurface)
open Canon.UnorientedVirtualTangleDiagram (closedCircleOf stateSmoothing)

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

/-- The cobordisms in the holes: `C₀` in the hole `0`, products in the others. -/
def actPieces (C₀ : Cobordism (L.smoothing (pieceState (withActive L T) a 0))
    (L'.smoothing (pieceState (withActive L' T) a' 0))) (j : Fin (d + 1)) :
    Cobordism ((withActive L T j).smoothing (pieceState (withActive L T) a j))
      ((withActive L' T j).smoothing (pieceState (withActive L' T) a' j)) :=
  Fin.cases (motive := fun j => Cobordism
      ((withActive L T j).smoothing (pieceState (withActive L T) a j))
      ((withActive L' T j).smoothing (pieceState (withActive L' T) a' j))) C₀
    (fun j => (T j).cubeCob (pieceState (withActive L T) a j.succ)
      (pieceState (withActive L' T) a' j.succ)) j

variable (C₀ : Cobordism (L.smoothing (pieceState (withActive L T) a 0))
    (L'.smoothing (pieceState (withActive L' T) a' 0)))

/-- The glued cobordism. -/
def actCob := D.toPlanarArcCode.toArcDiagram.map (D.actPieces T J ν hJ J' ν' hJ' a a' C₀)

/-- A bottom port of the glued cobordism at the circle of a marked point. -/
noncomputable def botAt (hX : (D.composite (withActive L T) J ν hJ).linkTangle.IsPlanar)
    (p : MarkedPoint (D.composite (withActive L T) J ν hJ).linkCode.toUnorientedDiagram) :
    Port (D.toPlanarArcCode.toArcDiagram.smoothing fun j =>
        (withActive L T j).smoothing (pieceState (withActive L T) a j))
      (D.toPlanarArcCode.toArcDiagram.smoothing fun j =>
        (withActive L' T j).smoothing (pieceState (withActive L' T) a' j)) :=
  Sum.inr (Sum.inl ((D.worldIso (withActive L T) J ν hJ a).loop
    (((D.composite (withActive L T) J ν hJ).loopCircleEquiv hX a).symm
      (closedCircleOf hX ((D.composite (withActive L T) J ν hJ).stateSet a) p))))

/-- A top port of the glued cobordism at the circle of a marked point. -/
noncomputable def topAt (hY : (D.composite (withActive L' T) J' ν' hJ').linkTangle.IsPlanar)
    (q : MarkedPoint (D.composite (withActive L' T) J' ν' hJ').linkCode.toUnorientedDiagram) :
    Port (D.toPlanarArcCode.toArcDiagram.smoothing fun j =>
        (withActive L T j).smoothing (pieceState (withActive L T) a j))
      (D.toPlanarArcCode.toArcDiagram.smoothing fun j =>
        (withActive L' T j).smoothing (pieceState (withActive L' T) a' j)) :=
  Sum.inr (Sum.inr ((D.worldIso (withActive L' T) J' ν' hJ' a').loop
    (((D.composite (withActive L' T) J' ν' hJ').loopCircleEquiv hY a').symm
      (closedCircleOf hY ((D.composite (withActive L' T) J' ν' hJ').stateSet a') q))))

variable (hX : (D.composite (withActive L T) J ν hJ).linkTangle.IsPlanar)
  (hY : (D.composite (withActive L' T) J' ν' hJ').linkTangle.IsPlanar)

theorem botAt_eq {p : MarkedPoint (D.composite (withActive L T) J ν
    hJ).linkCode.toUnorientedDiagram}
    {l : (D.toPlanarArcCode.toArcDiagram.smoothing fun j =>
      (withActive L T j).smoothing (pieceState (withActive L T) a j)).Loop}
    (h : D.worldCircle (withActive L T) J ν hJ a hX l =
      closedCircleOf hX ((D.composite (withActive L T) J ν hJ).stateSet a) p) :
    D.botAt T J ν hJ J' ν' hJ' a a' hX p = Sum.inr (Sum.inl l) := by
  unfold botAt
  rw [← h, worldCircle, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

theorem topAt_eq
    {q : MarkedPoint (D.composite (withActive L' T) J' ν' hJ').linkCode.toUnorientedDiagram}
    {l : (D.toPlanarArcCode.toArcDiagram.smoothing fun j =>
      (withActive L' T j).smoothing (pieceState (withActive L' T) a' j)).Loop}
    (h : D.worldCircle (withActive L' T) J' ν' hJ' a' hY l =
      closedCircleOf hY ((D.composite (withActive L' T) J' ν' hJ').stateSet a') q) :
    D.topAt T J ν hJ J' ν' hJ' a a' hY q = Sum.inr (Sum.inr l) := by
  unfold topAt
  rw [← h, worldCircle, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- The glued surface joins the two circles through a marked point of the arc diagram. -/
theorem actCob_rel_curve (z : ArcEnd (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length) 0) :
    (D.actCob T J ν hJ J' ν' hJ' a a' C₀).rel.r
      (D.botAt T J ν hJ J' ν' hJ' a a' hX (D.placePoint (withActive L T) J ν hJ (Sum.inl z)))
      (D.topAt T J ν hJ J' ν' hJ' a a' hY
        (D.placePoint (withActive L' T) J' ν' hJ' (Sum.inl z))) := by
  erw [D.botAt_eq T J ν hJ J' ν' hJ' a a' hX (D.worldCircle_curve (withActive L T) J ν hJ a hX z),
    D.topAt_eq T J ν hJ J' ν' hJ' a a' hY (D.worldCircle_curve (withActive L' T) J' ν' hJ' a' hY z)]
  exact (ArcDiagram.map_rel_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inr (.inr ⟨Sum.inl z, rfl, rfl⟩)))

theorem actCob_rel_arcLoop (l : Fin D.toPlanarArcCode.toArcDiagram.loops) :
    (D.actCob T J ν hJ J' ν' hJ' a a' C₀).rel.r
      (D.botAt T J ν hJ J' ν' hJ' a a' hX (Sum.inr (D.arcLoopNumber (withActive L T) J ν hJ l)))
      (D.topAt T J ν hJ J' ν' hJ' a a' hY
        (Sum.inr (D.arcLoopNumber (withActive L' T) J' ν' hJ' l))) := by
  erw [D.botAt_eq T J ν hJ J' ν' hJ' a a' hX (D.worldCircle_arcLoop (withActive L T) J ν hJ a hX l),
    D.topAt_eq T J ν hJ J' ν' hJ' a a' hY
      (D.worldCircle_arcLoop (withActive L' T) J' ν' hJ' a' hY l)]
  exact (ArcDiagram.map_rel_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inr (.inl ⟨l, rfl, rfl⟩)))

variable (ha : ∀ j : Fin d,
  pieceState (withActive L T) a j.succ = pieceState (withActive L' T) a' j.succ)

include ha

theorem actCob_rel_pieceLoop (j : Fin d) (l : Fin (T j).arcs.loops) :
    (D.actCob T J ν hJ J' ν' hJ' a a' C₀).rel.r
      (D.botAt T J ν hJ J' ν' hJ' a a' hX
        (Sum.inr (D.pieceLoopNumber (withActive L T) J ν hJ j.succ l)))
      (D.topAt T J ν hJ J' ν' hJ' a a' hY
        (Sum.inr (D.pieceLoopNumber (withActive L' T) J' ν' hJ' j.succ l))) := by
  erw [D.botAt_eq T J ν hJ J' ν' hJ' a a' hX
      (D.worldCircle_pieceLoop (withActive L T) J ν hJ a hX j.succ l),
    D.topAt_eq T J ν hJ J' ν' hJ' a a' hY
      (D.worldCircle_pieceLoop (withActive L' T) J' ν' hJ' a' hY j.succ l)]
  exact (ArcDiagram.map_rel_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inl
    ⟨j.succ, Sum.inr (Sum.inl (Sum.inl l)), Sum.inr (Sum.inr (Sum.inl l)),
      (T j).rel_cubeCob_free (ha j) l, rfl, rfl⟩))

/-- The glued surface joins the two circles through a dart outside the hole `0`. -/
theorem actCob_rel_dart (j : Fin d) (c : Fin (T j).numCrossings) (p : Fin 4) :
    (D.actCob T J ν hJ J' ν' hJ' a a' C₀).rel.r
      (D.botAt T J ν hJ J' ν' hJ' a a' hX (Sum.inl ((D.composite (withActive L T) J ν hJ).dartSlot
        (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive L T i).numCrossings)) p)))
      (D.topAt T J ν hJ J' ν' hJ' a a' hY
        (Sum.inl ((D.composite (withActive L' T) J' ν' hJ').dartSlot
          (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive L' T i).numCrossings)) p))) := by
  rcases (T j).rel_cubeCob_dart (ha j) c p with ⟨δ, δ', hδ, hδ', hr⟩ | ⟨q, hq, hq'⟩
  · erw [D.botAt_eq T J ν hJ J' ν' hJ' a a' hX
        (D.worldCircle_inner (withActive L T) J ν hJ a hX j.succ c p δ hδ),
      D.topAt_eq T J ν hJ J' ν' hJ' a a' hY
        (D.worldCircle_inner (withActive L' T) J' ν' hJ' a' hY j.succ c p δ' hδ')]
    exact (ArcDiagram.map_rel_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inl
      ⟨j.succ, _, _, hr, rfl, rfl⟩))
  · have h := D.closedCircleOf_dartSlot_of_boundary (withActive L T) J ν hJ a hX j.succ c p q hq
    have h' := D.closedCircleOf_dartSlot_of_boundary (withActive L' T) J' ν' hJ' a' hY j.succ c p q
      hq'
    unfold botAt topAt
    erw [h, h']
    exact D.actCob_rel_curve T J ν hJ J' ν' hJ' a a' C₀ hX hY (Sum.inr ⟨j.succ, q⟩)

omit ha

/-- The circle of a port of the glued cobordism. -/
noncomputable def actAtom :
    Port (D.toPlanarArcCode.toArcDiagram.smoothing fun j =>
        (withActive L T j).smoothing (pieceState (withActive L T) a j))
      (D.toPlanarArcCode.toArcDiagram.smoothing fun j =>
        (withActive L' T j).smoothing (pieceState (withActive L' T) a' j)) →
      Canon.BarNatan.Atom
        (stateSmoothing hX ((D.composite (withActive L T) J ν hJ).stateSet a))
        (stateSmoothing hY ((D.composite (withActive L' T) J' ν' hJ').stateSet a'))
  | Sum.inl q => q.elim0
  | Sum.inr (Sum.inl l) => Sum.inl (D.worldCircle (withActive L T) J ν hJ a hX l)
  | Sum.inr (Sum.inr l) => Sum.inr (Sum.inl (D.worldCircle (withActive L' T) J' ν' hJ' a' hY l))

/-- The circles that the links `P` between marked points join. -/
abbrev CircleLink (P : MarkedPoint (D.composite (withActive L T) J ν
    hJ).linkCode.toUnorientedDiagram →
      MarkedPoint (D.composite (withActive L' T) J' ν' hJ').linkCode.toUnorientedDiagram → Prop) :
    Canon.BarNatan.Atom
        (stateSmoothing hX ((D.composite (withActive L T) J ν hJ).stateSet a))
        (stateSmoothing hY ((D.composite (withActive L' T) J' ν' hJ').stateSet a')) →
      Canon.BarNatan.Atom
        (stateSmoothing hX ((D.composite (withActive L T) J ν hJ).stateSet a))
        (stateSmoothing hY ((D.composite (withActive L' T) J' ν' hJ').stateSet a')) → Prop :=
  Relation.EqvGen (LinkStep fun C C' => ∃ p q, P p q ∧
    closedCircleOf hX ((D.composite (withActive L T) J ν hJ).stateSet a) p = C ∧
    closedCircleOf hY ((D.composite (withActive L' T) J' ν' hJ').stateSet a') q = C')

include ha in
theorem actCob_closed (hc : C₀.closed = 0) : (D.actCob T J ν hJ J' ν' hJ' a a' C₀).closed = 0 := by
  show (∑ j, (D.actPieces T J ν hJ J' ν' hJ' a a' C₀ j).closed) = 0
  exact Finset.sum_eq_zero fun j _ => Fin.cases (motive := fun j =>
    (D.actPieces T J ν hJ J' ν' hJ' a a' C₀ j).closed = 0) hc
    (fun j => (T j).closed_cubeCob_of_eq (ha j)) j

include ha in
theorem actCob_degree : (D.actCob T J ν hJ J' ν' hJ' a a' C₀).degree = C₀.degree := by
  refine (ArcDiagram.degree_map _ D.toPlanarArcCode.isRegions.1 _).trans ?_
  refine (Fin.sum_univ_succ _).trans ((congrArg _ (Finset.sum_eq_zero fun j _ => ?_)).trans
    (add_zero _))
  exact (T j).degree_cubeCob_of_eq (ha j)

include ha in
/-- A loop of the glued surface is alone on its component only in the hole, over such a loop. -/
theorem exists_rel_actCob_ne
    (S : Finset ((L.smoothing (pieceState (withActive L T) a 0)).Loop ⊕
      (L'.smoothing (pieceState (withActive L' T) a' 0)).Loop))
    (hS : ∀ l, l ∉ S → ∃ y, y ≠ Sum.inr l ∧ C₀.rel.r (Sum.inr l) y)
    (x : Port _ _) (hx : ∀ l ∈ S, x ≠ D.toPlanarArcCode.toArcDiagram.holeLoop
      (O := fun j => (withActive L T j).smoothing (pieceState (withActive L T) a j))
      (O' := fun j => (withActive L' T j).smoothing (pieceState (withActive L' T) a' j)) 0
      (Sum.inr l)) :
    ∃ y, y ≠ x ∧ (D.actCob T J ν hJ J' ν' hJ' a a' C₀).rel.r x y := by
  have hlift : ∀ j l, (∃ y, y ≠ Sum.inr l ∧
      (D.actPieces T J ν hJ J' ν' hJ' a a' C₀ j).rel.r (Sum.inr l) y) →
      ∃ y, y ≠ D.toPlanarArcCode.toArcDiagram.holeLoop j (Sum.inr l) ∧
        (D.actCob T J ν hJ J' ν' hJ' a a' C₀).rel.r (D.toPlanarArcCode.toArcDiagram.holeLoop j
            (Sum.inr l)) y := by
    rintro j l ⟨y, hy, hr⟩
    exact ⟨D.toPlanarArcCode.toArcDiagram.holeLoop j y,
      ArcDiagram.holeLoop_ne _ j hy,
      (ArcDiagram.map_rel_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inl ⟨j, _, y, hr, rfl, rfl⟩))⟩
  rcases x with q | (l | ⟨j, l⟩ | γ) | (l | ⟨j, l⟩ | γ)
  · exact q.elim0
  · exact ⟨Sum.inr (Sum.inr (Sum.inl l)), by simp,
      (ArcDiagram.map_rel_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inr (.inl ⟨l, rfl, rfl⟩)))⟩
  · cases j using Fin.cases with
    | zero => exact hlift 0 (Sum.inl l) (hS _ fun h => hx _ h rfl)
    | succ j => exact hlift j.succ (Sum.inl l) ((T j).exists_rel_cubeCob_ne (ha j) _)
  · obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
    refine ⟨D.toPlanarArcCode.toArcDiagram.topCurve z, by simp [ArcDiagram.topCurve],
      (ArcDiagram.map_rel_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inr (.inr ⟨z, ?_, rfl⟩)))⟩
    rw [ArcDiagram.botCurve, D.toPlanarArcCode.toArcDiagram.curveLoop_eq hz]
  · exact ⟨Sum.inr (Sum.inl (Sum.inl l)), by simp,
      (D.actCob T J ν hJ J' ν' hJ' a a' C₀).rel.symm ((ArcDiagram.map_rel_iff_eqvGen _ _ _ _).2
        (.rel _ _ (.inr (.inl ⟨l, rfl, rfl⟩))))⟩
  · cases j using Fin.cases with
    | zero => exact hlift 0 (Sum.inr l) (hS _ fun h => hx _ h rfl)
    | succ j => exact hlift j.succ (Sum.inr l) ((T j).exists_rel_cubeCob_ne (ha j) _)
  · obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
    refine ⟨D.toPlanarArcCode.toArcDiagram.botCurve z, by simp [ArcDiagram.botCurve],
      (D.actCob T J ν hJ J' ν' hJ' a a' C₀).rel.symm
        ((ArcDiagram.map_rel_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inr (.inr ⟨z, rfl, ?_⟩))))⟩
    rw [ArcDiagram.topCurve, D.toPlanarArcCode.toArcDiagram.curveLoop_eq hz]

include ha in
/-- The glued surface has no handles when `C₀` leaves no room for them. -/
theorem actCob_genus
    (hc : C₀.closed = 0)
    (S : Finset ((L.smoothing (pieceState (withActive L T) a 0)).Loop ⊕
      (L'.smoothing (pieceState (withActive L' T) a' 0)).Loop))
    (hS : ∀ l, l ∉ S → ∃ y, y ≠ Sum.inr l ∧ C₀.rel.r (Sum.inr l) y)
    (hd : (S.card : ℤ) ≤ C₀.degree + 1)
    (x : Port _ _) : (D.actCob T J ν hJ J' ν' hJ' a a' C₀).genus x = 0 := by
  classical
  let ι₀ : (L.smoothing (pieceState (withActive L T) a 0)).Loop ⊕
      (L'.smoothing (pieceState (withActive L' T) a' 0)).Loop → _ :=
    fun l => D.toPlanarArcCode.toArcDiagram.holeLoop
      (O := fun j => (withActive L T j).smoothing (pieceState (withActive L T) a j))
      (O' := fun j => (withActive L' T j).smoothing (pieceState (withActive L' T) a' j)) 0
      (Sum.inr l)
  refine Cobordism.genus_eq_zero_of_card_le (D.actCob_closed T J ν hJ J' ν' hJ' a a' C₀ ha hc)
    (S.image ι₀) (fun x hx => D.exists_rel_actCob_ne T J ν hJ J' ν' hJ' a a' C₀ ha S hS x
      fun l hl e => hx (Finset.mem_image.2 ⟨l, hl, e.symm⟩)) ?_ x
  have h0 := D.actCob_degree T J ν hJ J' ν' hJ' a a' C₀ ha
  have := Finset.card_image_le (s := S) (f := ι₀)
  omega

include ha in
/-- What the glued surface joins is joined by the links. -/
theorem circleLink_of_rel
    (P : MarkedPoint (D.composite (withActive L T) J ν hJ).linkCode.toUnorientedDiagram →
      MarkedPoint (D.composite (withActive L' T) J' ν' hJ').linkCode.toUnorientedDiagram → Prop)
    (hcurve : ∀ z, D.CircleLink T J ν hJ J' ν' hJ' a a' hX hY P
      (Sum.inl (closedCircleOf hX _ (D.placePoint (withActive L T) J ν hJ (Sum.inl z))))
      (Sum.inr (Sum.inl (closedCircleOf hY _
        (D.placePoint (withActive L' T) J' ν' hJ' (Sum.inl z))))))
    (harc : ∀ l, D.CircleLink T J ν hJ J' ν' hJ' a a' hX hY P
      (Sum.inl (closedCircleOf hX _ (Sum.inr (D.arcLoopNumber (withActive L T) J ν hJ l))))
      (Sum.inr (Sum.inl (closedCircleOf hY _
        (Sum.inr (D.arcLoopNumber (withActive L' T) J' ν' hJ' l))))))
    (hpiece : ∀ (j : Fin d) (l : Fin (T j).arcs.loops),
      D.CircleLink T J ν hJ J' ν' hJ' a a' hX hY P
      (Sum.inl (closedCircleOf hX _
        (Sum.inr (D.pieceLoopNumber (withActive L T) J ν hJ j.succ l))))
      (Sum.inr (Sum.inl (closedCircleOf hY _
        (Sum.inr (D.pieceLoopNumber (withActive L' T) J' ν' hJ' j.succ l))))))
    (hdart : ∀ (j : Fin d) (c : Fin (T j).numCrossings) (p : Fin 4),
      D.CircleLink T J ν hJ J' ν' hJ' a a' hX hY P
      (Sum.inl (closedCircleOf hX _ (Sum.inl ((D.composite (withActive L T) J ν hJ).dartSlot
        (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive L T i).numCrossings)) p))))
      (Sum.inr (Sum.inl (closedCircleOf hY _
        (Sum.inl ((D.composite (withActive L' T) J' ν' hJ').dartSlot
          (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive L' T i).numCrossings)) p))))))
    (hlocal : ∀ x y, C₀.rel.r x y → D.CircleLink T J ν hJ J' ν' hJ' a a' hX hY P
      (D.actAtom T J ν hJ J' ν' hJ' a a' hX hY (D.toPlanarArcCode.toArcDiagram.holeLoop 0 x))
      (D.actAtom T J ν hJ J' ν' hJ' a a' hX hY (D.toPlanarArcCode.toArcDiagram.holeLoop 0 y)))
    (x y : Port _ _) (hxy : (D.actCob T J ν hJ J' ν' hJ' a a' C₀).rel.r x y) :
    D.CircleLink T J ν hJ J' ν' hJ' a a' hX hY P (D.actAtom T J ν hJ J' ν' hJ' a a' hX hY x)
        (D.actAtom T J ν hJ J' ν' hJ' a a' hX hY y) := by
  have h := (ArcDiagram.map_rel_iff_eqvGen _ _ _ _).1 hxy
  clear hxy
  induction h with
  | rel x y h =>
    rcases h with ⟨j, p, p', hr, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨z, rfl, rfl⟩
    · revert p p'
      cases j using Fin.cases with
      | zero => exact hlocal
      | succ j =>
        intro p p' hr
        refine Quotient.exact ((T j).eq_of_rel_cubeCob (ha j) (fun u => Quotient.mk
          (Relation.EqvGen.setoid (LinkStep fun C C' => ∃ p q, P p q ∧
            closedCircleOf hX ((D.composite (withActive L T) J ν hJ).stateSet a) p = C ∧
            closedCircleOf hY ((D.composite (withActive L' T) J' ν' hJ').stateSet a') q = C'))
          (D.actAtom T J ν hJ J' ν' hJ' a a' hX hY
            (D.toPlanarArcCode.toArcDiagram.holeLoop j.succ u))) (fun q => ?_) (fun l => ?_)
          (fun c p δ δ' hδ hδ' => ?_) hr)
        · refine congrArg (fun u => Quotient.mk _ (D.actAtom T J ν hJ J' ν' hJ' a a' hX hY u))
            (congrArg (fun γ => Sum.inr (Sum.inl (Sum.inr (Sum.inr γ))))
              (Subtype.ext (Quotient.sound ?_)))
          refine (curveSetoid_iff_eqvGen _ _ _ _).2 (.trans _ (Sum.inr ⟨j.succ, Sum.inl q⟩) _
            (.rel _ _ (.inr rfl)) ?_)
          exact .trans _ (Sum.inr ⟨j.succ,
            Sum.inl (((T j).smoothing (pieceState (withActive L T) a j.succ)).pair q)⟩) _
            (.rel _ _ (.inl rfl)) (.rel _ _ (.inr rfl))
        · refine Quotient.sound ?_
          show D.CircleLink T J ν hJ J' ν' hJ' a a' hX hY P (Sum.inl _) (Sum.inr (Sum.inl _))
          erw [D.worldCircle_pieceLoop (withActive L T) J ν hJ a hX j.succ l,
            D.worldCircle_pieceLoop (withActive L' T) J' ν' hJ' a' hY j.succ l]
          exact hpiece j l
        · refine Quotient.sound ?_
          show D.CircleLink T J ν hJ J' ν' hJ' a a' hX hY P (Sum.inl _) (Sum.inr (Sum.inl _))
          erw [D.worldCircle_inner (withActive L T) J ν hJ a hX j.succ c p δ hδ,
            D.worldCircle_inner (withActive L' T) J' ν' hJ' a' hY j.succ c p δ' hδ']
          exact hdart j c p
    · show D.CircleLink T J ν hJ J' ν' hJ' a a' hX hY P (Sum.inl _) (Sum.inr (Sum.inl _))
      rw [D.worldCircle_arcLoop (withActive L T) J ν hJ a hX l,
        D.worldCircle_arcLoop (withActive L' T) J' ν' hJ' a' hY l]
      exact harc l
    · rcases z with z | ⟨i, q | y⟩
      · show D.CircleLink T J ν hJ J' ν' hJ' a a' hX hY P (Sum.inl _) (Sum.inr (Sum.inl _))
        erw [D.worldCircle_curve (withActive L T) J ν hJ a hX z,
          D.worldCircle_curve (withActive L' T) J' ν' hJ' a' hY z]
        exact hcurve z
      · have hflip : ∀ O : ∀ i, Smoothing (withActiveString s₀ ss i).length,
            D.toPlanarArcCode.toArcDiagram.curveLoop O (Sum.inr ⟨i, Sum.inl q⟩) =
              D.toPlanarArcCode.toArcDiagram.curveLoop O (Sum.inl (Sum.inr ⟨i, q⟩)) :=
          fun O => Subtype.ext (Quotient.sound
            ((curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inr rfl))))
        show D.CircleLink T J ν hJ J' ν' hJ' a a' hX hY P (Sum.inl _) (Sum.inr (Sum.inl _))
        erw [hflip, hflip, D.worldCircle_curve (withActive L T) J ν hJ a hX,
          D.worldCircle_curve (withActive L' T) J' ν' hJ' a' hY]
        exact hcurve _
      · exact y.1.elim0
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

theorem actAtom_injective : Function.Injective (D.actAtom T J ν hJ J' ν' hJ' a a' hX hY) := by
  rintro (q | l | l) (q' | l₁ | l₁) h <;> first | exact Fin.elim0 q | exact Fin.elim0 q' | skip
  · exact congrArg (fun l => Sum.inr (Sum.inl l))
      ((D.worldIso (withActive L T) J ν hJ a).loop.symm.injective
        (((D.composite (withActive L T) J ν hJ).loopCircleEquiv hX a).injective
          (Sum.inl_injective h)))
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · exact congrArg (fun l => Sum.inr (Sum.inr l))
      ((D.worldIso (withActive L' T) J' ν' hJ' a').loop.symm.injective
        (((D.composite (withActive L' T) J' ν' hJ').loopCircleEquiv hY a').injective
          (Sum.inl_injective (Sum.inr_injective h))))

theorem actAtom_surjective : Function.Surjective (D.actAtom T J ν hJ J' ν' hJ' a a' hX hY) := by
  rintro (c | c | q)
  · obtain ⟨l, rfl⟩ := (((D.worldIso (withActive L T) J ν hJ a).loop.symm).trans
      ((D.composite (withActive L T) J ν hJ).loopCircleEquiv hX a)).surjective c
    exact ⟨Sum.inr (Sum.inl l), rfl⟩
  · obtain ⟨l, rfl⟩ := (((D.worldIso (withActive L' T) J' ν' hJ' a').loop.symm).trans
      ((D.composite (withActive L' T) J' ν' hJ').loopCircleEquiv hY a')).surjective c
    exact ⟨Sum.inr (Sum.inr l), rfl⟩
  · exact isEmptyElim q

/-- What the links join is joined by the glued surface. -/
theorem rel_of_circleLink
    (P : MarkedPoint (D.composite (withActive L T) J ν hJ).linkCode.toUnorientedDiagram →
      MarkedPoint (D.composite (withActive L' T) J' ν' hJ').linkCode.toUnorientedDiagram → Prop)
    (hback : ∀ p q, P p q → (D.actCob T J ν hJ J' ν' hJ' a a' C₀).rel.r
      (D.botAt T J ν hJ J' ν' hJ' a a' hX p) (D.topAt T J ν hJ J' ν' hJ' a a' hY q))
    (x y : Port _ _) (hxy : D.CircleLink T J ν hJ J' ν' hJ' a a' hX hY P (D.actAtom T J ν hJ J' ν'
        hJ' a a' hX hY x) (D.actAtom T J ν hJ J' ν' hJ' a a' hX hY y)) :
    (D.actCob T J ν hJ J' ν' hJ' a a' C₀).rel.r x y := by
  have hinj := D.actAtom_injective T J ν hJ J' ν' hJ' a a' hX hY
  suffices ∀ u v, D.CircleLink T J ν hJ J' ν' hJ' a a' hX hY P u v →
      ∀ x y, D.actAtom T J ν hJ J' ν' hJ' a a' hX hY x = u → D.actAtom T J ν hJ J' ν' hJ' a a' hX
          hY y = v → (D.actCob T J ν hJ J' ν' hJ' a a' C₀).rel.r x y from this _ _ hxy x y rfl rfl
  intro u v huv
  induction huv with
  | rel u v huv =>
    obtain ⟨_, _, rfl, rfl, p, q, hpq, rfl, rfl⟩ := huv
    intro x y hx hy
    have hb : D.actAtom T J ν hJ J' ν' hJ' a a' hX hY (D.botAt T J ν hJ J' ν' hJ' a a' hX p) =
        Sum.inl (closedCircleOf hX _ p) := by
      show Sum.inl (((D.composite (withActive L T) J ν hJ).loopCircleEquiv hX a)
        ((D.worldIso (withActive L T) J ν hJ a).loop.symm
          ((D.worldIso (withActive L T) J ν hJ a).loop _))) = _
      rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    have ht : D.actAtom T J ν hJ J' ν' hJ' a a' hX hY (D.topAt T J ν hJ J' ν' hJ' a a' hY q) =
        Sum.inr (Sum.inl (closedCircleOf hY _ q)) := by
      show Sum.inr (Sum.inl (((D.composite (withActive L' T) J' ν' hJ').loopCircleEquiv hY a')
        ((D.worldIso (withActive L' T) J' ν' hJ' a').loop.symm
          ((D.worldIso (withActive L' T) J' ν' hJ' a').loop _)))) = _
      rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    rw [hinj (hx.trans hb.symm), hinj (hy.trans ht.symm)]
    exact hback p q hpq
  | refl u => intro x y hx hy; rw [hinj (hx.trans hy.symm)]
  | symm u v _ ih => exact fun x y hx hy => (D.actCob T J ν hJ J' ν' hJ' a a' C₀).rel.symm (ih y x
      hy hx)
  | trans u v w _ _ ih ih' =>
    intro x z hx hz
    obtain ⟨y, hy⟩ := D.actAtom_surjective T J ν hJ J' ν' hJ' a a' hX hY v
    exact (D.actCob T J ν hJ J' ν' hJ' a a' C₀).rel.trans (ih x y hx hy) (ih' y z hy hz)

include ha in
/-- The entry with `C₀` in the hole `0` is the glued cobordism, read on the codes. -/
theorem codeEntry_actCob_transport :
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
          (Cob3l.homMk C₀)
          (fun j => cubeDelta (fun u => Cob3l.of ((T j).smoothing u))
            (pieceState (withActive L T) a j.succ)
            (pieceState (withActive L' T) a' j.succ))) ≫
      Cob3l.homMk (Cobordism.ofRel
        (Function.swap (D.SameCurve (withActive L' T) J' ν' hJ' a')))) =
      codeEntry hX hY (Cob3l.homMk ((D.actCob T J ν hJ J' ν' hJ' a a' C₀).transport
        (D.worldIso (withActive L T) J ν hJ a).symm
        (D.worldIso (withActive L' T) J' ν' hJ' a').symm)) := by
  classical
  have hfam : (Fin.cases
      (motive := fun j =>
        Cob3l.of ((withActive L T j).smoothing (pieceState (withActive L T) a j)) ⟶
          Cob3l.of ((withActive L' T j).smoothing (pieceState (withActive L' T) a' j)))
      (Cob3l.homMk C₀)
      (fun j => cubeDelta (fun u => Cob3l.of ((T j).smoothing u))
        (pieceState (withActive L T) a j.succ) (pieceState (withActive L' T) a' j.succ))) =
      fun j => Cob3l.homMk (D.actPieces T J ν hJ J' ν' hJ' a a' C₀ j) := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact (T j).cubeDelta_eq_homMk (ha j)
  rw [hfam]
  refine (congrArg
    (fun x => codeEntry hX hY (Cob3l.homMk (Cobordism.ofRel
      (D.SameCurve (withActive L T) J ν hJ a)) ≫ x ≫ Cob3l.homMk (Cobordism.ofRel
        (Function.swap (D.SameCurve (withActive L' T) J' ν' hJ' a')))))
    (D.toPlanarArcCode.toArcDiagram.coblOp_map D.toPlanarArcCode.isRegions.1
      (D.actPieces T J ν hJ J' ν' hJ' a a' C₀))).trans ?_
  rw [D.ofRel_sameCurve (withActive L T) J ν hJ a,
    show Cobordism.ofRel (Function.swap (D.SameCurve (withActive L' T) J' ν' hJ' a')) =
      Cobordism.ofIso (D.worldIso (withActive L' T) J' ν' hJ' a').symm from
      Cobordism.ofRel_flip_eq_ofIso_symm _ fun l l' =>
        (Smoothing.Iso.ofRel_loop_eq_iff _ _ _ l l').symm]
  set e := D.worldIso (withActive L T) J ν hJ a with he
  set e' := D.worldIso (withActive L' T) J' ν' hJ' a' with he'
  set C := D.toPlanarArcCode.toArcDiagram.map (D.actPieces T J ν hJ J' ν' hJ' a a' C₀) with hC
  have hcomp : Cob3l.homMk (Cobordism.ofIso e) ≫ Cob3l.homMk C ≫
      Cob3l.homMk (Cobordism.ofIso e'.symm) = Cob3l.homMk (C.transport e.symm e'.symm) := by
    rw [← Category.assoc, Cob3l.homMk_comp, Cobordism.ofIso_comp_eq_comp_ofIso e e'
      (C.transport e.symm e'.symm) C (by
        rw [Cobordism.transport_transport, Smoothing.Iso.symm_trans, Smoothing.Iso.symm_trans,
          Cobordism.transport_refl]),
      ← Cob3l.homMk_comp, Category.assoc, Cob3l.homMk_comp, Cobordism.ofIso_comp_ofIso_symm,
      Cob3l.homMk_id, Category.comp_id]
  rw [hcomp]
  rfl

include ha in
/-- The entry with `C₀` in the hole `0` is the surface of the links `P`. -/
theorem codeEntry_actCob
    (P : MarkedPoint (D.composite (withActive L T) J ν hJ).linkCode.toUnorientedDiagram →
      MarkedPoint (D.composite (withActive L' T) J' ν' hJ').linkCode.toUnorientedDiagram → Prop)
    (hc : C₀.closed = 0)
    (S : Finset ((L.smoothing (pieceState (withActive L T) a 0)).Loop ⊕
      (L'.smoothing (pieceState (withActive L' T) a' 0)).Loop))
    (hS : ∀ l, l ∉ S → ∃ y, y ≠ Sum.inr l ∧ C₀.rel.r (Sum.inr l) y)
    (hd : (S.card : ℤ) ≤ C₀.degree + 1)
    (hcurve : ∀ z, D.CircleLink T J ν hJ J' ν' hJ' a a' hX hY P
      (Sum.inl (closedCircleOf hX _ (D.placePoint (withActive L T) J ν hJ (Sum.inl z))))
      (Sum.inr (Sum.inl (closedCircleOf hY _
        (D.placePoint (withActive L' T) J' ν' hJ' (Sum.inl z))))))
    (harc : ∀ l, D.CircleLink T J ν hJ J' ν' hJ' a a' hX hY P
      (Sum.inl (closedCircleOf hX _ (Sum.inr (D.arcLoopNumber (withActive L T) J ν hJ l))))
      (Sum.inr (Sum.inl (closedCircleOf hY _
        (Sum.inr (D.arcLoopNumber (withActive L' T) J' ν' hJ' l))))))
    (hpiece : ∀ (j : Fin d) (l : Fin (T j).arcs.loops),
      D.CircleLink T J ν hJ J' ν' hJ' a a' hX hY P
      (Sum.inl (closedCircleOf hX _
        (Sum.inr (D.pieceLoopNumber (withActive L T) J ν hJ j.succ l))))
      (Sum.inr (Sum.inl (closedCircleOf hY _
        (Sum.inr (D.pieceLoopNumber (withActive L' T) J' ν' hJ' j.succ l))))))
    (hdart : ∀ (j : Fin d) (c : Fin (T j).numCrossings) (p : Fin 4),
      D.CircleLink T J ν hJ J' ν' hJ' a a' hX hY P
      (Sum.inl (closedCircleOf hX _ (Sum.inl ((D.composite (withActive L T) J ν hJ).dartSlot
        (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive L T i).numCrossings)) p))))
      (Sum.inr (Sum.inl (closedCircleOf hY _
        (Sum.inl ((D.composite (withActive L' T) J' ν' hJ').dartSlot
          (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive L' T i).numCrossings)) p))))))
    (hlocal : ∀ x y, C₀.rel.r x y → D.CircleLink T J ν hJ J' ν' hJ' a a' hX hY P
      (D.actAtom T J ν hJ J' ν' hJ' a a' hX hY (D.toPlanarArcCode.toArcDiagram.holeLoop 0 x))
      (D.actAtom T J ν hJ J' ν' hJ' a a' hX hY (D.toPlanarArcCode.toArcDiagram.holeLoop 0 y)))
    (hback : ∀ p q, P p q → (D.actCob T J ν hJ J' ν' hJ' a a' C₀).rel.r
      (D.botAt T J ν hJ J' ν' hJ' a a' hX p) (D.topAt T J ν hJ J' ν' hJ' a a' hY q)) :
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
          (Cob3l.homMk C₀)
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
  rw [D.codeEntry_actCob_transport T J ν hJ J' ν' hJ' a a' C₀ hX hY ha]
  set e := D.worldIso (withActive L T) J ν hJ a with he
  set e' := D.worldIso (withActive L' T) J' ν' hJ' a' with he'
  refine (OrientedTangleDiagram.codeEntry_homMk hX hY _ (Canon.BarNatan.Cobordism.spanned
    (fun C C' => ∃ p q, P p q ∧
      closedCircleOf hX ((D.composite (withActive L T) J ν hJ).stateSet a) p = C ∧
      closedCircleOf hY ((D.composite (withActive L' T) J' ν' hJ').stateSet a') q = C') fun _ => 0)
    (Canon.BarNatan.Cobordism.isUndotted_spanned _ _)
    (spanned_components_eq _ (D.actCob_closed T J ν hJ J' ν' hJ' a a' C₀ ha hc)
      (fun x y => ?_)
      fun x => (D.actCob_genus T J ν hJ J' ν' hJ' a a' C₀ ha hc S hS hd _).trans
        (Finset.sum_eq_zero fun _ _ => rfl).symm)).trans ?_
  · have hatom : ∀ x, portTo ((D.composite (withActive L T) J ν hJ).loopCircleEquiv hX a)
        ((D.composite (withActive L' T) J' ν' hJ').loopCircleEquiv hY a') x =
        D.actAtom T J ν hJ J' ν' hJ' a a' hX hY ((portEquiv e.symm e'.symm).symm x) := by
      rintro (q | l | l)
      · exact q.elim0
      · exact congrArg (fun l => Sum.inl
          ((D.composite (withActive L T) J ν hJ).loopCircleEquiv hX a l))
          (e.loop.symm_apply_apply l).symm
      · exact congrArg (fun l => Sum.inr (Sum.inl
          ((D.composite (withActive L' T) J' ν' hJ').loopCircleEquiv hY a' l)))
          (e'.loop.symm_apply_apply l).symm
    rw [hatom, hatom]
    exact ⟨D.circleLink_of_rel T J ν hJ J' ν' hJ' a a' C₀ hX hY ha P hcurve harc hpiece hdart
        hlocal _ _,
      D.rel_of_circleLink T J ν hJ J' ν' hJ' a a' C₀ hX hY P hback _ _⟩
  refine Eq.symm (Canon.LinkHomology.pointSurface_eq_ofCobordism ℤ hX hY _ _ ?_)
  refine congrArg (fun h => (Canon.BarNatan.Cobordism.spanned _ h).components) ?_
  funext u
  rcases u with u | u | u <;> rfl

end BarNatan.OrientedPlanarArcCode
