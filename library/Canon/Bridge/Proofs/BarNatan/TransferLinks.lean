/-
Links between composites whose diagrams in one hole have the same arcs up to renaming darts.
-/
import Canon.Bridge.Proofs.BarNatan.HoleKinds
import Canon.Bridge.Proofs.BarNatan.CompositeColour

/-!
# Links along a renaming of darts

When the darts of the diagram in the hole `0` are renamed, the marked points outside the hole keep
their places.  A map of the marked points that follows some map of the darts of the hole therefore
links counterparts, as soon as in the hole it sends each dart to one on the arc to the same end.

## Main definitions and results

* `BarNatan.OrientedPlanarArcCode.actPoint`: the map of marked points;
* `BarNatan.OrientedPlanarArcCode.linksKinds_actPoint`: its graph links counterparts;
* `BarNatan.OrientedPlanarArcCode.linksKinds_through`: links through a third state.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace BarNatan.OrientedPlanarArcCode

open CategoryTheory ArcDiagram
open OrientedTangleDiagram (toPD toOrientation slotDart_dartSlot)
open Canon.LinkHomology (MarkedPoint)
open Canon.UnorientedVirtualTangleDiagram (closedCircleOf)

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (φ : L.DartTransfer L')
  (f : (Σ _ : Fin L.numCrossings, Fin 4) → (Σ _ : Fin L'.numCrossings, Fin 4))
  (T : ∀ j, OrientedTangleDiagram (ss j))

/-- A map of the darts of the hole `0`, kept in the other holes. -/
def pieceDart : ∀ i, (Σ _ : Fin (withActive L T i).numCrossings, Fin 4) →
    (Σ _ : Fin (withActive L' T i).numCrossings, Fin 4) :=
  Fin.cases f fun _ => id

variable {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- The map of marked points that follows `f` in the hole and keeps the rest. -/
def actPoint :
    MarkedPoint (D.composite (withActive L T) J ν hJ).linkCode.toUnorientedDiagram →
      MarkedPoint (D.composite (withActive L' T) J' ν' hJ').linkCode.toUnorientedDiagram :=
  Sum.map
    (fun y =>
      let z := (toPD (D.composite (withActive L T) J ν hJ)).slotDart
        (toOrientation (D.composite (withActive L T) J ν hJ)) y
      let w : Σ i, Fin (withActive L T i).numCrossings := finSigmaFinEquiv.symm z.1
      let u := pieceDart f T w.1 ⟨w.2, z.2⟩
      (D.composite (withActive L' T) J' ν' hJ').dartSlot
        (finSigmaFinEquiv (⟨w.1, u.1⟩ : Σ i, Fin (withActive L' T i).numCrossings)) u.2)
    (loopTransfer D φ T (J := J) (hJ := hJ) (J' := J') (hJ' := hJ') (ν := ν) (ν' := ν'))

theorem loopKind_loopTransfer (n : Fin (D.composite (withActive L T) J ν hJ).arcs.loops) :
    D.loopKind _ ν'
        (loopTransfer D φ T (J := J) (hJ := hJ) (J' := J') (hJ' := hJ') (ν := ν) (ν' := ν') n) =
      Equiv.sumCongr (Equiv.sumCongr (Equiv.refl _)
        (Equiv.sigmaCongrRight (pieceLoopTransfer φ T))) (seamLoopTransfer D φ T)
        (D.loopKind _ ν n) :=
  (D.loopKind _ ν').apply_symm_apply _

theorem actPoint_dartSlot (i : Fin (d + 1)) (c : Fin (withActive L T i).numCrossings) (p : Fin 4) :
    D.actPoint φ f T J ν hJ J' ν' hJ'
        (Sum.inl ((D.composite (withActive L T) J ν hJ).dartSlot (finSigmaFinEquiv ⟨i, c⟩) p)) =
      Sum.inl ((D.composite (withActive L' T) J' ν' hJ').dartSlot
        (finSigmaFinEquiv (⟨i, (pieceDart f T i ⟨c, p⟩).1⟩ :
          Σ i, Fin (withActive L' T i).numCrossings)) (pieceDart f T i ⟨c, p⟩).2) := by
  refine congrArg Sum.inl ?_
  simp only
  rw [slotDart_dartSlot]
  have key : ∀ w : Σ i, Fin (withActive L T i).numCrossings, w = ⟨i, c⟩ →
      (D.composite (withActive L' T) J' ν' hJ').dartSlot
          (finSigmaFinEquiv (⟨w.1, (pieceDart f T w.1 ⟨w.2, p⟩).1⟩ :
            Σ i, Fin (withActive L' T i).numCrossings)) (pieceDart f T w.1 ⟨w.2, p⟩).2 =
        (D.composite (withActive L' T) J' ν' hJ').dartSlot
          (finSigmaFinEquiv (⟨i, (pieceDart f T i ⟨c, p⟩).1⟩ :
            Σ i, Fin (withActive L' T i).numCrossings)) (pieceDart f T i ⟨c, p⟩).2 := by
    rintro _ rfl
    rfl
  exact key _ (finSigmaFinEquiv.symm_apply_apply _)

/-- At a dart of the hole. -/
theorem actPoint_holePoint (x : Σ _ : Fin L.numCrossings, Fin 4) :
    D.actPoint φ f T J ν hJ J' ν' hJ' (D.holePoint T J ν hJ x) =
      D.holePoint T J' ν' hJ' (f x) :=
  D.actPoint_dartSlot φ f T J ν hJ J' ν' hJ' 0 x.1 x.2

theorem actPoint_arc (l : Fin D.toPlanarArcCode.toArcDiagram.loops) :
    D.actPoint φ f T J ν hJ J' ν' hJ' (D.kindPoint T J ν hJ (.arc l)) =
      D.kindPoint T J' ν' hJ' (.arc l) := by
  refine congrArg Sum.inr ((D.loopKind _ ν').injective ?_)
  rw [D.loopKind_loopTransfer φ T J ν hJ J' ν' hJ',
    D.loopKind_arcLoopNumber, D.loopKind_arcLoopNumber]
  rfl

theorem actPoint_piece (j : Fin d) (l : Fin (T j).arcs.loops) :
    D.actPoint φ f T J ν hJ J' ν' hJ' (D.kindPoint T J ν hJ (.piece j l)) =
      D.kindPoint T J' ν' hJ' (.piece j l) := by
  refine congrArg Sum.inr ((D.loopKind _ ν').injective ?_)
  rw [D.loopKind_loopTransfer φ T J ν hJ J' ν' hJ',
    D.loopKind_pieceLoopNumber, D.loopKind_pieceLoopNumber]
  rfl

theorem actPoint_seam (γ : D.SeamLoop (withActive L T))
    {z : ArcEnd (Fin (d + 1)) (fun i => (withActiveString s₀ ss i).length) 0}
    (hz : Quotient.mk _ (Sum.inl z) = γ.1) :
    D.kindPoint T J ν hJ (.place z) = Sum.inr (D.seamNumber (withActive L T) J ν hJ γ) ∧
      D.actPoint φ f T J ν hJ J' ν' hJ' (D.kindPoint T J ν hJ (.place z)) =
        D.kindPoint T J' ν' hJ' (.place z) := by
  have hp := (D.placePoint_eq_seam_iff (withActive L T) J ν hJ (Sum.inl z) γ).2 hz
  refine ⟨hp, ?_⟩
  show D.actPoint φ f T J ν hJ J' ν' hJ' (D.placePoint (withActive L T) J ν hJ (Sum.inl z)) =
    D.placePoint (withActive L' T) J' ν' hJ' (Sum.inl z)
  rw [hp, (D.placePoint_eq_seam_iff (withActive L' T) J' ν' hJ' (Sum.inl z)
    (seamLoopTransfer D φ T γ)).2 ((mk_eq_seamLoopTransfer_iff D φ T γ z).2 hz)]
  refine congrArg Sum.inr ((D.loopKind _ ν').injective ?_)
  rw [D.loopKind_loopTransfer φ T J ν hJ J' ν' hJ', D.loopKind_seamNumber, D.loopKind_seamNumber]
  rfl

/-- A marked point is a dart of the hole or is named outside it as its image is. -/
theorem actPoint_cases (h0 : L.arcs.loops = 0)
    (p : MarkedPoint (D.composite (withActive L T) J ν hJ).linkCode.toUnorientedDiagram) :
    (∃ x, p = D.holePoint T J ν hJ x) ∨ ∃ k, p = D.kindPoint T J ν hJ k ∧
      D.actPoint φ f T J ν hJ J' ν' hJ' p = D.kindPoint T J' ν' hJ' k := by
  rcases p with y | n
  · obtain ⟨i, c, u, rfl⟩ := D.exists_dart_eq (withActive L T) J ν hJ y
    cases i using Fin.cases with
    | zero => exact .inl ⟨⟨c, u⟩, rfl⟩
    | succ j => exact .inr ⟨.dart j c u, rfl, D.actPoint_dartSlot φ f T J ν hJ J' ν' hJ' j.succ c u⟩
  · rcases D.exists_loop_cases (withActive L T) J ν hJ n with ⟨l, rfl⟩ | ⟨i, l, rfl⟩ | ⟨γ, rfl⟩
    · exact .inr ⟨.arc l, rfl, D.actPoint_arc φ f T J ν hJ J' ν' hJ' l⟩
    · cases i using Fin.cases with
      | zero => exact absurd l.2 (by show ¬(l : ℕ) < L.arcs.loops; omega)
      | succ j => exact .inr ⟨.piece j l, rfl, D.actPoint_piece φ f T J ν hJ J' ν' hJ' j l⟩
    · obtain ⟨z, hz⟩ := exists_mk_inl_eq_of_substLoop D.toPlanarArcCode.toArcDiagram _ γ
      obtain ⟨hp, hq⟩ := D.actPoint_seam φ f T J ν hJ J' ν' hJ' γ hz
      exact .inr ⟨.place z, hp.symm, hp ▸ hq⟩

include φ in
/-- Arcs of the composite go to arcs under the renaming. -/
theorem onCurve_seamTransfer {u v : Place (withActive L T)}
    (h : D.OnCurve (withActive L T) u v) :
    D.OnCurve (withActive L' T) (seamTransfer φ T u) (seamTransfer φ T v) := by
  refine (curveSetoid_iff_eqvGen _ _ _ _).2 ?_
  have h' := (curveSetoid_iff_eqvGen _ _ _ _).1 h
  clear h
  induction h' with
  | rel u v huv =>
    refine .rel _ _ ?_
    rcases huv with rfl | rfl
    · exact .inl (seamTransfer_substArc D φ T u)
    · exact .inr (seamTransfer_substSeam φ T u)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- An arc from a place of the arc diagram reaches the hole only at its ends. -/
theorem exists_pair_inl_of_onCurve
    {z : ArcEnd (Fin (d + 1)) (fun i => (withActiveString s₀ ss i).length) 0}
    {y : Σ _ : Fin L.numCrossings, Fin 4}
    (h : D.OnCurve (withActive L T) (Sum.inl z) (Sum.inr ⟨0, Sum.inr y⟩)) :
    ∃ q, L.arcs.pair (Sum.inr y) = Sum.inl q := by
  rcases hy : L.arcs.pair (Sum.inr y) with q | y'
  · exact ⟨q, rfl⟩
  let P : Place (withActive L T) → Prop := fun v =>
    v = Sum.inr ⟨0, Sum.inr y⟩ ∨ v = Sum.inr ⟨0, Sum.inr y'⟩
  have hy' : L.arcs.pair (Sum.inr y') = Sum.inr y := by rw [← hy, L.arcs.pair_pair]
  have hA : ∀ u, P u → P (substArc D.toPlanarArcCode.toArcDiagram
      (fun i => (withActive L T i).arcs) u) := by
    rintro u (rfl | rfl)
    · exact .inr (congrArg (fun w => (Sum.inr ⟨0, w⟩ : Place (withActive L T))) hy)
    · exact .inl (congrArg (fun w => (Sum.inr ⟨0, w⟩ : Place (withActive L T))) hy')
  have hB : ∀ u, P u → P (substSeam u) := by
    rintro u (rfl | rfl)
    exacts [.inl rfl, .inr rfl]
  have key : ∀ u v, D.OnCurve (withActive L T) u v → (P u ↔ P v) := fun u v huv => by
    have h' := (curveSetoid_iff_eqvGen _ _ _ _).1 huv
    clear huv
    induction h' with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · exact ⟨hA u, fun hv => by
          simpa only [substArc_involutive _ _ u] using hA _ hv⟩
      · exact ⟨hB u, fun hv => by simpa only [substSeam_involutive u] using hB _ hv⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  rcases (key _ _ h).2 (.inl rfl) with e | e <;> exact absurd e Sum.inl_ne_inr

variable (a : (D.composite (withActive L T) J ν hJ).State)
  (hX : (D.composite (withActive L T) J ν hJ).linkTangle.IsPlanar)
  (a' : (D.composite (withActive L' T) J' ν' hJ').State)
  (hY : (D.composite (withActive L' T) J' ν' hJ').linkTangle.IsPlanar)

include φ in
/-- A point named outside the hole is linked by the map, or has the circles of an end of the
hole. -/
theorem kindPoint_cases (k : D.Kind T) :
    (∃ p, closedCircleOf hX ((D.composite (withActive L T) J ν hJ).stateSet a) p =
        closedCircleOf hX ((D.composite (withActive L T) J ν hJ).stateSet a)
          (D.kindPoint T J ν hJ k) ∧
      closedCircleOf hY ((D.composite (withActive L' T) J' ν' hJ').stateSet a')
          (D.actPoint φ f T J ν hJ J' ν' hJ' p) =
        closedCircleOf hY ((D.composite (withActive L' T) J' ν' hJ').stateSet a')
          (D.kindPoint T J' ν' hJ' k)) ∨
    ∃ q : Fin s₀.length,
      closedCircleOf hX ((D.composite (withActive L T) J ν hJ).stateSet a)
          (D.kindPoint T J ν hJ k) =
        closedCircleOf hX ((D.composite (withActive L T) J ν hJ).stateSet a)
          (D.kindPoint T J ν hJ (.place (Sum.inr ⟨0, q⟩))) ∧
      closedCircleOf hY ((D.composite (withActive L' T) J' ν' hJ').stateSet a')
          (D.kindPoint T J' ν' hJ' k) =
        closedCircleOf hY ((D.composite (withActive L' T) J' ν' hJ').stateSet a')
          (D.kindPoint T J' ν' hJ' (.place (Sum.inr ⟨0, q⟩))) := by
  have onX : ∀ {u v}, D.OnCurve (withActive L T) u v →
      closedCircleOf hX ((D.composite (withActive L T) J ν hJ).stateSet a)
          (D.placePoint (withActive L T) J ν hJ u) =
        closedCircleOf hX ((D.composite (withActive L T) J ν hJ).stateSet a)
          (D.placePoint (withActive L T) J ν hJ v) := fun e => by
    rw [← D.loopCircleEquiv_placeLoop, ← D.loopCircleEquiv_placeLoop]
    exact congrArg _ (D.placeLoop_congr _ J ν hJ a e)
  have onY : ∀ {u v}, D.OnCurve (withActive L' T) u v →
      closedCircleOf hY ((D.composite (withActive L' T) J' ν' hJ').stateSet a')
          (D.placePoint (withActive L' T) J' ν' hJ' u) =
        closedCircleOf hY ((D.composite (withActive L' T) J' ν' hJ').stateSet a')
          (D.placePoint (withActive L' T) J' ν' hJ' v) := fun e => by
    rw [← D.loopCircleEquiv_placeLoop, ← D.loopCircleEquiv_placeLoop]
    exact congrArg _ (D.placeLoop_congr _ J' ν' hJ' a' e)
  cases k with
  | arc l => exact .inl ⟨_, rfl, congrArg _ (D.actPoint_arc φ f T J ν hJ J' ν' hJ' l)⟩
  | piece j l => exact .inl ⟨_, rfl, congrArg _ (D.actPoint_piece φ f T J ν hJ J' ν' hJ' j l)⟩
  | dart j c p =>
    exact .inl ⟨_, rfl, congrArg _ (D.actPoint_dartSlot φ f T J ν hJ J' ν' hJ' j.succ c p)⟩
  | place z =>
    rcases hs : substEndOf D.toPlanarArcCode.toArcDiagram
        (fun i => (withActive L T i).arcs) (Sum.inl z) with (e | ⟨⟨i, c⟩, p⟩) | γ
    · exact e.elim0
    · have hc : D.OnCurve (withActive L T) (Sum.inl z) (Sum.inr ⟨i, Sum.inr ⟨c, p⟩⟩) :=
        curveSetoid_of_substEndOf_eq_inl _ _ hs
      cases i using Fin.cases with
      | zero =>
        obtain ⟨q, hq⟩ := D.exists_pair_inl_of_onCurve T hc
        have hz : D.OnCurve (withActive L T) (Sum.inl z) (Sum.inl (Sum.inr ⟨0, q⟩)) :=
          (curveSetoid _ _).trans hc ((curveSetoid_iff_eqvGen _ _ _ _).2 (.trans _
            (Sum.inr ⟨0, Sum.inl q⟩) _
            (.rel _ _ (.inl ((congrArg (fun w => (Sum.inr ⟨0, w⟩ :
              Place (withActive L T))) hq).symm))) (.rel _ _ (.inr rfl))))
        exact .inr ⟨q, onX hz, onY (D.onCurve_seamTransfer φ T hz)⟩
      | succ j =>
        refine .inl ⟨_, (D.closedCircleOf_placePoint_dart (withActive L T) J ν hJ hX a j.succ c
          p).symm.trans (onX hc).symm, ?_⟩
        rw [D.actPoint_dartSlot φ f T J ν hJ J' ν' hJ']
        exact (D.closedCircleOf_placePoint_dart (withActive L' T) J' ν' hJ' hY a' j.succ c
          p).symm.trans (onY (D.onCurve_seamTransfer φ T hc)).symm
    · exact .inl ⟨_, rfl, congrArg _
        (D.actPoint_seam φ f T J ν hJ J' ν' hJ' γ ((substEndOf_eq_inr_iff _ _).1 hs)).2⟩

/-- The dart lies on the arc to the end in the smoothing. -/
def ReachesEnd (M : OrientedTangleDiagram s₀) (u : M.State) (x : Σ _ : Fin M.numCrossings, Fin 4)
    (q : Fin s₀.length) : Prop :=
  (M.arcs.smoothingCurve fun c => crossingSmoothing (M.oddOver c) (u c)).r
    (Sum.inl (Sum.inr x)) (Sum.inl (Sum.inl q))

/-- **The graph of the map links counterparts.** -/
theorem linksKinds_actPoint (h0 : L.arcs.loops = 0)
    (hto : ∀ x, ∃ q, ReachesEnd L (pieceState (withActive L T) a 0) x q ∧
      ReachesEnd L' (pieceState (withActive L' T) a' 0) (f x) q)
    (hfrom : ∀ q, ∃ x, ReachesEnd L (pieceState (withActive L T) a 0) x q ∧
      ReachesEnd L' (pieceState (withActive L' T) a' 0) (f x) q) :
    D.LinksKinds T J ν hJ a hX J' ν' hJ' a' hY
      fun p q => q = D.actPoint φ f T J ν hJ J' ν' hJ' p where
  isKindPair p q h := by
    subst h
    rcases D.actPoint_cases φ f T J ν hJ J' ν' hJ' h0 p with ⟨x, rfl⟩ | ⟨k, hp, hq⟩
    · obtain ⟨q, hx, hy⟩ := hto x
      rw [D.actPoint_holePoint φ f T J ν hJ J' ν' hJ']
      exact ⟨_, D.closedCircleOf_holePoint T J ν hJ a hX hx,
        D.closedCircleOf_holePoint T J' ν' hJ' a' hY hy⟩
    · exact ⟨k, congrArg _ hp, congrArg _ hq⟩
  exists_link k := by
    rcases D.kindPoint_cases φ f T J ν hJ J' ν' hJ' a hX a' hY k with ⟨p, hp, hq⟩ | ⟨q, hp, hq⟩
    · exact ⟨p, _, rfl, hp, hq⟩
    · obtain ⟨x, hx, hy⟩ := hfrom q
      refine ⟨D.holePoint T J ν hJ x, _, rfl,
        (D.closedCircleOf_holePoint T J ν hJ a hX hx).trans hp.symm, ?_⟩
      rw [D.actPoint_holePoint φ f T J ν hJ J' ν' hJ']
      exact (D.closedCircleOf_holePoint T J' ν' hJ' a' hY hy).trans hq.symm

section Saddle

variable (s : (D.composite (withActive L T) J ν hJ).State)
  (x₀ : Σ _ : Fin L.numCrossings, Fin 4)

/-- **The identity off a closed curve of the hole** links counterparts between two states of one
diagram. -/
theorem linksKinds_ne (h0 : L.arcs.loops = 0)
    (hsmall : ∀ q, ¬ ReachesEnd L (pieceState (withActive L T) s 0) x₀ q)
    (hto : ∀ x, closedCircleOf hX ((D.composite (withActive L T) J ν hJ).stateSet s)
          (D.holePoint T J ν hJ x) =
        closedCircleOf hX ((D.composite (withActive L T) J ν hJ).stateSet s)
          (D.holePoint T J ν hJ x₀) ∨
      ∃ q, ReachesEnd L (pieceState (withActive L T) a 0) x q ∧
        ReachesEnd L (pieceState (withActive L T) s 0) x q) :
    D.LinksKinds T J ν hJ a hX J ν hJ s hX fun p q => q = p ∧
      closedCircleOf hX ((D.composite (withActive L T) J ν hJ).stateSet s) p ≠
        closedCircleOf hX ((D.composite (withActive L T) J ν hJ).stateSet s)
          (D.holePoint T J ν hJ x₀) where
  isKindPair p q h := by
    obtain ⟨rfl, hne⟩ := h
    rcases D.exists_holePoint_or_kindPoint T J ν hJ h0 q with ⟨x, rfl⟩ | ⟨k, hk⟩
    · obtain ⟨q, hx, hy⟩ := (hto x).resolve_left hne
      exact ⟨_, D.closedCircleOf_holePoint T J ν hJ a hX hx,
        D.closedCircleOf_holePoint T J ν hJ s hX hy⟩
    · exact ⟨k, congrArg _ hk, congrArg _ hk⟩
  exists_link k := ⟨_, _, ⟨rfl, D.closedCircleOf_kindPoint_ne T J ν hJ s hX hsmall k⟩, rfl, rfl⟩

variable (s' : (D.composite (withActive L' T) J' ν' hJ').State)
  (y₀ : Σ _ : Fin L'.numCrossings, Fin 4)
  (P : MarkedPoint (D.composite (withActive L T) J ν hJ).linkCode.toUnorientedDiagram →
    MarkedPoint (D.composite (withActive L' T) J' ν' hJ').linkCode.toUnorientedDiagram)

/-- **Links through equal smoothings.**  If a map keeps the circles between equal smoothings at
`a` and `a'`, the points with one circle at `a'` as its values, off a closed curve of the hole
at `s'`, link counterparts between `a` and `s'`. -/
theorem linksKinds_through (h0 : L'.arcs.loops = 0)
    (h : SameSmoothing D T J ν hJ J' ν' hJ' a a')
    (hP : D.LinksKinds T J ν hJ a hX J' ν' hJ' a' hY fun p q => q = P p)
    (hsmall : ∀ q, ¬ ReachesEnd L' (pieceState (withActive L' T) s' 0) y₀ q)
    (hto : ∀ y, closedCircleOf hY ((D.composite (withActive L' T) J' ν' hJ').stateSet s')
          (D.holePoint T J' ν' hJ' y) =
        closedCircleOf hY ((D.composite (withActive L' T) J' ν' hJ').stateSet s')
          (D.holePoint T J' ν' hJ' y₀) ∨
      ∃ q, ReachesEnd L' (pieceState (withActive L' T) a' 0) y q ∧
        ReachesEnd L' (pieceState (withActive L' T) s' 0) y q) :
    D.LinksKinds T J ν hJ a hX J' ν' hJ' s' hY fun p q =>
      closedCircleOf hY ((D.composite (withActive L' T) J' ν' hJ').stateSet a') (P p) =
          closedCircleOf hY ((D.composite (withActive L' T) J' ν' hJ').stateSet a') q ∧
        closedCircleOf hY ((D.composite (withActive L' T) J' ν' hJ').stateSet s') q ≠
          closedCircleOf hY ((D.composite (withActive L' T) J' ν' hJ').stateSet s')
            (D.holePoint T J' ν' hJ' y₀) where
  isKindPair p q hpq := by
    obtain ⟨he, hne⟩ := hpq
    obtain ⟨k, hk, hk'⟩ : ∃ k,
        closedCircleOf hY ((D.composite (withActive L' T) J' ν' hJ').stateSet a') q =
          closedCircleOf hY ((D.composite (withActive L' T) J' ν' hJ').stateSet a')
            (D.kindPoint T J' ν' hJ' k) ∧
        closedCircleOf hY ((D.composite (withActive L' T) J' ν' hJ').stateSet s') q =
          closedCircleOf hY ((D.composite (withActive L' T) J' ν' hJ').stateSet s')
            (D.kindPoint T J' ν' hJ' k) := by
      rcases D.exists_holePoint_or_kindPoint T J' ν' hJ' h0 q with ⟨y, rfl⟩ | ⟨k, hk⟩
      · obtain ⟨q, hx, hy⟩ := (hto y).resolve_left hne
        exact ⟨_, D.closedCircleOf_holePoint T J' ν' hJ' a' hY hx,
          D.closedCircleOf_holePoint T J' ν' hJ' s' hY hy⟩
      · exact ⟨k, congrArg _ hk, congrArg _ hk⟩
    obtain ⟨k₀, hp, hq⟩ := hP.isKindPair p _ rfl
    refine ⟨k, ?_, hk'⟩
    refine (D.circleMap_bijective T J ν hJ J' ν' hJ' a a' hX hY h).injective ?_
    rw [hp, D.circleMap_kindPoint T J ν hJ a hX J' ν' hJ' a' hY h,
      D.circleMap_kindPoint T J ν hJ a hX J' ν' hJ' a' hY h]
    exact hq.symm.trans (he.trans hk)
  exists_link k := by
    obtain ⟨p, _, rfl, hp, hq⟩ := hP.exists_link k
    exact ⟨p, _, ⟨hq, D.closedCircleOf_kindPoint_ne T J' ν' hJ' s' hY hsmall k⟩, hp, rfl⟩

end Saddle

end BarNatan.OrientedPlanarArcCode
