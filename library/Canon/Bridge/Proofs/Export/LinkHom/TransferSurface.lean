/-
The surface of disks between diagrams in a hole with renamed darts, as links of outer points.
-/
import Canon.Bridge.Proofs.BarNatan.TriangleSurface
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ApexSlide
import Canon.Bridge.Proofs.BarNatan.TriangleReadings
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.TriangleJoins
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.FlippedCircle

/-!
# Links of the outer points along a renaming of darts

Along a renaming of the darts of the diagram in a hole, the points off the inner arcs of the hole,
linked to their renamed points, join counterparts outside the hole and nothing else.  So they span
the surface of disks in the hole that join no more than arcs, and so do all links that join the
same circles.

## Main results

* `Export.linksKinds_offInner`: the outer points link counterparts;
* `Export.codeEntry_actEntry_offInner`: their surface;
* `Export.linkEntry_congr_circleJoins`: links that join the same circles.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Export

open Canon Canon.LinkHomology Canon.BarNatan Canon.UnorientedVirtualTangleDiagram Sum
open Canon.ClarkMorrisonWalker (EndPoint circleJoins circleJoins_of_link circleJoins_le SameCircle)

variable {D D' : LinkDiagram} {hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar}
  {hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar}
  {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
  {R R' : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop}

/-- **Links that join the same circles span the same surface.** -/
theorem linkEntry_congr_circleJoins (k : Type*) [CommRing k]
    (h : circleJoins B B' R = circleJoins B B' R') :
    linkEntry k hD hD' B B' (some R) = linkEntry k hD hD' B B' (some R') := by
  classical
  let at' : EndPoint D D' → Atom (stateSmoothing hD B) (stateSmoothing hD' B') :=
    Sum.elim (fun p => inl (closedCircleOf hD B p))
      fun q => inr (inl (closedCircleOf hD' B' q))
  have key : ∀ {R R' : MarkedPoint D.toUnorientedDiagram →
      MarkedPoint D'.toUnorientedDiagram → Prop},
      circleJoins B B' R ≤ circleJoins B B' R' → ∀ C C',
      (∃ p q, R p q ∧ closedCircleOf hD B p = C ∧ closedCircleOf hD' B' q = C') →
      Cobordism.linkClass (fun C C' => ∃ p q, R' p q ∧ closedCircleOf hD B p = C ∧
          closedCircleOf hD' B' q = C') (inl C) =
        Cobordism.linkClass (fun C C' => ∃ p q, R' p q ∧ closedCircleOf hD B p = C ∧
          closedCircleOf hD' B' q = C') (inr (inl C')) := by
    intro R R' hle C C' hC
    obtain ⟨p, q, hpq, rfl, rfl⟩ := hC
    let L' := fun C C' => ∃ p q, R' p q ∧ closedCircleOf hD B p = C ∧
      closedCircleOf hD' B' q = C'
    have hs : circleJoins B B' R' ≤ Setoid.ker (Cobordism.linkClass L' ∘ at') := by
      refine circleJoins_le ?_ fun P Q hPQ =>
        Cobordism.linkClass_eq_of_link L' ⟨P, Q, hPQ, rfl, rfl⟩
      rintro (P | Q) (P' | Q') hz
      · exact congrArg (fun C => Cobordism.linkClass L' (inl C))
          ((closedCircleOf_eq_iff_markedCircle hD P P').2 hz)
      · exact hz.elim
      · exact hz.elim
      · exact congrArg (fun C => Cobordism.linkClass L' (inr (inl C)))
          ((closedCircleOf_eq_iff_markedCircle hD' Q Q').2 hz)
    exact hs (hle (circleJoins_of_link hpq))
  have e := Cobordism.spanned_eq_of_linkClass_eq (key h.le) (key h.ge)
  simp only [linkEntry, Option.elim, pointSurface, e]

section

open CategoryTheory BarNatan BarNatan.ArcDiagram BarNatan.OrientedPlanarArcCode
open ClarkMorrisonWalker (IsOffInner)
open OrientedTangleDiagram (codeEntry)
open Canon.LinkHomology (MarkedPoint linkEntry)
open Canon.UnorientedVirtualTangleDiagram (closedCircleOf)

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (φ : L.DartTransfer L')
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')
  (a : (D.composite (withActive L T) J ν hJ).State)
  (hX : (D.composite (withActive L T) J ν hJ).linkTangle.IsPlanar)
  (a' : (D.composite (withActive L' T) J' ν' hJ').State)
  (hY : (D.composite (withActive L' T) J' ν' hJ').linkTangle.IsPlanar)

/-- A point named by a dart of another piece or by a closed curve is no dart of the hole. -/
theorem isOffInner_of_ne {p : MarkedPoint
      (D.composite (withActive L T) J ν hJ).linkCode.toUnorientedDiagram}
    (h : ∀ x, p ≠ D.holePoint T J ν hJ x) : IsOffInner D T J ν hJ p :=
  fun x hx => absurd hx (h x)

/-- A dart of another piece is no dart of the hole. -/
theorem dartSlot_succ_ne_holePoint (j : Fin d) (c : Fin (T j).numCrossings) (u : Fin 4)
    (x : Σ _ : Fin L.numCrossings, Fin 4) :
    Sum.inl ((D.composite (withActive L T) J ν hJ).dartSlot
        (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive L T i).numCrossings)) u) ≠
      D.holePoint T J ν hJ x := fun e =>
  Fin.succ_ne_zero j (congrArg Sigma.fst
    (D.slotOf_injective (withActive L T) J ν hJ (a₁ := ⟨j.succ, c, u⟩) (a₂ := ⟨0, x⟩)
      (Sum.inl_injective e)))

/-- **The points off the inner arcs link counterparts** with their renamed points. -/
theorem linksKinds_offInner (h0 : L.arcs.loops = 0) :
    D.LinksKinds T J ν hJ a hX J' ν' hJ' a' hY fun p q =>
      IsOffInner D T J ν hJ p ∧ q = D.actPoint φ φ.dart T J ν hJ J' ν' hJ' p where
  isKindPair p q h := by
    obtain ⟨hp, rfl⟩ := h
    rcases D.actPoint_cases φ φ.dart T J ν hJ J' ν' hJ' h0 p with ⟨x, rfl⟩ | ⟨k, hk, hq⟩
    · obtain ⟨e, he⟩ := hp x rfl
      rw [D.actPoint_holePoint φ φ.dart T J ν hJ J' ν' hJ']
      exact ⟨_, D.closedCircleOf_holePoint T J ν hJ a hX (L.arcs.smoothingCurve_arc _ he),
        D.closedCircleOf_holePoint T J' ν' hJ' a' hY (L'.arcs.smoothingCurve_arc _
          ((φ.pair_map (Sum.inr x)).trans (congrArg (Sum.map id φ.dart) he)))⟩
    · exact ⟨k, congrArg _ hk, congrArg _ hq⟩
  exists_link k := by
    cases k with
    | arc l =>
      exact ⟨_, _, ⟨isOffInner_of_ne D T J ν hJ fun _ => Sum.inr_ne_inl, rfl⟩, rfl,
        congrArg _ (D.actPoint_arc φ φ.dart T J ν hJ J' ν' hJ' l)⟩
    | piece j l =>
      exact ⟨_, _, ⟨isOffInner_of_ne D T J ν hJ fun _ => Sum.inr_ne_inl, rfl⟩, rfl,
        congrArg _ (D.actPoint_piece φ φ.dart T J ν hJ J' ν' hJ' j l)⟩
    | dart j c u =>
      exact ⟨_, _, ⟨isOffInner_of_ne D T J ν hJ (dartSlot_succ_ne_holePoint D T J ν hJ j c u),
        rfl⟩, rfl, congrArg _ (D.actPoint_dartSlot φ φ.dart T J ν hJ J' ν' hJ' j.succ c u)⟩
    | place z =>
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
      rcases hs : substEndOf D.toPlanarArcCode.toArcDiagram
          (fun i => (withActive L T i).arcs) (Sum.inl z) with (e | ⟨⟨i, c⟩, u⟩) | γ
      · exact e.elim0
      · have hc : D.OnCurve (withActive L T) (Sum.inl z) (Sum.inr ⟨i, Sum.inr ⟨c, u⟩⟩) :=
          curveSetoid_of_substEndOf_eq_inl _ _ hs
        refine ⟨Sum.inl ((D.composite (withActive L T) J ν hJ).dartSlot
          (finSigmaFinEquiv (⟨i, c⟩ : Σ i, Fin (withActive L T i).numCrossings)) u), _,
          ⟨?_, rfl⟩, (D.closedCircleOf_placePoint_dart (withActive L T) J ν hJ hX a i c
            u).symm.trans (onX hc).symm, ?_⟩
        · cases i using Fin.cases with
          | zero =>
            intro x hx
            obtain rfl : x = ⟨c, u⟩ := eq_of_heq (Sigma.mk.inj (D.slotOf_injective
              (withActive L T) J ν hJ (a₁ := ⟨0, c, u⟩) (a₂ := ⟨0, x⟩)
              (Sum.inl_injective hx))).2.symm
            exact D.exists_pair_inl_of_onCurve T hc
          | succ j => exact isOffInner_of_ne D T J ν hJ (dartSlot_succ_ne_holePoint D T J ν hJ j c u)
        · rw [D.actPoint_dartSlot φ φ.dart T J ν hJ J' ν' hJ']
          refine (D.closedCircleOf_placePoint_dart (withActive L' T) J' ν' hJ' hY a' i _ _).symm.trans
            (onY ?_).symm
          have hd : pieceTransfer φ T i ⟨c, u⟩ = pieceDart φ.dart T i ⟨c, u⟩ := by
            cases i using Fin.cases <;> rfl
          exact hd ▸ D.onCurve_seamTransfer φ T hc
      · obtain ⟨hp, hq⟩ := D.actPoint_seam φ φ.dart T J ν hJ J' ν' hJ' γ
          ((substEndOf_eq_inr_iff _ _).1 hs)
        exact ⟨_, _, ⟨hp ▸ isOffInner_of_ne D T J ν hJ fun _ => Sum.inr_ne_inl, rfl⟩, rfl,
          congrArg _ hq⟩

variable {a a'} in
/-- **Disks in the hole that join no more than arcs** are the surface of the outer points linked to
their renamed points. -/
theorem codeEntry_actEntry_offInner (h0 : L.arcs.loops = 0)
    (hn : L.numNegative = L'.numNegative)
    (hag : D.AgreeOutside T J ν hJ J' ν' hJ' a a')
    (hd : (L.smoothing (pieceState (withActive L T) a 0)).JoinsArcs
      (L'.smoothing (pieceState (withActive L' T) a' 0))) :
    codeEntry hX hY (D.actEntry (diskEntry L L') T J ν hJ J' ν' hJ' a a') =
      linkEntry ℤ (D := (D.composite (withActive L T) J ν hJ).linkCode)
        (D' := (D.composite (withActive L' T) J' ν' hJ').linkCode) hX hY
        ((D.composite (withActive L T) J ν hJ).stateSet a)
        ((D.composite (withActive L' T) J' ν' hJ').stateSet a')
        (some fun p q => IsOffInner D T J ν hJ p ∧
          q = D.actPoint φ φ.dart T J ν hJ J' ν' hJ' p) := by
  rw [D.actEntry_diskEntry T J ν hJ J' ν' hJ' a a' hn]
  exact D.codeEntry_headEntry_disks T J ν hJ J' ν' hJ' a hX a' hY hag hd
    (linksKinds_offInner D φ T J ν hJ J' ν' hJ' a hX a' hY h0)

end

end Export

end
