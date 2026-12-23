/-
Two composites with diagrams without crossings and circles in one hole.
-/
import Canon.Bridge.Proofs.BarNatan.CompositeEdges
import Canon.Bridge.Proofs.BarNatan.EqualArcs
import Canon.Bridge.Proofs.BarNatan.OpenHole

/-!
# Changing the arcs in a hole

Two diagrams with four ends, without crossings and without closed curves, are put into the hole
`0`.  Edges and free circles that do not reach the hole are the same in the two codes, and the
relations that a step between the composites records are those of the ports.

## Main results

* `BarNatan.OrientedPlanarArcCode.edge_of_not_onCurve`: edges away from the hole;
* `BarNatan.OrientedPlanarArcCode.exists_actLoop`, `actLoop_unique`, `actLoop_swap`: free circles
  away from the hole;
* `BarNatan.OrientedPlanarArcCode.loopOnStrand_iff`: the circles through the hole and the slots.
-/

set_option backward.isDefEq.respectTransparency false

namespace BarNatan.OrientedPlanarArcCode

open ArcDiagram

variable {d : ℕ} {a : Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString (flatEnds a) ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j)) {L L' : OrientedTangleDiagram (flatEnds a)}
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J') (h : L.numCrossings = L'.numCrossings)
  (hL : L.numCrossings = 0) (hL' : L'.numCrossings = 0)

/-- The marked point of the code at an end of the hole. -/
noncomputable abbrev portPoint (k : Fin 4) :
    Canon.LinkHomology.MarkedPoint
      (D.composite (withActive L T) J ν hJ).linkCode.toUnorientedDiagram :=
  D.placePoint (withActive L T) J ν hJ (endPlace T L (port T k))

/-- An end of the hole, seen from inside and from outside. -/
theorem onCurve_portEnd (k : Fin 4) :
    D.OnCurve (withActive L T) (Sum.inl (Sum.inr ⟨0, k⟩)) (endPlace T L (port T k)) :=
  (curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inr rfl))

/-- A free circle at an end of the hole is on the curve of the end. -/
theorem portPoint_eq_iff (k : Fin 4) (γ : D.SeamLoop (withActive L T)) :
    D.portPoint T J ν hJ k = Sum.inr (D.seamNumber (withActive L T) J ν hJ γ) ↔
      Quotient.mk _ (Sum.inl (Sum.inr ⟨0, k⟩) : Place (withActive L T)) = γ.1 :=
  (D.placePoint_eq_seam_iff (withActive L T) J ν hJ _ γ).trans
    ⟨(Quotient.sound (D.onCurve_portEnd T k)).trans,
      (Quotient.sound (D.onCurve_portEnd T k)).symm.trans⟩


include hL in
/-- A slot is a dart outside the hole, the same in the two composites. -/
theorem exists_outDart (x : Fin (D.composite (withActive L T) J ν hJ).numCrossings × Fin 4) :
    ∃ j c p, D.slotPlace (withActive L T) J ν hJ x = endPlace T L (outDart T j c p) ∧
      D.slotPlace (withActive L' T) J' ν' hJ' (Prod.map (actCrossingEquiv T h) id x) =
        endPlace T L' (outDart T j c p) := by
  obtain ⟨i, c, p, rfl⟩ := D.exists_dart_eq (withActive L T) J ν hJ x
  cases i using Fin.cases with
  | zero => exact (hL ▸ c : Fin 0).elim0
  | succ j =>
    refine ⟨j, c, p, D.slotPlace_dartSlot (withActive L T) J ν hJ j.succ c p, ?_⟩
    rw [← D.dartSlot_actCrossingEquiv J ν hJ J' ν' hJ' hL, actCrossingEquiv_apply]
    exact D.slotPlace_dartSlot (withActive L' T) J' ν' hJ' j.succ c p

include hL in
/-- A dart outside the hole is a slot. -/
theorem exists_slot (j : Fin d) (c : Fin (T j).numCrossings) (p : Fin 4) :
    ∃ x, D.slotPlace (withActive L T) J ν hJ x = endPlace T L (outDart T j c p) ∧
      D.slotPlace (withActive L' T) J' ν' hJ' (Prod.map (actCrossingEquiv T h) id x) =
        endPlace T L' (outDart T j c p) := by
  refine ⟨(D.composite (withActive L T) J ν hJ).dartSlot
      (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive L T i).numCrossings)) p,
    D.slotPlace_dartSlot (withActive L T) J ν hJ j.succ c p, ?_⟩
  rw [← D.dartSlot_actCrossingEquiv J ν hJ J' ν' hJ' hL, actCrossingEquiv_apply]
  exact D.slotPlace_dartSlot (withActive L' T) J' ν' hJ' j.succ c p

include hL in
/-- An edge away from the hole is an edge of both codes. -/
theorem edge_of_not_onCurve (x : Fin (D.composite (withActive L T) J ν hJ).numCrossings × Fin 4)
    (hx : ∀ k, ¬D.OnCurve (withActive L T) (D.slotPlace (withActive L T) J ν hJ x)
      (endPlace T L (port T k))) :
    (D.composite (withActive L' T) J' ν' hJ').linkCode.edge
        (Prod.map (actCrossingEquiv T h) id x) =
      Prod.map (actCrossingEquiv T h) id
        ((D.composite (withActive L T) J ν hJ).linkCode.edge x) := by
  set e := (D.composite (withActive L T) J ν hJ).linkCode.edge x with he
  obtain ⟨j, c, p, hxX, hxY⟩ := D.exists_outDart T J ν hJ J' ν' hJ' h hL x
  obtain ⟨j', c', p', heX, heY⟩ := D.exists_outDart T J ν hJ J' ν' hJ' h hL e
  have hon := (D.onCurve_slotPlace_iff (withActive L T) J ν hJ x e).2 (.inr he)
  rw [hxX, heX] at hon
  have hno : ¬Reaches D T (openPlace T hL (endPlace T L (outDart T j c p))) := fun hr =>
    let ⟨k, hk⟩ := (reaches_iff D T hL _).1 hr
    hx k (hxX ▸ hk)
  have hon' := onCurve_liftPlace D T (L := L') (openCurve_of_onCurve D T hL hno hon)
  rcases (D.onCurve_slotPlace_iff (withActive L' T) J' ν' hJ' (Prod.map (actCrossingEquiv T h) id x)
    (Prod.map (actCrossingEquiv T h) id e)).1 (by rw [hxY, heY]; exact hon') with h' | h'
  · exact absurd ((((actCrossingEquiv T h).injective.prodMap Function.injective_id) h' :)).symm
      (fun e' => (D.composite (withActive L T) J ν hJ).linkCode.edge_ne x (he.symm.trans e'.symm))
  · exact h'.symm

/-! ### Free circles -/

section Circles

variable (hloops : L.arcs.loops = 0) (hloops' : L'.arcs.loops = 0)

/-- A closed arc of the arc diagram or of a piece is at no end of the hole. -/
theorem portPoint_ne_of_kind {n : Fin (D.composite (withActive L T) J ν hJ).arcs.loops}
    {r : Fin D.toPlanarArcCode.toArcDiagram.loops ⊕ Σ i, Fin (withActive L T i).arcs.loops}
    (hn : D.loopKind (withActive L T) ν n = Sum.inl r) (k : Fin 4) :
    D.portPoint T J ν hJ k ≠ Sum.inr n :=
  D.placePoint_ne_inr_of_loop (withActive L T) J ν hJ hn

include hL in
/-- The curve through a marked point of the arc diagram avoids the ends exactly when the point
does not reach the hole. -/
theorem forall_portEnd_ne_iff (z : ArcEnd (Fin (d + 1))
      (fun j => (withActiveString (flatEnds a) ss j).length) 0)
    (γ : D.SeamLoop (withActive L T))
    (hz : Quotient.mk _ (Sum.inl z : Place (withActive L T)) = γ.1) :
    (∀ p, Quotient.mk _ (Sum.inl (Sum.inr ⟨0, p⟩) : Place (withActive L T)) ≠ γ.1) ↔
      ¬Reaches D T (Sum.inl z) := by
  rw [show (Sum.inl z : OpenPlace (a := a) T) = openPlace T hL (Sum.inl z) from rfl,
    reaches_iff D T hL]
  constructor
  · rintro hne ⟨k, hk⟩
    exact hne k (((Quotient.sound (D.onCurve_portEnd T k)).trans
      (Quotient.sound hk).symm).trans hz)
  · intro hne p hp
    exact hne ⟨p, (curveSetoid _ _).trans (Quotient.exact (hz.trans hp.symm))
      (D.onCurve_portEnd T p)⟩

include hL in
/-- A kept circle has kept the marked points of the arc diagram on it. -/
theorem onCurve_inl_of_not_reaches {z z' : ArcEnd (Fin (d + 1))
      (fun j => (withActiveString (flatEnds a) ss j).length) 0}
    (hz : ¬Reaches D T (Sum.inl z))
    (hzz' : D.OnCurve (withActive L T) (Sum.inl z) (Sum.inl z')) :
    D.OnCurve (withActive L' T) (Sum.inl z) (Sum.inl z') :=
  onCurve_liftPlace D T (L := L') (openCurve_of_onCurve D T hL (z := Sum.inl z) hz hzz')

include hL' in
/-- A closed curve that does not reach the hole is closed in both composites. -/
theorem exists_seam_of_not_reaches {z : ArcEnd (Fin (d + 1))
      (fun j => (withActiveString (flatEnds a) ss j).length) 0}
    {γ : D.SeamLoop (withActive L T)}
    (hz : Quotient.mk _ (Sum.inl z : Place (withActive L T)) = γ.1)
    (hno : ¬Reaches D T (Sum.inl z)) :
    ∃ γ' : D.SeamLoop (withActive L' T),
      Quotient.mk _ (Sum.inl z : Place (withActive L' T)) = γ'.1 := by
  refine ⟨⟨_, fun w hw hfix => ?_⟩, rfl⟩
  rcases w with (q | ⟨i, q⟩) | ⟨i, q | ⟨c, p⟩⟩
  · exact q.elim0
  · exact Sum.inr_ne_inl hfix
  · exact Sum.inl_ne_inr hfix
  cases i using Fin.cases with
  | zero => exact (hL' ▸ c : Fin 0).elim0
  | succ j =>
    have h1 := openCurve_of_onCurve D T hL' (L := L') (z := Sum.inl z) hno
      (z' := endPlace T L' (outDart T j c p)) (Quotient.exact hw.symm)
    have h2 := onCurve_liftPlace D T (L := L) h1
    exact γ.2 (endPlace T L (outDart T j c p)) ((Quotient.sound h2).symm.trans hz) rfl

include hL hL' in
/-- The step backwards keeps the same circles. -/
theorem actLoop_swap {n : Fin (D.composite (withActive L T) J ν hJ).arcs.loops}
    {n' : Fin (D.composite (withActive L' T) J' ν' hJ').arcs.loops}
    (hn : actLoop D.toPlanarArcCode.toArcDiagram L L' T ν ν' n n') :
    actLoop D.toPlanarArcCode.toArcDiagram L' L T ν' ν n' n := by
  rcases hn with ⟨h1, h2⟩ | ⟨j, l, h1, h2⟩ | ⟨q, q', z, h1, h2, hz, hz', hp⟩
  · exact .inl ⟨h2 ▸ h1, h2.symm⟩
  · exact .inr (.inl ⟨j, l, h2, h1⟩)
  · exact .inr (.inr ⟨q', q, z, h2, h1, hz', hz, (D.forall_portEnd_ne_iff T hL' z _ hz').2
      ((D.forall_portEnd_ne_iff T hL z _ hz).1 hp)⟩)

/-- A kept circle is at no end of the hole. -/
theorem portPoint_ne_of_actLoop {n : Fin (D.composite (withActive L T) J ν hJ).arcs.loops}
    {n' : Fin (D.composite (withActive L' T) J' ν' hJ').arcs.loops}
    (hn : actLoop D.toPlanarArcCode.toArcDiagram L L' T ν ν' n n') (k : Fin 4) :
    D.portPoint T J ν hJ k ≠ Sum.inr n := by
  rcases hn with ⟨h1, -⟩ | ⟨j, l, h1, -⟩ | ⟨q, q', z, h1, -, hz, -, hp⟩
  · rw [show n = D.arcLoopNumber (withActive L T) J ν hJ ⟨n, h1⟩ from Fin.ext rfl]
    exact D.portPoint_ne_of_kind T J ν hJ (D.loopKind_arcLoopNumber _ J ν hJ _) k
  · rw [show n = D.pieceLoopNumber (withActive L T) J ν hJ j.succ l from Fin.ext h1]
    exact D.portPoint_ne_of_kind T J ν hJ (D.loopKind_pieceLoopNumber _ J ν hJ _ _) k
  · rw [D.val_seamNumber T J ν hJ q h1]
    exact fun e => hp k ((D.portPoint_eq_iff T J ν hJ k _).1 e)

include hL hL' hloops in
/-- A circle at no end of the hole is kept. -/
theorem exists_actLoop {n : Fin (D.composite (withActive L T) J ν hJ).arcs.loops}
    (hn : ∀ k, D.portPoint T J ν hJ k ≠ Sum.inr n) :
    ∃ n' : Fin (D.composite (withActive L' T) J' ν' hJ').arcs.loops,
      actLoop D.toPlanarArcCode.toArcDiagram L L' T ν ν' n n' := by
  rcases D.exists_loop_cases (withActive L T) J ν hJ n with ⟨l, rfl⟩ | ⟨i, l, rfl⟩ | ⟨γ, rfl⟩
  · exact ⟨D.arcLoopNumber (withActive L' T) J' ν' hJ' l, .inl ⟨l.2, rfl⟩⟩
  · cases i using Fin.cases with
    | zero => exact (Fin.cast hloops l).elim0
    | succ j =>
      exact ⟨D.pieceLoopNumber (withActive L' T) J' ν' hJ' j.succ l, .inr (.inl ⟨j, l, rfl, rfl⟩)⟩
  · obtain ⟨z, hz⟩ := D.exists_inl_of_seamLoop γ
    have hp : ∀ p, Quotient.mk _ (Sum.inl (Sum.inr ⟨0, p⟩) : Place (withActive L T)) ≠ γ.1 :=
      fun p e => hn p ((D.portPoint_eq_iff T J ν hJ p γ).2 e)
    obtain ⟨γ', hγ'⟩ := D.exists_seam_of_not_reaches T hL' hz
      ((D.forall_portEnd_ne_iff T hL z γ hz).1 hp)
    refine ⟨D.seamNumber (withActive L' T) J' ν' hJ' γ', .inr (.inr ⟨ν.symm γ, ν'.symm γ', z, rfl,
      rfl, ?_, ?_, ?_⟩)⟩
    · rw [Equiv.apply_symm_apply]
      exact hz
    · rw [Equiv.apply_symm_apply]
      exact hγ'
    · rw [Equiv.apply_symm_apply]
      exact hp

include hL in
/-- A circle is kept as one circle only. -/
theorem actLoop_unique {n : Fin (D.composite (withActive L T) J ν hJ).arcs.loops}
    {n' n'' : Fin (D.composite (withActive L' T) J' ν' hJ').arcs.loops}
    (hn : actLoop D.toPlanarArcCode.toArcDiagram L L' T ν ν' n n')
    (hn' : actLoop D.toPlanarArcCode.toArcDiagram L L' T ν ν' n n'') : n' = n'' := by
  have hlt : ∀ (j : Fin d) (l : Fin (T j).arcs.loops),
      (finSigmaFinEquiv (⟨j.succ, l⟩ : Σ i, Fin (pieces L T i).arcs.loops) : ℕ) <
        ∑ i, (withActive L T i).arcs.loops := fun j l => Fin.is_lt _
  rcases hn with ⟨h1, h2⟩ | ⟨j, l, h1, h2⟩ | ⟨q, q', z, h1, h2, hz, hz', hp⟩ <;>
    rcases hn' with ⟨h1', h2'⟩ | ⟨j', l', h1', h2'⟩ | ⟨r, r', w, h1', h2', hw, hw', -⟩
  · exact Fin.ext (h2.trans h2'.symm)
  · omega
  · omega
  · omega
  · have e := finSigmaFinEquiv.injective (Fin.ext (by omega :
      (finSigmaFinEquiv (⟨j.succ, l⟩ : Σ i, Fin (pieces L T i).arcs.loops) : ℕ) =
        finSigmaFinEquiv (⟨j'.succ, l'⟩ : Σ i, Fin (pieces L T i).arcs.loops)))
    obtain rfl := Fin.succ_injective _ (Sigma.mk.inj e).1
    obtain rfl := eq_of_heq (Sigma.mk.inj e).2
    exact Fin.ext (h2.trans h2'.symm)
  · have := hlt j l
    omega
  · omega
  · have := hlt j' l'
    omega
  · obtain rfl : q = r := Fin.ext (Nat.add_left_cancel (h1.symm.trans h1'))
    obtain rfl : q' = r' := ν'.injective (Subtype.ext (hz'.symm.trans ((Quotient.sound
      (D.onCurve_inl_of_not_reaches T hL ((D.forall_portEnd_ne_iff T hL z _ hz).1 hp)
        (Quotient.exact (hz.trans hw.symm)))).trans hw')))
    exact Fin.ext (h2.trans h2'.symm)

include hL' in
/-- A free circle through the hole is tied to the slots on the arcs at the ends it passes. -/
theorem loopOnStrand_iff (n : Fin (D.composite (withActive L T) J ν hJ).arcs.loops)
    (y : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings × Fin 4) :
    D.toPlanarArcCode.toArcDiagram.LoopOnStrand (pieces L T) (pieces L' T) ν false n
        ((OrientedTangleDiagram.toPD (D.composite (withActive L' T) J' ν' hJ')).slotDart
          (OrientedTangleDiagram.toOrientation (D.composite (withActive L' T) J' ν' hJ')) y) ↔
      ∃ k, D.portPoint T J ν hJ k = Sum.inr n ∧
        D.OnCurve (withActive L' T) (endPlace T L' (port T k))
          (D.slotPlace (withActive L' T) J' ν' hJ' y) := by
  have hseam : strandSeam (pieces L' T) false = substSeam := by
    funext w
    rcases w with (p | ⟨i, p⟩) | ⟨i, p | ⟨c, p⟩⟩ <;> rfl
  have hstrand : ∀ z w, D.toPlanarArcCode.toArcDiagram.OnStrand (pieces L' T) false z w ↔
      D.OnCurve (withActive L' T) z w := by
    intro z w
    unfold ArcDiagram.OnStrand
    refine (curveSetoid_iff_eqvGen _ _ z w).trans
      (Iff.trans ?_ (curveSetoid_iff_eqvGen _ _ z w).symm)
    rw [hseam]
  constructor
  · rintro ⟨q, z, hn, hz, hs⟩
    rw [D.dartPoint_slotDart T J' ν' hJ' y, hstrand] at hs
    rw [D.val_seamNumber T J ν hJ q hn]
    by_cases hr : Reaches D T (Sum.inl z)
    · obtain ⟨k, hk⟩ := hr
      refine ⟨k, (D.portPoint_eq_iff T J ν hJ k _).2 ?_,
        (curveSetoid _ _).trans ((curveSetoid _ _).symm (onCurve_liftPlace D T (L := L') hk)) hs⟩
      exact ((Quotient.sound (D.onCurve_portEnd T k)).trans
        (Quotient.sound (onCurve_liftPlace D T (L := L) hk)).symm).trans hz
    · exfalso
      obtain ⟨i, c, p, hy⟩ := D.exists_dart_eq (withActive L' T) J' ν' hJ' y
      cases i using Fin.cases with
      | zero => exact (hL' ▸ c : Fin 0).elim0
      | succ j =>
        rw [← hy, D.slotPlace_dartSlot (withActive L' T) J' ν' hJ'] at hs
        have h2 := onCurve_liftPlace D T (L := L)
          (openCurve_of_onCurve D T hL' (L := L') (z := Sum.inl z) hr
          (z' := endPlace T L' (outDart T j c p)) hs)
        exact (ν q).2 (endPlace T L (outDart T j c p)) ((Quotient.sound h2).symm.trans hz) rfl
  · rintro ⟨k, hk, hy⟩
    obtain ⟨γ, rfl⟩ := D.exists_seam_of_placePoint_eq_inr (withActive L T) J ν hJ hk
    refine ⟨ν.symm γ, Sum.inr ⟨0, k⟩, rfl, ?_, ?_⟩
    · rw [Equiv.apply_symm_apply]
      exact (D.portPoint_eq_iff T J ν hJ k γ).1 hk
    · rw [D.dartPoint_slotDart T J' ν' hJ' y, hstrand]
      exact (curveSetoid _ _).trans (D.onCurve_portEnd T k) hy

end Circles

end BarNatan.OrientedPlanarArcCode
