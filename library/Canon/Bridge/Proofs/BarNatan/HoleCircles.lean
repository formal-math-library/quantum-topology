/-
The free circles of two composites that differ by erasing the crossings of a hole.
-/
import Canon.Bridge.Proofs.BarNatan.HoleErasure
import Canon.Bridge.Proofs.BarNatan.ProductPiece

/-!
# Free circles beside an erased hole

A free circle of the composite with `L'` avoids the hole and is one of the composite with `L`;
the others of the latter run through the hole and lie on strands of the former.  The relations of
darts and circles that a step in the hole induces are read on the codes.

## Main results

* `BarNatan.OrientedPlanarArcCode.circleIncl`: the map of free circles;
* `BarNatan.OrientedPlanarArcCode.isErasure_hole`: the erasure on the codes;
* `BarNatan.OrientedPlanarArcCode.actDart_hole_iff`, `actLoop_hole_iff`,
  `loopOnStrand_hole_iff`: the relations of a step.
-/

namespace BarNatan.OrientedPlanarArcCode

open ArcDiagram
open Canon.LinkHomology (MarkedPoint SameThrough)

section Slots

variable {d : ℕ} {ss : Fin d → List Bool} (D : OrientedPlanarArcCode (Fin d) ss [])
  (T : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ} (J : D.PieceRegion T → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J)

/-- Arcs of the composite. -/
abbrev OnCurve (u v : Place T) : Prop :=
  (curveSetoid (substArc_involutive D.toPlanarArcCode.toArcDiagram fun i => (T i).arcs)
    substSeam_involutive).r u v

theorem placePoint_eq_seam_iff (u : Place T) (γ : D.SeamLoop T) :
    D.placePoint T J ν hJ u = Sum.inr (D.seamNumber T J ν hJ γ) ↔ Quotient.mk _ u = γ.1 := by
  constructor
  · intro h
    unfold placePoint at h
    rcases hs : substEndOf D.toPlanarArcCode.toArcDiagram (fun i => (T i).arcs) u with
      (q | y) | γ' <;> rw [hs] at h
    · exact q.elim0
    · exact absurd h Sum.inl_ne_inr
    · obtain rfl := ν.symm.injective (Fin.natAdd_injective _ _ (Sum.inr_injective h))
      exact (substEndOf_eq_inr_iff _ _).1 hs
  · intro h
    unfold placePoint
    rw [(substEndOf_eq_inr_iff _ _).2 h]
    rfl

theorem exists_seam_of_placePoint_eq_inr {u : Place T}
    {n : Fin (D.composite T J ν hJ).arcs.loops} (h : D.placePoint T J ν hJ u = Sum.inr n) :
    ∃ γ, n = D.seamNumber T J ν hJ γ := by
  unfold placePoint at h
  rcases hs : substEndOf D.toPlanarArcCode.toArcDiagram (fun i => (T i).arcs) u with
    (q | y) | γ <;> rw [hs] at h
  · exact q.elim0
  · exact absurd h Sum.inl_ne_inr
  · exact ⟨γ, (Sum.inr_injective h).symm⟩

theorem exists_loop_cases (n : Fin (D.composite T J ν hJ).arcs.loops) :
    (∃ l, n = D.arcLoopNumber T J ν hJ l) ∨ (∃ i l, n = D.pieceLoopNumber T J ν hJ i l) ∨
      ∃ γ, n = D.seamNumber T J ν hJ γ := by
  rcases hn : D.loopKind T ν n with (l | ⟨i, l⟩) | γ
  · exact .inl ⟨l, (D.loopKind T ν).injective (hn.trans (D.loopKind_arcLoopNumber T J ν hJ l).symm)⟩
  · exact .inr (.inl ⟨i, l,
      (D.loopKind T ν).injective (hn.trans (D.loopKind_pieceLoopNumber T J ν hJ i l).symm)⟩)
  · exact .inr (.inr ⟨γ,
      (D.loopKind T ν).injective (hn.trans (D.loopKind_seamNumber T J ν hJ γ).symm)⟩)

/-- The point at the place of a slot, and the slot. -/
theorem sameThrough_slotPlace (x : Fin (D.composite T J ν hJ).numCrossings × Fin 4)
    (S' : Finset (Fin (D.composite T J ν hJ).numCrossings)) :
    SameThrough (D.composite T J ν hJ).linkCode.toUnorientedDiagram S'
      (D.placePoint T J ν hJ (D.slotPlace T J ν hJ x)) (Sum.inl x) := by
  obtain ⟨i, c, p, rfl⟩ := D.exists_dart_eq T J ν hJ x
  erw [D.slotPlace_dartSlot]
  exact D.sameThrough_placePoint_dart T J ν hJ i c p S'

theorem placeRel_slotPlace_iff (S : Finset (Fin d))
    (x y : Fin (D.composite T J ν hJ).numCrossings × Fin 4) :
    D.PlaceRel T S (D.slotPlace T J ν hJ x) (D.slotPlace T J ν hJ y) ↔
      (D.composite T J ν hJ).linkCode.throughSetoid (D.crossingsIn T J ν hJ S) x y := by
  rw [D.placeRel_iff T J ν hJ]
  constructor
  · intro h
    rcases ((D.sameThrough_slotPlace T J ν hJ x _).symm.trans h).trans
      (D.sameThrough_slotPlace T J ν hJ y _) with e | ⟨x', y', hx, hy, h'⟩
    · obtain rfl := Sum.inl_injective e
      exact Setoid.refl' _ _
    · obtain rfl := Sum.inl_injective hx
      obtain rfl := Sum.inl_injective hy
      exact h'
  · intro h
    exact ((D.sameThrough_slotPlace T J ν hJ x _).trans (.inr ⟨x, y, rfl, rfl, h⟩)).trans
      (D.sameThrough_slotPlace T J ν hJ y _).symm

end Slots

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (h : HoleRetraction L L')
  (T : ∀ j, OrientedTangleDiagram (ss j))

/-- The arc through a place avoids the hole. -/
def HoleFree (u : Place (withActive L T)) : Prop :=
  ∀ q, ¬ D.OnCurve (withActive L T) u (holePlace T L q)

theorem onCurve_holeIncl {u v : Place (withActive L T)}
    (hu : ∀ q, ¬ D.OnCurve (withActive L' T) (holeIncl h T u) (holePlace T L' q))
    (huv : D.OnCurve (withActive L T) u v) :
    D.OnCurve (withActive L' T) (holeIncl h T u) (holeIncl h T v) := by
  suffices hiff : ∀ a b, D.OnCurve (withActive L T) a b →
      (D.OnCurve (withActive L' T) (holeIncl h T u) (holeIncl h T a) ↔
        D.OnCurve (withActive L' T) (holeIncl h T u) (holeIncl h T b)) from
    (hiff u v huv).1 ((curveSetoid _ _).refl _)
  intro a b hab
  replace hab := (curveSetoid_iff_eqvGen _ _ a b).1 hab
  induction hab with
  | rel a b hab =>
    rcases hab with rfl | rfl
    · have hstep : ∀ c : Place (withActive L T),
          D.OnCurve (withActive L' T) (holeIncl h T u) (holeIncl h T c) →
          D.OnCurve (withActive L' T) (holeIncl h T u) (holeIncl h T (substArc
            D.toPlanarArcCode.toArcDiagram (fun i => (withActive L T i).arcs) c)) := by
        intro c hc
        have hne : ∀ q, c ≠ holePlace T L q := by
          rintro q rfl
          exact hu q hc
        rw [D.holeIncl_arc h T hne]
        exact (curveSetoid _ _).trans hc
          ((curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inl rfl)))
      refine ⟨hstep a, fun hb => ?_⟩
      have := hstep _ hb
      rwa [substArc_involutive _ _ a] at this
    · rw [holeIncl_seam h T a]
      refine ⟨fun ha => (curveSetoid _ _).trans ha
        ((curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inr rfl))), fun hb => ?_⟩
      exact (curveSetoid _ _).trans hb ((curveSetoid _ _).symm
        ((curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inr rfl))))
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem exists_of_onCurve_holeIncl {u : Place (withActive L T)} (hu : D.HoleFree T u)
    {w : Place (withActive L' T)} (huw : D.OnCurve (withActive L' T) (holeIncl h T u) w) :
    ∃ v, w = holeIncl h T v ∧ D.OnCurve (withActive L T) u v := by
  suffices hiff : ∀ a b, D.OnCurve (withActive L' T) a b →
      ((∃ v, a = holeIncl h T v ∧ D.OnCurve (withActive L T) u v) ↔
        ∃ v, b = holeIncl h T v ∧ D.OnCurve (withActive L T) u v) from
    (hiff _ _ huw).1 ⟨u, rfl, (curveSetoid _ _).refl _⟩
  intro a b hab
  replace hab := (curveSetoid_iff_eqvGen _ _ a b).1 hab
  induction hab with
  | rel a b hab =>
    rcases hab with rfl | rfl
    · have hstep : ∀ c : Place (withActive L' T),
          (∃ v, c = holeIncl h T v ∧ D.OnCurve (withActive L T) u v) →
          ∃ v, substArc D.toPlanarArcCode.toArcDiagram (fun i => (withActive L' T i).arcs) c =
            holeIncl h T v ∧ D.OnCurve (withActive L T) u v := by
        rintro c ⟨v, rfl, hv⟩
        have hne : ∀ q, v ≠ holePlace T L q := by
          rintro q rfl
          exact hu q hv
        exact ⟨_, (D.holeIncl_arc h T hne).symm, (curveSetoid _ _).trans hv
          ((curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inl rfl)))⟩
      refine ⟨hstep a, fun hb => ?_⟩
      obtain ⟨v, hv, hv'⟩ := hstep _ hb
      exact ⟨v, (substArc_involutive _ _ a).symm.trans hv, hv'⟩
    · have hstep : ∀ c : Place (withActive L' T),
          (∃ v, c = holeIncl h T v ∧ D.OnCurve (withActive L T) u v) →
          ∃ v, substSeam c = holeIncl h T v ∧ D.OnCurve (withActive L T) u v := by
        rintro c ⟨v, rfl, hv⟩
        exact ⟨_, (holeIncl_seam h T v).symm, (curveSetoid _ _).trans hv
          ((curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inr rfl)))⟩
      refine ⟨hstep a, fun hb => ?_⟩
      obtain ⟨v, hv, hv'⟩ := hstep _ hb
      exact ⟨v, (substSeam_involutive a).symm.trans hv, hv'⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem holeFree_iff (u : Place (withActive L T)) :
    D.HoleFree T u ↔
      ∀ q, ¬ D.OnCurve (withActive L' T) (holeIncl h T u) (holePlace T L' q) := by
  constructor
  · intro hu q hq
    obtain ⟨v, hv, huv⟩ := D.exists_of_onCurve_holeIncl h T hu hq
    obtain rfl : holePlace T L q = v := holeIncl_injective h T hv
    exact hu q huv
  · intro hu q hq
    exact hu q (D.onCurve_holeIncl h T hu hq)

include h in
/-- A closed curve through the seams of the second composite has no place inside the hole. -/
theorem exists_holeIncl_eq {γ : D.SeamLoop (withActive L' T)} {w : Place (withActive L' T)}
    (hw : Quotient.mk _ w = γ.1) : ∃ u, w = holeIncl h T u ∧ D.HoleFree T u := by
  have hq : ∀ q, Quotient.mk _ (holePlace T L' q) ≠ γ.1 := by
    intro q hq
    obtain ⟨c, p, hcp⟩ := h.pair_end q
    refine γ.2 (Sum.inr ⟨0, Sum.inr ⟨c, p⟩⟩) (Eq.trans (Quotient.sound ?_) hq) rfl
    refine (curveSetoid _ _).symm ((curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inl ?_)))
    exact congrArg (fun v => (Sum.inr ⟨0, v⟩ : Place (withActive L' T))) hcp.symm
  have hfree : ∀ u, w = holeIncl h T u → ∃ u, w = holeIncl h T u ∧ D.HoleFree T u := by
    rintro u rfl
    refine ⟨u, rfl, (D.holeFree_iff h T u).2 fun q hcurve => hq q ?_⟩
    exact (Quotient.sound ((curveSetoid _ _).symm hcurve)).trans hw
  rcases w with z | ⟨j, v⟩
  · exact hfree (Sum.inl z) rfl
  · cases j using Fin.cases with
    | zero =>
      rcases v with q | ⟨c, p⟩
      · exact absurd hw (hq q)
      · exact absurd rfl (γ.2 _ hw)
    | succ j => exact hfree (Sum.inr ⟨j.succ, v⟩) rfl

include h in
theorem exists_seamIncl (γ : D.SeamLoop (withActive L' T)) :
    ∃ δ : D.SeamLoop (withActive L T), ∀ u,
      Quotient.mk _ (holeIncl h T u) = γ.1 ↔ Quotient.mk _ u = δ.1 := by
  obtain ⟨w, hw⟩ := Quotient.exists_rep γ.1
  obtain ⟨u₀, rfl, hu₀⟩ := D.exists_holeIncl_eq h T hw
  refine ⟨⟨Quotient.mk _ u₀, fun v hv hfix => ?_⟩, fun u => ⟨fun hu => ?_, fun hu => ?_⟩⟩
  · have hv' := D.onCurve_holeIncl h T ((D.holeFree_iff h T u₀).1 hu₀)
      ((curveSetoid _ _).symm (Quotient.exact hv))
    exact γ.2 _ ((Quotient.sound ((curveSetoid _ _).symm hv')).trans hw)
      ((holeIncl_seam h T v).symm.trans (congrArg _ hfix))
  · obtain ⟨v, hv, huv⟩ := D.exists_of_onCurve_holeIncl h T hu₀
      (Quotient.exact (hw.trans hu.symm))
    obtain rfl := holeIncl_injective h T hv
    exact Quotient.sound ((curveSetoid _ _).symm huv)
  · exact (Quotient.sound ((curveSetoid _ _).symm (D.onCurve_holeIncl h T
      ((D.holeFree_iff h T u₀).1 hu₀) ((curveSetoid _ _).symm (Quotient.exact hu))))).trans hw

/-- The closed curve of the first composite that a closed curve of the second one is. -/
noncomputable def seamIncl (γ : D.SeamLoop (withActive L' T)) : D.SeamLoop (withActive L T) :=
  (D.exists_seamIncl h T γ).choose

theorem mk_holeIncl_iff (γ : D.SeamLoop (withActive L' T)) (u : Place (withActive L T)) :
    Quotient.mk _ (holeIncl h T u) = γ.1 ↔ Quotient.mk _ u = (D.seamIncl h T γ).1 :=
  (D.exists_seamIncl h T γ).choose_spec u

theorem seamIncl_injective : Function.Injective (D.seamIncl h T) := by
  intro γ γ' he
  obtain ⟨w, hw⟩ := Quotient.exists_rep γ.1
  obtain ⟨u, rfl, -⟩ := D.exists_holeIncl_eq h T hw
  have := (D.mk_holeIncl_iff h T γ u).1 hw
  rw [he] at this
  exact Subtype.ext (hw.symm.trans ((D.mk_holeIncl_iff h T γ' u).2 this))

theorem mem_range_seamIncl (δ : D.SeamLoop (withActive L T))
    (hδ : ∀ q, Quotient.mk _ (holePlace T L q) ≠ δ.1) : δ ∈ Set.range (D.seamIncl h T) := by
  obtain ⟨u₀, hu₀⟩ := Quotient.exists_rep δ.1
  have hfree : D.HoleFree T u₀ := fun q hq => hδ q
    ((Quotient.sound ((curveSetoid _ _).symm hq)).trans hu₀)
  have hclosed : ∀ w, Quotient.mk _ w =
      (Quotient.mk _ (holeIncl h T u₀) : Quotient (curveSetoid (substArc_involutive
        D.toPlanarArcCode.toArcDiagram fun i => (withActive L' T i).arcs) substSeam_involutive)) →
      substSeam w ≠ w := by
    intro w hw hfix
    obtain ⟨v, rfl, hv⟩ := D.exists_of_onCurve_holeIncl h T hfree
      ((curveSetoid _ _).symm (Quotient.exact hw))
    exact δ.2 v ((Quotient.sound ((curveSetoid _ _).symm hv)).trans hu₀)
      (holeIncl_injective h T ((holeIncl_seam h T v).trans hfix))
  refine ⟨⟨_, hclosed⟩, Subtype.ext ?_⟩
  exact ((D.mk_holeIncl_iff h T ⟨_, hclosed⟩ u₀).1 rfl).symm.trans hu₀

variable {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- A closed curve without crossings of a piece, in the other composite. -/
def pieceLoopIncl : (Σ i, Fin (withActive L' T i).arcs.loops) →
    Σ i, Fin (withActive L T i).arcs.loops :=
  fun w => ⟨w.1, Fin.cases (motive := fun i => Fin (withActive L' T i).arcs.loops →
    Fin (withActive L T i).arcs.loops) (fun l => (Fin.cast h.loops' l).elim0) (fun _ => id)
      w.1 w.2⟩

/-- A free circle of the second composite, as one of the first. -/
noncomputable def circleIncl (n : Fin (D.composite (withActive L' T) J' ν' hJ').arcs.loops) :
    Fin (D.composite (withActive L T) J ν hJ).arcs.loops :=
  (D.loopKind (withActive L T) ν).symm
    (Sum.map (Sum.map id (pieceLoopIncl h T)) (D.seamIncl h T)
      (D.loopKind (withActive L' T) ν' n))

theorem circleIncl_arcLoopNumber (l : Fin D.toPlanarArcCode.toArcDiagram.loops) :
    D.circleIncl h T J ν hJ J' ν' hJ' (D.arcLoopNumber (withActive L' T) J' ν' hJ' l) =
      D.arcLoopNumber (withActive L T) J ν hJ l := by
  unfold circleIncl
  rw [D.loopKind_arcLoopNumber]
  refine (Equiv.symm_apply_eq _).2 ?_
  exact (D.loopKind_arcLoopNumber (withActive L T) J ν hJ l).symm

theorem circleIncl_pieceLoopNumber (j : Fin d) (l : Fin (T j).arcs.loops) :
    D.circleIncl h T J ν hJ J' ν' hJ' (D.pieceLoopNumber (withActive L' T) J' ν' hJ' j.succ l) =
      D.pieceLoopNumber (withActive L T) J ν hJ j.succ l := by
  unfold circleIncl
  erw [D.loopKind_pieceLoopNumber]
  refine (Equiv.symm_apply_eq _).2 ?_
  exact (D.loopKind_pieceLoopNumber (withActive L T) J ν hJ j.succ l).symm

theorem circleIncl_seamNumber (γ : D.SeamLoop (withActive L' T)) :
    D.circleIncl h T J ν hJ J' ν' hJ' (D.seamNumber (withActive L' T) J' ν' hJ' γ) =
      D.seamNumber (withActive L T) J ν hJ (D.seamIncl h T γ) := by
  unfold circleIncl
  rw [D.loopKind_seamNumber]
  refine (Equiv.symm_apply_eq _).2 ?_
  exact (D.loopKind_seamNumber (withActive L T) J ν hJ _).symm

theorem circleIncl_injective :
    Function.Injective (D.circleIncl h T J ν hJ J' ν' hJ') := by
  have hp : Function.Injective (pieceLoopIncl h T) := by
    rintro ⟨i, l⟩ ⟨i', l'⟩ he
    obtain rfl : i = i' := congrArg Sigma.fst he
    cases i using Fin.cases with
    | zero => exact (Fin.cast h.loops' l).elim0
    | succ j =>
      have he' : (⟨j.succ, l⟩ : Σ i, Fin (withActive L T i).arcs.loops) = ⟨j.succ, l'⟩ := he
      obtain ⟨-, hl⟩ := Sigma.mk.inj_iff.1 he'
      exact congrArg (Sigma.mk j.succ) (eq_of_heq hl)
  exact (D.loopKind (withActive L T) ν).symm.injective.comp
    (((Function.injective_id.sumMap hp).sumMap (D.seamIncl_injective h T)).comp
      (D.loopKind (withActive L' T) ν').injective)

/-- A free circle that is not one of the second composite runs through the hole. -/
theorem exists_hole_of_not_mem_range {n : Fin (D.composite (withActive L T) J ν hJ).arcs.loops}
    (hn : n ∉ Set.range (D.circleIncl h T J ν hJ J' ν' hJ')) :
    ∃ q, D.placePoint (withActive L T) J ν hJ (holePlace T L q) = Sum.inr n := by
  rcases D.exists_loop_cases (withActive L T) J ν hJ n with ⟨l, rfl⟩ | ⟨i, l, rfl⟩ | ⟨γ, rfl⟩
  · exact absurd ⟨_, D.circleIncl_arcLoopNumber h T J ν hJ J' ν' hJ' l⟩ hn
  · cases i using Fin.cases with
    | zero => exact (Fin.cast h.loops l).elim0
    | succ j => exact absurd ⟨_, D.circleIncl_pieceLoopNumber h T J ν hJ J' ν' hJ' j l⟩ hn
  · by_contra hq
    push Not at hq
    obtain ⟨γ', rfl⟩ := D.mem_range_seamIncl h T γ fun q hq' =>
      hq q ((D.placePoint_eq_seam_iff (withActive L T) J ν hJ _ γ).2 hq')
    exact hn ⟨_, D.circleIncl_seamNumber h T J ν hJ J' ν' hJ' γ'⟩

/-- The free circle at a place of the second composite is the free circle at it in the first. -/
theorem placePoint_holeIncl_inr_iff (u : Place (withActive L T))
    (n : Fin (D.composite (withActive L' T) J' ν' hJ').arcs.loops) :
    D.placePoint (withActive L' T) J' ν' hJ' (holeIncl h T u) = Sum.inr n ↔
      D.placePoint (withActive L T) J ν hJ u =
        Sum.inr (D.circleIncl h T J ν hJ J' ν' hJ' n) := by
  rcases D.exists_loop_cases (withActive L' T) J' ν' hJ' n with ⟨l, rfl⟩ | ⟨i, l, rfl⟩ | ⟨γ, rfl⟩
  · rw [circleIncl_arcLoopNumber]
    exact iff_of_false
      (D.placePoint_ne_inr_of_loop _ _ _ _ (D.loopKind_arcLoopNumber _ J' ν' hJ' l))
      (D.placePoint_ne_inr_of_loop _ _ _ _ (D.loopKind_arcLoopNumber _ J ν hJ l))
  · cases i using Fin.cases with
    | zero => exact (Fin.cast h.loops' l).elim0
    | succ j =>
      erw [circleIncl_pieceLoopNumber]
      exact iff_of_false
        (D.placePoint_ne_inr_of_loop _ _ _ _ (D.loopKind_pieceLoopNumber _ J' ν' hJ' j.succ l))
        (D.placePoint_ne_inr_of_loop _ _ _ _ (D.loopKind_pieceLoopNumber _ J ν hJ j.succ l))
  · rw [circleIncl_seamNumber, placePoint_eq_seam_iff, placePoint_eq_seam_iff]
    exact D.mk_holeIncl_iff h T γ u

/-- A slot outside the hole has its place outside. -/
theorem slotPlace_crossIncl (x : Fin (D.composite (withActive L T) J ν hJ).numCrossings × Fin 4) :
    D.slotPlace (withActive L' T) J' ν' hJ' (Prod.map (D.crossIncl h T J ν hJ J' ν' hJ') id x) =
      holeIncl h T (D.slotPlace (withActive L T) J ν hJ x) := by
  obtain ⟨i, c, p, rfl⟩ := D.exists_dart_eq (withActive L T) J ν hJ x
  cases i using Fin.cases with
  | zero => exact (h.noCrossing.false c).elim
  | succ j =>
    erw [← D.dartSlot_crossIncl h T J ν hJ J' ν' hJ', crossIncl_succ, slotPlace_dartSlot,
      slotPlace_dartSlot]
    rfl

/-- On the codes, the crossings of the hole are erased. -/
theorem isErasure_hole :
    (D.composite (withActive L' T) J' ν' hJ').linkCode.IsErasure
      (D.crossingsIn (withActive L' T) J' ν' hJ' {0})
      (D.composite (withActive L T) J ν hJ).linkCode.toUnorientedDiagram
      (D.crossIncl h T J ν hJ J' ν' hJ') := by
  refine ⟨(D.strictMono_crossIncl h T J ν hJ J' ν' hJ').injective,
    D.mem_range_crossIncl_iff h T J ν hJ J' ν' hJ', fun x => ?_,
    D.numComponents_hole h T J ν hJ J' ν' hJ'⟩
  refine (Canon.UnorientedDiagram.mem_closureUnder_passThrough_iff _ _).2 ?_
  have h1 : D.PlaceRel (withActive L T) {0} (D.slotPlace (withActive L T) J ν hJ x)
      (D.slotPlace (withActive L T) J ν hJ
        ((D.composite (withActive L T) J ν hJ).linkCode.edge x)) :=
    (D.placeRel_slotPlace_iff (withActive L T) J ν hJ {0} _ _).2 (.rel _ _ (.inl rfl))
  have h2 := D.placeRel_holeIncl h T (Finset.mem_singleton_self _) h1
  erw [← D.slotPlace_crossIncl h T J ν hJ J' ν' hJ',
    ← D.slotPlace_crossIncl h T J ν hJ J' ν' hJ'] at h2
  exact (D.placeRel_slotPlace_iff (withActive L' T) J' ν' hJ' {0} _ _).1 h2

/-- In a state that smooths the strands of the hole as `L` does, arcs of the first composite lie
on loops of the second. -/
theorem placeLoop_holeIncl_congr (a' : (D.composite (withActive L' T) J' ν' hJ').State)
    (hsm : ∀ q q', L.arcs.pair (Sum.inl q) = Sum.inl q' →
      (L'.smoothing (pieceState (withActive L' T) a' 0)).pair q = q')
    {u v : Place (withActive L T)} (huv : D.OnCurve (withActive L T) u v) :
    D.placeLoop (withActive L' T) J' ν' hJ' a' (holeIncl h T u) =
      D.placeLoop (withActive L' T) J' ν' hJ' a' (holeIncl h T v) := by
  replace huv := (curveSetoid_iff_eqvGen _ _ u v).1 huv
  induction huv with
  | rel a b hab =>
    rcases hab with rfl | rfl
    · by_cases ha : ∀ q, a ≠ holePlace T L q
      · rw [D.holeIncl_arc h T ha]
        exact D.placeLoop_congr (withActive L' T) J' ν' hJ' a'
          ((curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inl rfl)))
      · push Not at ha
        obtain ⟨q, rfl⟩ := ha
        show D.placeLoop (withActive L' T) J' ν' hJ' a' (holePlace T L' q) =
          D.placeLoop (withActive L' T) J' ν' hJ' a'
            (Sum.inr ⟨0, holeEnd h T 0 (L.arcs.pair (Sum.inl q))⟩)
        rcases hq : L.arcs.pair (Sum.inl q) with q' | ⟨c, p⟩
        · have hc := L'.toTangleDiagram.smoothingCurve_pair (pieceState (withActive L' T) a' 0) q
          rw [show (L'.toTangleDiagram.smoothing (pieceState (withActive L' T) a' 0)).pair q = q'
            from hsm q q' hq] at hc
          exact D.placeLoop_smoothingCurve (withActive L' T) J' ν' hJ' a' 0 hc
        · exact (h.noCrossing.false c).elim
    · rw [holeIncl_seam h T a]
      exact D.placeLoop_congr (withActive L' T) J' ν' hJ' a'
        ((curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inr rfl)))
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

section Relations

/-- The dart relation of a step in the hole. -/
theorem actDart_hole_iff (x : Fin (D.composite (withActive L T) J ν hJ).numCrossings × ZMod 4)
    (y : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings × ZMod 4) :
    actDart L L' T x y ↔ y.1 = D.crossIncl h T J ν hJ J' ν' hJ' x.1 ∧ y.2 = x.2 := by
  constructor
  · rintro (⟨j, c, hx, hy, hp⟩ | ⟨c, c', -⟩)
    · refine ⟨?_, hp⟩
      have hx' : x.1 = finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (pieces L T i).numCrossings) :=
        Fin.ext hx
      rw [hx']
      exact (Fin.ext hy).trans (D.crossIncl_succ h T J ν hJ J' ν' hJ' j c).symm
    · exact (h.noCrossing.false c).elim
  · rintro ⟨hy, hp⟩
    obtain ⟨j, c, hc⟩ := D.exists_succ_eq h T J ν hJ x.1
    refine .inl ⟨j, c, congrArg Fin.val hc.symm, ?_, hp⟩
    rw [hy, ← hc, crossIncl_succ]

/-- The same for the step backwards. -/
theorem actDart_hole_back_iff
    (x : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings × ZMod 4)
    (y : Fin (D.composite (withActive L T) J ν hJ).numCrossings × ZMod 4) :
    actDart L' L T x y ↔ x.1 = D.crossIncl h T J ν hJ J' ν' hJ' y.1 ∧ y.2 = x.2 := by
  constructor
  · rintro (⟨j, c, hx, hy, hp⟩ | ⟨c', c, -⟩)
    · refine ⟨?_, hp⟩
      have hy' : y.1 = finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (pieces L T i).numCrossings) :=
        Fin.ext hy
      rw [hy']
      exact (Fin.ext hx).trans (D.crossIncl_succ h T J ν hJ J' ν' hJ' j c).symm
    · exact (h.noCrossing.false c).elim
  · rintro ⟨hx, hp⟩
    obtain ⟨j, c, hc⟩ := D.exists_succ_eq h T J ν hJ y.1
    refine .inl ⟨j, c, ?_, congrArg Fin.val hc.symm, hp⟩
    rw [hx, ← hc, crossIncl_succ]

omit J' ν' hJ' in
theorem val_seamNumber (q : Fin (Fintype.card (D.SeamLoop (withActive L T))))
    {n : Fin (D.composite (withActive L T) J ν hJ).arcs.loops}
    (hn : (n : ℕ) = D.toPlanarArcCode.toArcDiagram.loops +
      (∑ i, (withActive L T i).arcs.loops) + q) :
    n = D.seamNumber (withActive L T) J ν hJ (ν q) := by
  refine Fin.ext (hn.trans ?_)
  rw [seamNumber, Equiv.symm_apply_apply]
  rfl

/-- The circle relation of a step in the hole. -/
theorem actLoop_hole_iff (n : Fin (D.composite (withActive L T) J ν hJ).arcs.loops)
    (n' : Fin (D.composite (withActive L' T) J' ν' hJ').arcs.loops) :
    actLoop D.toPlanarArcCode.toArcDiagram L L' T ν ν' n n' ↔
      n = D.circleIncl h T J ν hJ J' ν' hJ' n' := by
  constructor
  · rintro (⟨hn, hn'⟩ | ⟨j, l, hn, hn'⟩ | ⟨q, q', z, hn, hn', hz, hz', -⟩)
    · rw [show n' = D.arcLoopNumber (withActive L' T) J' ν' hJ' ⟨n, hn⟩ from Fin.ext hn',
        circleIncl_arcLoopNumber]
      rfl
    · rw [show n' = D.pieceLoopNumber (withActive L' T) J' ν' hJ' j.succ l from Fin.ext hn',
        circleIncl_pieceLoopNumber]
      exact Fin.ext hn
    · rw [D.val_seamNumber T J ν hJ q hn, D.val_seamNumber T J' ν' hJ' q' hn',
        circleIncl_seamNumber]
      exact congrArg _ (Subtype.ext (hz.symm.trans
        ((D.mk_holeIncl_iff h T (ν' q') (Sum.inl z)).1 hz')))
  · rintro rfl
    rcases D.exists_loop_cases (withActive L' T) J' ν' hJ' n' with ⟨l, rfl⟩ | ⟨i, l, rfl⟩ | ⟨γ, rfl⟩
    · rw [circleIncl_arcLoopNumber]
      exact .inl ⟨l.2, rfl⟩
    · cases i using Fin.cases with
      | zero => exact (Fin.cast h.loops' l).elim0
      | succ j =>
        erw [circleIncl_pieceLoopNumber]
        exact .inr (.inl ⟨j, l, rfl, rfl⟩)
    · rw [circleIncl_seamNumber]
      obtain ⟨z, hz⟩ := exists_mk_inl_eq_of_substLoop D.toPlanarArcCode.toArcDiagram _ γ
      refine .inr (.inr ⟨ν.symm (D.seamIncl h T γ), ν'.symm γ, z, rfl, rfl, ?_, ?_, fun p hp => ?_⟩)
      · rw [Equiv.apply_symm_apply]
        exact (D.mk_holeIncl_iff h T γ (Sum.inl z)).1 hz
      · rw [Equiv.apply_symm_apply]
        exact hz
      · rw [Equiv.apply_symm_apply] at hp
        obtain ⟨c, e, hce⟩ := h.pair_end p
        have hp' := (D.mk_holeIncl_iff h T γ (Sum.inl (Sum.inr ⟨0, p⟩))).2 hp
        refine γ.2 (Sum.inr ⟨0, Sum.inr ⟨c, e⟩⟩) (Eq.trans (Quotient.sound ?_) hp') rfl
        refine (curveSetoid _ _).symm ((curveSetoid_iff_eqvGen _ _ _ _).2
          (.trans _ (holePlace T L' p) _ (.rel _ _ (.inr rfl)) (.rel _ _ (.inl ?_))))
        exact congrArg (fun v => (Sum.inr ⟨0, v⟩ : Place (withActive L' T))) hce.symm

/-- The same for the step backwards. -/
theorem actLoop_hole_back_iff (n' : Fin (D.composite (withActive L' T) J' ν' hJ').arcs.loops)
    (n : Fin (D.composite (withActive L T) J ν hJ).arcs.loops) :
    actLoop D.toPlanarArcCode.toArcDiagram L' L T ν' ν n' n ↔
      n = D.circleIncl h T J ν hJ J' ν' hJ' n' := by
  constructor
  · rintro (⟨hn', hn⟩ | ⟨j, l, hn', hn⟩ | ⟨q', q, z, hn', hn, hz', hz, -⟩)
    · rw [show n' = D.arcLoopNumber (withActive L' T) J' ν' hJ' ⟨n', hn'⟩ from rfl,
        circleIncl_arcLoopNumber]
      exact Fin.ext hn
    · rw [show n' = D.pieceLoopNumber (withActive L' T) J' ν' hJ' j.succ l from Fin.ext hn',
        circleIncl_pieceLoopNumber]
      exact Fin.ext hn
    · rw [D.val_seamNumber T J ν hJ q hn, D.val_seamNumber T J' ν' hJ' q' hn',
        circleIncl_seamNumber]
      exact congrArg _ (Subtype.ext (hz.symm.trans
        ((D.mk_holeIncl_iff h T (ν' q') (Sum.inl z)).1 hz')))
  · intro hn
    rcases (D.actLoop_hole_iff h T J ν hJ J' ν' hJ' n n').2 hn with
      ⟨h1, h2⟩ | ⟨j, l, h1, h2⟩ | ⟨q, q', z, h1, h2, hz, hz', -⟩
    · exact .inl ⟨h2 ▸ h1, h2.symm⟩
    · exact .inr (.inl ⟨j, l, h2, h1⟩)
    · refine .inr (.inr ⟨q', q, z, h2, h1, hz', hz, fun p hp => ?_⟩)
      obtain ⟨c, e, hce⟩ := h.pair_end p
      refine (ν' q').2 (Sum.inr ⟨0, Sum.inr ⟨c, e⟩⟩) (Eq.trans (Quotient.sound ?_) hp) rfl
      refine (curveSetoid _ _).symm ((curveSetoid_iff_eqvGen _ _ _ _).2
        (.trans _ (holePlace T L' p) _ (.rel _ _ (.inr rfl)) (.rel _ _ (.inl ?_))))
      exact congrArg (fun v => (Sum.inr ⟨0, v⟩ : Place (withActive L' T))) hce.symm

omit J' ν' hJ' in
theorem dartPoint_slotDart (y : Fin (D.composite (withActive L T) J ν hJ).numCrossings × Fin 4) :
    ArcDiagram.dartPoint (pieces L T)
        ((OrientedTangleDiagram.toPD (D.composite (withActive L T) J ν hJ)).slotDart
          (OrientedTangleDiagram.toOrientation (D.composite (withActive L T) J ν hJ)) y) =
      D.slotPlace (withActive L T) J ν hJ y :=
  rfl

/-- A free circle through the hole is tied to the slots on the component it has come to lie
on. -/
theorem loopOnStrand_hole_iff (n : Fin (D.composite (withActive L T) J ν hJ).arcs.loops)
    (y : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings × Fin 4) :
    D.toPlanarArcCode.toArcDiagram.LoopOnStrand (pieces L T) (pieces L' T) ν true n
        ((OrientedTangleDiagram.toPD (D.composite (withActive L' T) J' ν' hJ')).slotDart
          (OrientedTangleDiagram.toOrientation (D.composite (withActive L' T) J' ν' hJ')) y) ↔
      ∃ u, D.placePoint (withActive L T) J ν hJ u = Sum.inr n ∧
        SameThrough (D.composite (withActive L' T) J' ν' hJ').linkCode.toUnorientedDiagram
          Finset.univ (D.placePoint (withActive L' T) J' ν' hJ' (holeIncl h T u)) (Sum.inl y) := by
  have hbridge : ∀ u, D.PlaceRel (withActive L' T) Finset.univ (holeIncl h T u)
      (D.slotPlace (withActive L' T) J' ν' hJ' y) ↔
      SameThrough (D.composite (withActive L' T) J' ν' hJ').linkCode.toUnorientedDiagram
          Finset.univ (D.placePoint (withActive L' T) J' ν' hJ' (holeIncl h T u)) (Sum.inl y) := by
    intro u
    rw [D.placeRel_iff (withActive L' T) J' ν' hJ', crossingsIn_univ]
    exact ⟨fun hh => hh.trans (D.sameThrough_slotPlace (withActive L' T) J' ν' hJ' y _),
      fun hh => hh.trans (D.sameThrough_slotPlace (withActive L' T) J' ν' hJ' y _).symm⟩
  constructor
  · rintro ⟨q, z, hn, hz, hstrand⟩
    refine ⟨Sum.inl z, ?_, (hbridge _).1 ((D.onStrand_iff_placeRel (withActive L' T) _ _).1
      hstrand)⟩
    rw [D.val_seamNumber T J ν hJ q hn]
    exact (D.placePoint_eq_seam_iff (withActive L T) J ν hJ _ _).2 hz
  · rintro ⟨u, hu, hh⟩
    obtain ⟨γ, rfl⟩ := D.exists_seam_of_placePoint_eq_inr (withActive L T) J ν hJ hu
    obtain ⟨z, hz⟩ := exists_mk_inl_eq_of_substLoop D.toPlanarArcCode.toArcDiagram _ γ
    have huz : D.OnCurve (withActive L T) (Sum.inl z) u := Quotient.exact (hz.trans
      ((D.placePoint_eq_seam_iff (withActive L T) J ν hJ u γ).1 hu).symm)
    refine ⟨ν.symm γ, z, rfl, (hz.trans (by rw [Equiv.apply_symm_apply])), ?_⟩
    exact (D.onStrand_iff_placeRel (withActive L' T) _ _).2 (.trans _ _ _
      (D.placeRel_holeIncl h T (Finset.mem_univ _) (D.placeRel_of_curve huz))
      ((hbridge u).2 hh))

include h in
/-- No free circle comes off a strand when the hole loses its crossings backwards. -/
theorem not_loopOnStrand_hole_back
    (n : Fin (D.composite (withActive L' T) J' ν' hJ').arcs.loops)
    (x : Fin (D.composite (withActive L T) J ν hJ).numCrossings × Fin 4) :
    ¬ D.toPlanarArcCode.toArcDiagram.LoopOnStrand (pieces L' T) (pieces L T) ν' true n
        ((OrientedTangleDiagram.toPD (D.composite (withActive L T) J ν hJ)).slotDart
          (OrientedTangleDiagram.toOrientation (D.composite (withActive L T) J ν hJ)) x) := by
  rintro ⟨q, z, hn, hz, hstrand⟩
  have h1 := (D.onStrand_iff_placeRel (withActive L T) _ _).1 hstrand
  rw [D.placeRel_iff (withActive L T) J ν hJ, crossingsIn_univ] at h1
  have h2 := h1.trans (D.sameThrough_slotPlace (withActive L T) J ν hJ x _)
  have hz' : D.placePoint (withActive L' T) J' ν' hJ' (holeIncl h T (Sum.inl z)) =
      Sum.inr (D.seamNumber (withActive L' T) J' ν' hJ' (ν' q)) :=
    (D.placePoint_eq_seam_iff (withActive L' T) J' ν' hJ' _ _).2 hz
  rw [(D.placePoint_holeIncl_inr_iff h T J ν hJ J' ν' hJ' _ _).1 hz'] at h2
  rcases h2 with e | ⟨_, _, e, -⟩ <;> exact Sum.inr_ne_inl e

end Relations

end BarNatan.OrientedPlanarArcCode
