/-
Local strands of a third move on the codes and in the disk.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ActJoins
import Canon.Bridge.Proofs.BarNatan.TriangleStep
import Canon.Bridge.Proofs.BarNatan.CompositeSlots
import Canon.ClarkMorrisonWalker.MoveThree
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.MoveMaps

/-!
# Local strands at an interaction

Where the two diagrams in the hole differ by a renaming of darts that carries arcs to arcs, seams
stay on local strands of the codes, the outer points being joined to their renamed points, exactly
when they stay on the strands of the two smoothed pictures glued along the ends of the disk.

## Main results

* `ClarkMorrisonWalker.eqvGen_localStep_iff`: local strands on the codes and in the disk.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ClarkMorrisonWalker

open BarNatan BarNatan.ArcDiagram BarNatan.OrientedPlanarArcCode
open Canon.LinkHomology (MarkedPoint)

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

/-- The slot of a dart in the hole. -/
abbrev holeSlot (x : Σ _ : Fin L.numCrossings, Fin 4) :
    Fin (D.composite (withActive L T) J ν hJ).numCrossings × Fin 4 :=
  D.slotOf (withActive L T) J ν hJ ⟨0, x⟩

/-- The crossings in the hole. -/
def holeCrossings : Set (Fin (D.composite (withActive L T) J ν hJ).numCrossings) :=
  Set.range fun c => finSigmaFinEquiv (⟨0, c⟩ : Σ i, Fin (withActive L T i).numCrossings)

/-- The outer points, each joined to its renamed point. -/
def outerJoin :
    Canon.ClarkMorrisonWalker.EndPoint (D.composite (withActive L T) J ν hJ).linkCode
        (D.composite (withActive L' T) J' ν' hJ').linkCode →
      Canon.ClarkMorrisonWalker.EndPoint (D.composite (withActive L T) J ν hJ).linkCode
        (D.composite (withActive L' T) J' ν' hJ').linkCode → Prop :=
  fun p q => ∃ u,
    (∀ x, u = D.holePoint T J ν hJ x → ∃ k, L.arcs.pair (Sum.inr x) = Sum.inl k) ∧
    p = Sum.inl u ∧ q = Sum.inr (D.actPoint φ φ.dart T J ν hJ J' ν' hJ' u)

theorem exists_holeSlot_eq
    {z : Fin (D.composite (withActive L T) J ν hJ).numCrossings × Fin 4}
    (hz : z.1 ∈ holeCrossings D T J ν hJ) : ∃ x, z = holeSlot D T J ν hJ x := by
  obtain ⟨c, hc⟩ := hz
  obtain ⟨⟨i, w⟩, rfl⟩ := D.slotOf_surjective (withActive L T) J ν hJ z
  have e : (⟨i, w.1⟩ : Σ i, Fin (withActive L T i).numCrossings) = ⟨0, c⟩ :=
    finSigmaFinEquiv.injective (Eq.symm hc)
  obtain rfl : i = 0 := congrArg Sigma.fst e
  exact ⟨w, rfl⟩

theorem holeSlot_fst_mem (x : Σ _ : Fin L.numCrossings, Fin 4) :
    (holeSlot D T J ν hJ x).1 ∈ holeCrossings D T J ν hJ :=
  ⟨x.1, rfl⟩

theorem holeSlot_injective : Function.Injective (holeSlot D T J ν hJ) := fun _ _ e =>
  eq_of_heq (Sigma.mk.inj (D.slotOf_injective (withActive L T) J ν hJ e)).2

/-- The partner of a slot in the hole at a state is that of its dart in the local smoothing. -/
theorem smoothPartner_holeSlot (a : (D.composite (withActive L T) J ν hJ).State)
    (x : Σ _ : Fin L.numCrossings, Fin 4) :
    (D.composite (withActive L T) J ν hJ).linkCode.smoothPartner
        ((D.composite (withActive L T) J ν hJ).stateSet a) (holeSlot D T J ν hJ x) =
      holeSlot D T J ν hJ ⟨x.1, (crossingSmoothing (L.oddOver x.1)
        (pieceState (withActive L T) a 0 x.1)).pair x.2⟩ := by
  have h := Sum.inl_injective ((D.composite (withActive L T) J ν hJ).smoothPartner_dartPlace a
    (finSigmaFinEquiv (⟨0, x.1⟩ : Σ i, Fin (withActive L T i).numCrossings)) x.2)
  refine h.trans ?_
  have ho : (D.composite (withActive L T) J ν hJ).oddOver
      (finSigmaFinEquiv (⟨0, x.1⟩ : Σ i, Fin (withActive L T i).numCrossings)) =
        L.oddOver x.1 := by
    show (fun y : Σ i, Fin (withActive L T i).numCrossings => (withActive L T y.1).oddOver y.2)
      (finSigmaFinEquiv.symm (finSigmaFinEquiv
        (⟨0, x.1⟩ : Σ i, Fin (withActive L T i).numCrossings))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  rw [ho]
  rfl

/-- The edge of an inner dart. -/
theorem edge_holeSlot {x y : Σ _ : Fin L.numCrossings, Fin 4}
    (h : L.arcs.pair (Sum.inr x) = Sum.inr y) :
    (D.composite (withActive L T) J ν hJ).linkCode.edge (holeSlot D T J ν hJ x) =
      holeSlot D T J ν hJ y :=
  D.edge_slotOf (withActive L T) J ν hJ (composite_pair_active D T h)

include φ in
/-- Two slots are joined only if the first is outer or off the hole and the second its image. -/
theorem outerJoin_holeSlot_iff {p q}
    (hpq : outerJoin D φ T J ν hJ J' ν' hJ' (Sum.inl (Sum.inl p)) (Sum.inr (Sum.inl q))) :
    ∀ y, q = holeSlot D T J' ν' hJ' y → ∃ x k, p = holeSlot D T J ν hJ x ∧
      L.arcs.pair (Sum.inr x) = Sum.inl k ∧ φ.dart x = y := by
  obtain ⟨u, hu, hp, hq⟩ := hpq
  obtain rfl := Sum.inl_injective hp
  obtain ⟨⟨i, w⟩, rfl⟩ := D.slotOf_surjective (withActive L T) J ν hJ p
  intro y hy
  have he := (D.actPoint_dartSlot φ φ.dart T J ν hJ J' ν' hJ' i w.1 w.2)
  have h' := Sum.inl_injective ((Sum.inr_injective hq).trans he)
  have e := D.slotOf_injective (withActive L' T) J' ν' hJ'
    (a₁ := ⟨0, y⟩) (a₂ := ⟨i, pieceDart φ.dart T i w⟩) (hy.symm.trans h')
  obtain ⟨rfl, e'⟩ := Sigma.mk.inj e
  obtain ⟨k, hk⟩ := hu w rfl
  exact ⟨w, k, rfl, hk, (eq_of_heq e').symm⟩

include φ in
/-- An outer dart is joined to its image. -/
theorem outerJoin_holeSlot {x : Σ _ : Fin L.numCrossings, Fin 4} {k}
    (h : L.arcs.pair (Sum.inr x) = Sum.inl k) :
    outerJoin D φ T J ν hJ J' ν' hJ' (Sum.inl (Sum.inl (holeSlot D T J ν hJ x)))
      (Sum.inr (Sum.inl (holeSlot D T J' ν' hJ' (φ.dart x)))) :=
  ⟨Sum.inl (holeSlot D T J ν hJ x), fun x' e => by
      obtain rfl := holeSlot_injective D T J ν hJ (Sum.inl_injective e)
      exact ⟨k, h⟩,
    rfl, congrArg Sum.inr (D.actPoint_holePoint φ φ.dart T J ν hJ J' ν' hJ' x).symm⟩

variable (a : (D.composite (withActive L T) J ν hJ).State)
  (a' : (D.composite (withActive L' T) J' ν' hJ').State)

/-- The step along local strands on the codes. -/
abbrev CodeStep :
    (Fin (D.composite (withActive L T) J ν hJ).numCrossings × Fin 4) ⊕
        (Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings × Fin 4) →
      (Fin (D.composite (withActive L T) J ν hJ).numCrossings × Fin 4) ⊕
        (Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings × Fin 4) → Prop :=
  Canon.ClarkMorrisonWalker.LocalStep (holeCrossings D T J ν hJ) (holeCrossings D T J' ν' hJ')
    (outerJoin D φ T J ν hJ J' ν' hJ') ((D.composite (withActive L T) J ν hJ).stateSet a)
    ((D.composite (withActive L' T) J' ν' hJ').stateSet a')

/-- The step in the disk. -/
abbrev DiskStep : DiskPoint L L' → DiskPoint L L' → Prop :=
  StrandStep L L' (pieceState (withActive L T) a 0) (pieceState (withActive L' T) a' 0)

/-- A dart of the hole as a slot of a code. -/
abbrev holeSlots : (Σ _ : Fin L.numCrossings, Fin 4) ⊕ (Σ _ : Fin L'.numCrossings, Fin 4) →
    (Fin (D.composite (withActive L T) J ν hJ).numCrossings × Fin 4) ⊕
      (Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings × Fin 4) :=
  Sum.map (holeSlot D T J ν hJ) (holeSlot D T J' ν' hJ')

variable (hend : ∀ q, ∃ x, L.arcs.pair (Sum.inl q) = Sum.inr x)

include φ in
/-- A step along a local strand is a strand of the disk. -/
theorem diskStep_of_codeStep {s t}
    (h : CodeStep D φ T J ν hJ J' ν' hJ' a a' s t) :
    ∃ x y, s = holeSlots D T J ν hJ J' ν' hJ' x ∧ t = holeSlots D T J ν hJ J' ν' hJ' y ∧
      Relation.EqvGen (DiskStep D T J ν hJ J' ν' hJ' a a')
        (Sum.map Sum.inr Sum.inr x) (Sum.map Sum.inr Sum.inr y) := by
  rcases s with p | p <;> rcases t with q | q
  · obtain ⟨hp, hq⟩ := h
    obtain ⟨x, rfl⟩ := exists_holeSlot_eq D T J ν hJ hp
    rcases hq with rfl | ⟨hno, rfl⟩
    · exact ⟨.inl x, .inl _, rfl, congrArg Sum.inl (smoothPartner_holeSlot D T J ν hJ a x),
        .rel _ _ (.smooth x.1 x.2)⟩
    · rcases hx : L.arcs.pair (Sum.inr x) with k | y
      · exact absurd (outerJoin_holeSlot D φ T J ν hJ J' ν' hJ' hx) (hno _)
      · refine ⟨.inl x, .inl y, rfl, congrArg Sum.inl (edge_holeSlot D T J ν hJ hx), ?_⟩
        have hstep : DiskStep D T J ν hJ J' ν' hJ' a a' (Sum.inl (Sum.inr x))
            (Sum.inl (L.arcs.pair (Sum.inr x))) := StrandStep.arc _
        rw [hx] at hstep
        exact .rel _ _ hstep
  · obtain ⟨hp, hj⟩ := h
    obtain ⟨x, rfl⟩ := exists_holeSlot_eq D T J ν hJ hp
    obtain ⟨u, hu, hp', hq⟩ := hj
    obtain rfl := Sum.inl_injective hp'
    obtain ⟨k, hk⟩ := hu x rfl
    have e : q = holeSlot D T J' ν' hJ' (φ.dart x) := Sum.inl_injective
      ((Sum.inr_injective hq).trans (D.actPoint_holePoint φ φ.dart T J ν hJ J' ν' hJ' x))
    refine ⟨.inl x, .inr (φ.dart x), rfl, congrArg Sum.inr e, ?_⟩
    have hk' := φ.pair_map (Sum.inr x)
    rw [hk] at hk'
    have h₁ : DiskStep D T J ν hJ J' ν' hJ' a a' (Sum.inl (Sum.inr x))
        (Sum.inl (L.arcs.pair (Sum.inr x))) := StrandStep.arc _
    have h₂ : DiskStep D T J ν hJ J' ν' hJ' a a' (Sum.inr (Sum.inr (φ.dart x)))
        (Sum.inr (L'.arcs.pair (Sum.inr (φ.dart x)))) := StrandStep.arc' _
    rw [hk] at h₁
    rw [Sum.map_inr, Sum.map_inl, id_eq] at hk'
    rw [hk'] at h₂
    exact (Relation.EqvGen.rel _ _ h₁).trans _ _ _
      ((Relation.EqvGen.rel _ _ (StrandStep.glue k)).trans _ _ _ (.symm _ _ (.rel _ _ h₂)))
  · exact h.elim
  · obtain ⟨hp, hq⟩ := h
    obtain ⟨x, rfl⟩ := exists_holeSlot_eq D T J' ν' hJ' hp
    rcases hq with rfl | ⟨hno, rfl⟩
    · exact ⟨.inr x, .inr _, rfl, congrArg Sum.inr (smoothPartner_holeSlot D T J' ν' hJ' a' x),
        .rel _ _ (.smooth' x.1 x.2)⟩
    · rcases hx : L'.arcs.pair (Sum.inr x) with k | y
      · obtain ⟨w, rfl⟩ := φ.dart.surjective x
        have hw := φ.pair_map (Sum.inr w)
        rw [Sum.map_inr, hx] at hw
        rcases hk : L.arcs.pair (Sum.inr w) with k' | z
        · exact absurd (outerJoin_holeSlot D φ T J ν hJ J' ν' hJ' hk) (hno _)
        · rw [hk] at hw
          exact absurd hw Sum.inl_ne_inr
      · refine ⟨.inr x, .inr y, rfl, congrArg Sum.inr (edge_holeSlot D T J' ν' hJ' hx), ?_⟩
        have hstep : DiskStep D T J ν hJ J' ν' hJ' a a' (Sum.inr (Sum.inr x))
            (Sum.inr (L'.arcs.pair (Sum.inr x))) := StrandStep.arc' _
        rw [hx] at hstep
        exact .rel _ _ hstep

include hend in
/-- A point of the disk read at a slot. -/
def slotAt : DiskPoint L L' →
    (Fin (D.composite (withActive L T) J ν hJ).numCrossings × Fin 4) ⊕
      (Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings × Fin 4) :=
  Sum.elim
    (fun z => .inl (holeSlot D T J ν hJ (Sum.elim (fun q => (hend q).choose) id z)))
    (fun z => .inr (holeSlot D T J' ν' hJ'
      (Sum.elim (fun q => φ.dart (hend q).choose) id z)))

include φ hend in
/-- A step in the disk follows local strands. -/
theorem codeStep_of_diskStep {s t} (h : DiskStep D T J ν hJ J' ν' hJ' a a' s t) :
    Relation.EqvGen (CodeStep D φ T J ν hJ J' ν' hJ' a a')
      (slotAt D φ T J ν hJ J' ν' hJ' hend s) (slotAt D φ T J ν hJ J' ν' hJ' hend t) := by
  have hout : ∀ q x, L.arcs.pair (Sum.inr x) = Sum.inl q → (hend q).choose = x := fun q x hx =>
    Sum.inr_injective ((hend q).choose_spec.symm.trans
      (by rw [← hx, L.arcs.pair_pair]))
  rcases h with ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩ | ⟨c, p, rfl, rfl⟩ | ⟨c, p, rfl, rfl⟩ | ⟨q, rfl, rfl⟩
  ·
    rcases z with q | x
    · obtain ⟨x, hx⟩ : ∃ x, L.arcs.pair (Sum.inl q) = Sum.inr x := hend q
      have e : (hend q).choose = x := Sum.inr_injective ((hend q).choose_spec.symm.trans hx)
      have hs : slotAt D φ T J ν hJ J' ν' hJ' hend (Sum.inl (Sum.inl q)) =
          slotAt D φ T J ν hJ J' ν' hJ' hend (Sum.inl (Sum.inr x)) :=
        congrArg (fun w => Sum.inl (holeSlot D T J ν hJ w)) e
      rw [hx, hs]
      exact .refl _
    · rcases hx : L.arcs.pair (Sum.inr x) with q | y
      · have hs : slotAt D φ T J ν hJ J' ν' hJ' hend (Sum.inl (Sum.inl q)) =
            slotAt D φ T J ν hJ J' ν' hJ' hend (Sum.inl (Sum.inr x)) :=
          congrArg (fun w => Sum.inl (holeSlot D T J ν hJ w)) (hout q x hx)
        rw [hs]
        exact .refl _
      · refine .rel _ _ ⟨holeSlot_fst_mem D T J ν hJ x, .inr ⟨?_, ?_⟩⟩
        · rintro (p | p) ⟨u, hu, hp, hq⟩
          · exact Sum.inl_ne_inr hq
          · obtain ⟨k, hk⟩ := hu x (Sum.inl_injective hp).symm
            rw [hx] at hk
            exact Sum.inr_ne_inl hk
        · exact (edge_holeSlot D T J ν hJ hx).symm
  ·
    rcases z with q | x
    · have hq := φ.pair_map (Sum.inl q)
      rw [(hend q).choose_spec] at hq
      simp only [Sum.map_inl, id_eq, Sum.map_inr] at hq
      rw [hq]
      exact .refl _
    · obtain ⟨w, rfl⟩ := φ.dart.surjective x
      have hw := φ.pair_map (Sum.inr w)
      rw [Sum.map_inr] at hw
      rcases hk : L.arcs.pair (Sum.inr w) with q | y
      · rw [hk] at hw
        simp only [Sum.map_inl, id_eq] at hw
        have hs : slotAt D φ T J ν hJ J' ν' hJ' hend (Sum.inr (Sum.inl q)) =
            slotAt D φ T J ν hJ J' ν' hJ' hend (Sum.inr (Sum.inr (φ.dart w))) :=
          congrArg (fun z => Sum.inr (holeSlot D T J' ν' hJ' (φ.dart z))) (hout q w hk)
        rw [hw, hs]
        exact .refl _
      · rw [hk] at hw
        simp only [Sum.map_inr] at hw
        simp only [slotAt, hw, Sum.elim_inr, id_eq]
        refine .rel _ _ ⟨holeSlot_fst_mem D T J' ν' hJ' _, .inr ⟨?_, ?_⟩⟩
        · rintro p hp
          rcases p with (p | n) | p
          · obtain ⟨v, k, rfl, hv, e⟩ :=
              outerJoin_holeSlot_iff D φ T J ν hJ J' ν' hJ' hp _ rfl
            rw [φ.dart.injective e, hk] at hv
            exact Sum.inr_ne_inl hv
          · obtain ⟨u, -, hu, hq⟩ := hp
            obtain rfl := Sum.inl_injective hu
            exact Sum.inl_ne_inr (Sum.inr_injective hq)
          · obtain ⟨u, -, hu, -⟩ := hp
            exact Sum.inr_ne_inl hu
        · exact (edge_holeSlot D T J' ν' hJ' hw).symm
  ·
    exact .rel _ _ ⟨holeSlot_fst_mem D T J ν hJ _,
      .inl (smoothPartner_holeSlot D T J ν hJ a ⟨c, p⟩).symm⟩
  ·
    exact .rel _ _ ⟨holeSlot_fst_mem D T J' ν' hJ' _,
      .inl (smoothPartner_holeSlot D T J' ν' hJ' a' ⟨c, p⟩).symm⟩
  ·
    exact .rel _ _ ⟨holeSlot_fst_mem D T J ν hJ _, outerJoin_holeSlot D φ T J ν hJ J' ν' hJ'
      (by rw [← (hend q).choose_spec, L.arcs.pair_pair] :
        L.arcs.pair (Sum.inr (hend q).choose) = Sum.inl q)⟩

include φ hend in
/-- **The local strands on the codes are the strands in the disk.** -/
theorem eqvGen_localStep_iff
    (x y : (Σ _ : Fin L.numCrossings, Fin 4) ⊕ (Σ _ : Fin L'.numCrossings, Fin 4)) :
    Relation.EqvGen (CodeStep D φ T J ν hJ J' ν' hJ' a a')
        (holeSlots D T J ν hJ J' ν' hJ' x) (holeSlots D T J ν hJ J' ν' hJ' y) ↔
      Relation.EqvGen (DiskStep D T J ν hJ J' ν' hJ' a a')
        (Sum.map Sum.inr Sum.inr x) (Sum.map Sum.inr Sum.inr y) := by
  have hinj : Function.Injective (holeSlots D T J ν hJ J' ν' hJ') :=
    (holeSlot_injective D T J ν hJ).sumMap (holeSlot_injective D T J' ν' hJ')
  constructor
  · suffices key : ∀ s t, Relation.EqvGen (CodeStep D φ T J ν hJ J' ν' hJ' a a') s t → s = t ∨
        ∃ x y, s = holeSlots D T J ν hJ J' ν' hJ' x ∧
          t = holeSlots D T J ν hJ J' ν' hJ' y ∧
          Relation.EqvGen (DiskStep D T J ν hJ J' ν' hJ' a a')
            (Sum.map Sum.inr Sum.inr x) (Sum.map Sum.inr Sum.inr y) by
      intro h
      rcases key _ _ h with e | ⟨x', y', hx, hy, h'⟩
      · rw [hinj e]
        exact .refl _
      · rw [hinj hx, hinj hy]
        exact h'
    intro s t h
    induction h with
    | rel s t h => exact .inr (diskStep_of_codeStep D φ T J ν hJ J' ν' hJ' a a' h)
    | refl => exact .inl rfl
    | symm _ _ _ ih =>
      rcases ih with e | ⟨x', y', hx, hy, h'⟩
      exacts [.inl e.symm, .inr ⟨y', x', hy, hx, .symm _ _ h'⟩]
    | trans _ _ _ _ _ ih ih' =>
      rcases ih with rfl | ⟨x', y', hx, hy, h'⟩
      · exact ih'
      rcases ih' with rfl | ⟨y'', z', hy', hz, h''⟩
      · exact .inr ⟨x', y', hx, hy, h'⟩
      · obtain rfl := hinj (hy.symm.trans hy')
        exact .inr ⟨x', z', hx, hz, .trans _ _ _ h' h''⟩
  · suffices key : ∀ s t, Relation.EqvGen (DiskStep D T J ν hJ J' ν' hJ' a a') s t →
        Relation.EqvGen (CodeStep D φ T J ν hJ J' ν' hJ' a a')
          (slotAt D φ T J ν hJ J' ν' hJ' hend s) (slotAt D φ T J ν hJ J' ν' hJ' hend t) by
      intro h
      have e : ∀ z, slotAt D φ T J ν hJ J' ν' hJ' hend (Sum.map Sum.inr Sum.inr z) =
          holeSlots D T J ν hJ J' ν' hJ' z := by
        rintro (z | z) <;> rfl
      rw [← e, ← e]
      exact key _ _ h
    intro s t h
    induction h with
    | rel s t h => exact codeStep_of_diskStep D φ T J ν hJ J' ν' hJ' a a' hend h
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

end ClarkMorrisonWalker
