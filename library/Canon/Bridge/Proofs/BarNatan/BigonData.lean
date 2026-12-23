/-
A second Reidemeister move in a hole, as data between the codes of the two composites.
-/
import Canon.Bridge.Proofs.BarNatan.BigonCode
import Canon.Bridge.Proofs.BarNatan.HoleCircles
import Canon.Bridge.Proofs.BarNatan.BigonReading
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.BigonDrawing
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.RenumberedDrawing

/-!
# The second move in a hole on the codes

The composite with a bigon in the hole `0`, its two new crossings renumbered to come last, and
the composite with two parallel strands there are the two sides of a second move between codes.
A free circle of the latter that runs through the hole is followed by the point at one of the
ends of the hole, off the sides of the bigon.

## Main definitions and results

* `BarNatan.bigonRetraction`: the bigon retracts onto the parallel strands;
* `BarNatan.OrientedPlanarArcCode.bigonTwoData`: the data of the move;
* `BarNatan.OrientedPlanarArcCode.bigonTwoData_outer`: its points are off the sides.
-/

noncomputable section

namespace BarNatan

end BarNatan

namespace Canon.LinkDiagram

/-- Slots on one component of a renumbered code come from slots on one component. -/
theorem throughSetoid_of_componentOf_renumber (E : LinkDiagram) {m : ℕ}
    {σ : Fin E.numCrossings ≃ Fin m} {x y : Fin E.numCrossings × Fin 4}
    (h : (E.renumber σ).componentOf (Prod.map σ id x) =
      (E.renumber σ).componentOf (Prod.map σ id y)) :
    E.throughSetoid Finset.univ x y := by
  have hgen : ∀ u v : Fin m × Fin 4,
      generatedSetoid (E.renumber σ).edge (E.renumber σ).opposite u v →
      E.throughSetoid Finset.univ (Prod.map σ.symm id u) (Prod.map σ.symm id v) := by
    intro u v huv
    induction huv with
    | rel u v huv =>
      obtain ⟨u, rfl⟩ : ∃ z, Prod.map σ id z = u :=
        ⟨Prod.map σ.symm id u, by obtain ⟨k, i⟩ := u; simp⟩
      have hback : ∀ z : Fin E.numCrossings × Fin 4, Prod.map σ.symm id (Prod.map σ id z) = z :=
        fun z => by simp [Prod.map]
      rcases huv with rfl | rfl
      · refine .rel _ _ (.inl ?_)
        erw [renumber_edge]
        rw [hback, hback]
      · refine .rel _ _ (.inr ?_)
        rw [hback]
        simp [UnorientedDiagram.passThrough, UnorientedDiagram.opposite, Prod.map]
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  have h' := hgen _ _ ((UnorientedDiagram.componentOf_eq_iff _).1 h)
  obtain ⟨k, i⟩ := x
  obtain ⟨k', i'⟩ := y
  simpa [Prod.map] using h'

/-- A bigon of a code is a bigon of the renumbered code. -/
theorem isBigon_renumber (E : LinkDiagram) {m : ℕ} (σ : Fin E.numCrossings ≃ Fin m)
    {a b : Fin E.numCrossings} {s t : Fin 4} (h : E.IsBigon a b s t) :
    (E.renumber σ).IsBigon (σ a) (σ b) s t := by
  obtain ⟨hne, h₁, h₂, hpar⟩ := h
  refine ⟨σ.injective.ne hne, ?_, ?_, hpar⟩
  · exact (renumber_edge σ (a, s)).trans (by rw [h₁]; rfl)
  · exact (renumber_edge σ (a, s + 3)).trans (by rw [h₂]; rfl)

end Canon.LinkDiagram

namespace BarNatan

open ArcDiagram
open Canon.LinkHomology (MarkedPoint SameThrough ReidemeisterTwoData oldCrossing newCrossing)

open OrientedTangleDiagram in
/-- The strands of the bigon retract onto the two parallel strands. -/
def bigonRetraction (a c : Bool) : HoleRetraction (parallel a c) (bigon a c) where
  noCrossing := inferInstanceAs (IsEmpty (Fin 0))
  loops := rfl
  loops' := rfl
  pair_end := by
    show ∀ q, ∃ c p, TangleDiagram.bigon.arcs.pair (Sum.inl q) = Sum.inr ⟨c, p⟩
    decide +kernel
  through := by
    show ∀ q q', TangleDiagram.parallel.arcs.pair (Sum.inl q) = Sum.inl q' →
      TangleDiagram.bigon.LeadsTo (Sum.inl q) q'
    decide +kernel
  rep := fun x => (![0, 1, 2, 3, 0, 1, 3, 2, 1, 0, 2, 3] : Fin 12 → Fin 4)
    (TangleDiagram.pointEquiv 4 2 x)
  rep_end := by
    show ∀ q : Fin 4, (![0, 1, 2, 3, 0, 1, 3, 2, 1, 0, 2, 3] : Fin 12 → Fin 4)
      (TangleDiagram.pointEquiv 4 2 (Sum.inl q)) = q
    decide +kernel
  rep_leads := by
    show ∀ (c : Fin 2) (p : Fin 4), TangleDiagram.bigon.LeadsTo (Sum.inr ⟨c, p⟩)
      ((![0, 1, 2, 3, 0, 1, 3, 2, 1, 0, 2, 3] : Fin 12 → Fin 4)
        (TangleDiagram.pointEquiv 4 2 (Sum.inr ⟨c, p⟩)))
    decide +kernel
  rep_pair := by
    show ∀ u : ArcEnd (Fin 2) (fun _ => 4) 4,
      (![0, 1, 2, 3, 0, 1, 3, 2, 1, 0, 2, 3] : Fin 12 → Fin 4)
          (TangleDiagram.pointEquiv 4 2 (TangleDiagram.bigon.arcs.pair u)) =
        (![0, 1, 2, 3, 0, 1, 3, 2, 1, 0, 2, 3] : Fin 12 → Fin 4)
          (TangleDiagram.pointEquiv 4 2 u) ∨
      TangleDiagram.parallel.arcs.pair (Sum.inl
          ((![0, 1, 2, 3, 0, 1, 3, 2, 1, 0, 2, 3] : Fin 12 → Fin 4)
            (TangleDiagram.pointEquiv 4 2 u))) =
        Sum.inl ((![0, 1, 2, 3, 0, 1, 3, 2, 1, 0, 2, 3] : Fin 12 → Fin 4)
          (TangleDiagram.pointEquiv 4 2 (TangleDiagram.bigon.arcs.pair u)))
    decide +kernel
  rep_opp := by
    show ∀ (c : Fin 2) (p : Fin 4),
      (![0, 1, 2, 3, 0, 1, 3, 2, 1, 0, 2, 3] : Fin 12 → Fin 4)
          (TangleDiagram.pointEquiv 4 2 (Sum.inr ⟨c, p + 2⟩)) =
        (![0, 1, 2, 3, 0, 1, 3, 2, 1, 0, 2, 3] : Fin 12 → Fin 4)
          (TangleDiagram.pointEquiv 4 2 (Sum.inr ⟨c, p⟩)) ∨
      TangleDiagram.parallel.arcs.pair (Sum.inl
          ((![0, 1, 2, 3, 0, 1, 3, 2, 1, 0, 2, 3] : Fin 12 → Fin 4)
            (TangleDiagram.pointEquiv 4 2 (Sum.inr ⟨c, p⟩)))) =
        Sum.inl ((![0, 1, 2, 3, 0, 1, 3, 2, 1, 0, 2, 3] : Fin 12 → Fin 4)
          (TangleDiagram.pointEquiv 4 2 (Sum.inr ⟨c, p + 2⟩)))
    decide +kernel

namespace OrientedPlanarArcCode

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

/-- The composite with the two parallel strands. -/
abbrev flatComposite : OrientedTangleDiagram [] :=
  D.composite (withActive (OrientedTangleDiagram.parallel a c) T) J ν hJ

/-- The composite with the bigon. -/
abbrev bigonComposite : OrientedTangleDiagram [] :=
  D.composite (withActive (OrientedTangleDiagram.bigon a c) T) J' ν' hJ'

/-- A crossing outside the hole, in the composite with the bigon. -/
abbrev keptCrossing :
    Fin (D.flatComposite T J ν hJ).numCrossings → Fin (D.bigonComposite T J' ν' hJ').numCrossings :=
  D.crossIncl (bigonRetraction a c) T J ν hJ J' ν' hJ'

/-- The bigon adds two crossings. -/
theorem numCrossings_bigonComposite :
    (D.bigonComposite T J' ν' hJ').numCrossings = 2 + (D.flatComposite T J ν hJ).numCrossings := by
  show ∑ i, (withActive (OrientedTangleDiagram.bigon a c) T i).numCrossings =
    2 + ∑ i, (withActive (OrientedTangleDiagram.parallel a c) T i).numCrossings
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  show (2 : ℕ) + _ = 2 + ((0 : ℕ) + _)
  rw [zero_add]
  rfl

/-- The renumbering that puts the crossings of the bigon last. -/
def bigonLast : Fin (D.bigonComposite T J' ν' hJ').numCrossings ≃
    Fin ((D.flatComposite T J ν hJ).numCrossings + 2) :=
  (finCongr (D.numCrossings_bigonComposite T J ν hJ J' ν' hJ')).trans finAddFlip

/-- The corner `k` comes at the place `k` after all others. -/
theorem bigonLast_corner (k : Fin 2) :
    D.bigonLast T J ν hJ J' ν' hJ' (D.bigonCorner T J' ν' hJ' k) = Fin.natAdd _ k := by
  have hk : (D.bigonCorner T J' ν' hJ' k : ℕ) = k := finSigmaFinEquiv_zero_val _
  show finAddFlip (finCongr _ (D.bigonCorner T J' ν' hJ' k)) = _
  rw [show finCongr (D.numCrossings_bigonComposite T J ν hJ J' ν' hJ')
      (D.bigonCorner T J' ν' hJ' k) = Fin.castAdd _ k from Fin.ext hk]
  exact finAddFlip_apply_castAdd _ _

/-- The other crossings keep their order. -/
theorem bigonLast_keptCrossing (k : Fin (D.flatComposite T J ν hJ).numCrossings) :
    D.bigonLast T J ν hJ J' ν' hJ' (D.keptCrossing T J ν hJ J' ν' hJ' k) = Fin.castAdd 2 k := by
  have hk : (D.keptCrossing T J ν hJ J' ν' hJ' k : ℕ) = 2 + k :=
    D.val_crossIncl (bigonRetraction a c) T J ν hJ J' ν' hJ' k
  show finAddFlip (finCongr _ (D.keptCrossing T J ν hJ J' ν' hJ' k)) = _
  rw [show finCongr (D.numCrossings_bigonComposite T J ν hJ J' ν' hJ')
      (D.keptCrossing T J ν hJ J' ν' hJ' k) = Fin.natAdd _ k from Fin.ext hk]
  exact finAddFlip_apply_natAdd _ _

/-- The crossings in the hole are the two corners. -/
theorem crossingsIn_bigon :
    D.crossingsIn (withActive (OrientedTangleDiagram.bigon a c) T) J' ν' hJ' {0} =
      {D.bigonCorner T J' ν' hJ' 0, D.bigonCorner T J' ν' hJ' 1} := by
  ext x
  obtain ⟨⟨i, e⟩, rfl⟩ := finSigmaFinEquiv.surjective x
  refine (@Finset.mem_filter _ _ _ _ _).trans ?_
  rw [Equiv.symm_apply_apply]
  cases i using Fin.cases with
  | zero =>
    refine iff_of_true ⟨Finset.mem_univ _, Finset.mem_singleton_self _⟩ ?_
    have he : ∀ e : Fin 2, e = 0 ∨ e = 1 := by decide
    rcases he e with rfl | rfl
    exacts [Finset.mem_insert_self _ _,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)]
  | succ j =>
    refine iff_of_false (fun h => Fin.succ_ne_zero j (Finset.mem_singleton.1 h.2)) fun h => ?_
    rcases Finset.mem_insert.1 h with h | h
    · exact Fin.succ_ne_zero j (congrArg Sigma.fst (finSigmaFinEquiv.injective h))
    · exact Fin.succ_ne_zero j
        (congrArg Sigma.fst (finSigmaFinEquiv.injective (Finset.mem_singleton.1 h)))

/-- The code of the composite with the bigon, the crossings of the bigon renumbered to come
last. -/
abbrev bigonCode : Canon.LinkDiagram :=
  (D.bigonComposite T J' ν' hJ').linkCode.renumber (D.bigonLast T J ν hJ J' ν' hJ')

/-- An inner side of the bigon joins nothing outside. -/
theorem not_onCurve_inner (v : Place (withActive (OrientedTangleDiagram.parallel a c) T))
    (k : Fin 2) (p : Fin 4) (hp : k = 0 ∧ (p = 2 ∨ p = 3) ∨ k = 1 ∧ (p = 0 ∨ p = 1)) :
    ¬ D.OnCurve (withActive (OrientedTangleDiagram.bigon a c) T)
      (holeIncl (bigonRetraction a c) T v) (Sum.inr ⟨0, Sum.inr ⟨k, p⟩⟩) := by
  let Inner : Place (withActive (OrientedTangleDiagram.bigon a c) T) → Prop := fun w =>
    ∃ (k : Fin 2) (p : Fin 4), (k = 0 ∧ (p = 2 ∨ p = 3) ∨ k = 1 ∧ (p = 0 ∨ p = 1)) ∧
      w = Sum.inr ⟨0, Sum.inr ⟨k, p⟩⟩
  have hstep : ∀ w, Inner w →
      Inner (substArc D.toPlanarArcCode.toArcDiagram
        (fun i => (withActive (OrientedTangleDiagram.bigon a c) T i).arcs) w) ∧
      Inner (substSeam w) := by
    rintro _ ⟨k, p, hp, rfl⟩
    refine ⟨?_, ⟨k, p, hp, rfl⟩⟩
    have key : ∀ (k : Fin 2) (p : Fin 4), (k = 0 ∧ (p = 2 ∨ p = 3) ∨ k = 1 ∧ (p = 0 ∨ p = 1)) →
        ∃ (k' : Fin 2) (p' : Fin 4), (k' = 0 ∧ (p' = 2 ∨ p' = 3) ∨ k' = 1 ∧ (p' = 0 ∨ p' = 1)) ∧
          TangleDiagram.bigon.arcs.pair (Sum.inr ⟨k, p⟩) = Sum.inr ⟨k', p'⟩ := by
      decide +kernel
    obtain ⟨k', p', hp', he⟩ := key k p hp
    exact ⟨k', p', hp', congrArg (fun v => (Sum.inr ⟨0, v⟩ :
      Place (withActive (OrientedTangleDiagram.bigon a c) T))) he⟩
  suffices hiff : ∀ u v, D.OnCurve (withActive (OrientedTangleDiagram.bigon a c) T) u v →
      (Inner u ↔ Inner v) by
    intro h
    obtain ⟨k', p', -, he⟩ := (hiff _ _ h).2 ⟨k, p, hp, rfl⟩
    rcases v with z | ⟨i, w⟩
    · exact Sum.inl_ne_inr he
    · cases i using Fin.cases with
      | zero =>
        rcases w with q | ⟨e, -⟩
        · exact Sum.inl_ne_inr (eq_of_heq (Sigma.mk.inj (Sum.inr_injective he)).2)
        · exact e.elim0
      | succ j => exact Fin.succ_ne_zero j (Sigma.mk.inj (Sum.inr_injective he)).1
  intro u v huv
  replace huv := (curveSetoid_iff_eqvGen _ _ u v).1 huv
  induction huv with
  | rel u v huv =>
    rcases huv with rfl | rfl
    · refine ⟨fun h => (hstep _ h).1, fun h => ?_⟩
      have := (hstep _ h).1
      rwa [substArc_involutive _ _ u] at this
    · refine ⟨fun h => (hstep _ h).2, fun h => ?_⟩
      have := (hstep _ h).2
      rwa [substSeam_involutive u] at this
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Each free circle of the flat composite is followed by itself or by the point at an end of
the hole. -/
theorem exists_loopPoint (n : Fin (D.flatComposite T J ν hJ).arcs.loops) :
    ∃ z : MarkedPoint (D.bigonComposite T J' ν' hJ').linkCode.toUnorientedDiagram,
      (∃ n', D.circleIncl (bigonRetraction a c) T J ν hJ J' ν' hJ' n' = n ∧ z = Sum.inr n') ∨
      ∃ q x, D.placePoint (withActive (OrientedTangleDiagram.parallel a c) T) J ν hJ
          (holePlace T (OrientedTangleDiagram.parallel a c) q) = Sum.inr n ∧
        D.placePoint (withActive (OrientedTangleDiagram.bigon a c) T) J' ν' hJ'
          (holePlace T (OrientedTangleDiagram.bigon a c) q) = Sum.inl x ∧ z = Sum.inl x := by
  by_cases hn : n ∈ Set.range (D.circleIncl (bigonRetraction a c) T J ν hJ J' ν' hJ')
  · obtain ⟨n', hn'⟩ := hn
    exact ⟨_, .inl ⟨n', hn', rfl⟩⟩
  obtain ⟨q, hq⟩ := D.exists_hole_of_not_mem_range (bigonRetraction a c) T J ν hJ J' ν' hJ' hn
  rcases hx : D.placePoint (withActive (OrientedTangleDiagram.bigon a c) T) J' ν' hJ'
      (holePlace T (OrientedTangleDiagram.bigon a c) q) with x | n'
  · exact ⟨_, .inr ⟨q, x, hq, hx, rfl⟩⟩
  · exfalso
    have h := (D.placePoint_holeIncl_inr_iff (bigonRetraction a c) T J ν hJ J' ν' hJ'
      (holePlace T (OrientedTangleDiagram.parallel a c) q) n').1 hx
    rw [hq] at h
    exact hn ⟨n', (Sum.inr_injective h).symm⟩

/-- The point that follows a free circle of the flat composite through the move. -/
def loopPoint (n : Fin (D.flatComposite T J ν hJ).arcs.loops) :
    MarkedPoint (D.bigonComposite T J' ν' hJ').linkCode.toUnorientedDiagram :=
  (D.exists_loopPoint T J ν hJ J' ν' hJ' n).choose

/-- Its defining property. -/
theorem loopPoint_spec (n : Fin (D.flatComposite T J ν hJ).arcs.loops) :
    (∃ n', D.circleIncl (bigonRetraction a c) T J ν hJ J' ν' hJ' n' = n ∧
      D.loopPoint T J ν hJ J' ν' hJ' n = Sum.inr n') ∨
    ∃ q x, D.placePoint (withActive (OrientedTangleDiagram.parallel a c) T) J ν hJ
        (holePlace T (OrientedTangleDiagram.parallel a c) q) = Sum.inr n ∧
      D.placePoint (withActive (OrientedTangleDiagram.bigon a c) T) J' ν' hJ'
        (holePlace T (OrientedTangleDiagram.bigon a c) q) = Sum.inl x ∧
      D.loopPoint T J ν hJ J' ν' hJ' n = Sum.inl x :=
  (D.exists_loopPoint T J ν hJ J' ν' hJ' n).choose_spec

/-- The slots of the inner sides of the bigon. -/
theorem inner_slot_cases {k : Fin 2} {u : Fin 4}
    (h : k = 0 ∧ (u = bigonSlotA c ∨ u = bigonSlotA c + 3) ∨
      k = 1 ∧ (u = bigonSlotB c ∨ u = bigonSlotB c + 1)) :
    ∃ p : Fin 4, (k = 0 ∧ (p = 2 ∨ p = 3) ∨ k = 1 ∧ (p = 0 ∨ p = 1)) ∧
      (D.bigonComposite T J' ν' hJ').dartSlot (D.bigonCorner T J' ν' hJ' k) p =
        (D.bigonCorner T J' ν' hJ' k, u) := by
  have h3 : ((3 : Fin 4) - 3 = 0) ∧ (2 : Fin 4) - 3 = 3 := by decide
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · refine ⟨3, .inl ⟨rfl, .inr rfl⟩, ?_⟩
    rw [(D.dartSlot_bigonCorner T J' ν' hJ' 3).1, h3.1, add_zero]
  · refine ⟨2, .inl ⟨rfl, .inl rfl⟩, ?_⟩
    rw [(D.dartSlot_bigonCorner T J' ν' hJ' 2).1, h3.2]
  · refine ⟨0, .inr ⟨rfl, .inl rfl⟩, ?_⟩
    rw [(D.dartSlot_bigonCorner T J' ν' hJ' 0).2, add_zero]
  · exact ⟨1, .inr ⟨rfl, .inr rfl⟩, (D.dartSlot_bigonCorner T J' ν' hJ' 1).2⟩

/-- The points are off the sides of the bigon. -/
theorem loopPoint_ne_inner {n : Fin (D.flatComposite T J ν hJ).arcs.loops}
    {x : Fin (D.bigonComposite T J' ν' hJ').numCrossings × Fin 4}
    (hx : D.loopPoint T J ν hJ J' ν' hJ' n = Sum.inl x) {k : Fin 2} {u : Fin 4}
    (h : k = 0 ∧ (u = bigonSlotA c ∨ u = bigonSlotA c + 3) ∨
      k = 1 ∧ (u = bigonSlotB c ∨ u = bigonSlotB c + 1)) :
    x ≠ (D.bigonCorner T J' ν' hJ' k, u) := by
  intro hxu
  obtain ⟨p, hp, hdart⟩ := D.inner_slot_cases T J' ν' hJ' h
  rcases D.loopPoint_spec T J ν hJ J' ν' hJ' n with ⟨n', -, hz⟩ | ⟨q, y, -, hy, hz⟩
  · exact absurd (hx.symm.trans hz) Sum.inl_ne_inr
  · obtain rfl : x = y := Sum.inl_injective (hx.symm.trans hz)
    refine D.not_onCurve_inner T (holePlace T (OrientedTangleDiagram.parallel a c) q) k p hp ?_
    unfold placePoint at hy
    rcases hs : substEndOf D.toPlanarArcCode.toArcDiagram
        (fun i => (withActive (OrientedTangleDiagram.bigon a c) T i).arcs)
        (holePlace T (OrientedTangleDiagram.bigon a c) q) with (e | w) | γ <;> rw [hs] at hy
    · exact e.elim0
    · have hcurve := curveSetoid_of_substEndOf_eq_inl _ _ hs
      have hw : w = ⟨⟨0, k⟩, p⟩ := by
        have h1 := (Sum.inl_injective hy).trans (hxu.trans hdart.symm)
        have h2 := congrArg ((OrientedTangleDiagram.toPD (D.bigonComposite T J' ν' hJ')).slotDart
          (OrientedTangleDiagram.toOrientation (D.bigonComposite T J' ν' hJ'))) h1
        erw [OrientedTangleDiagram.slotDart_dartSlot, OrientedTangleDiagram.slotDart_dartSlot] at h2
        obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
        obtain ⟨w, e⟩ := w
        obtain rfl := finSigmaFinEquiv.injective h3
        exact congrArg _ h4
      rw [hw] at hcurve
      exact hcurve
    · exact absurd hy Sum.inr_ne_inl

/-- On the component of a free circle's point there is no crossing outside the hole, and
different free circles get different components. -/
theorem loopPoint_component (n : Fin (D.flatComposite T J ν hJ).arcs.loops) :
    (∀ k u, ¬ SameThrough (D.bigonComposite T J' ν' hJ').linkCode.toUnorientedDiagram Finset.univ
      (D.loopPoint T J ν hJ J' ν' hJ' n) (Sum.inl (D.keptCrossing T J ν hJ J' ν' hJ' k, u))) ∧
    ∀ n', SameThrough (D.bigonComposite T J' ν' hJ').linkCode.toUnorientedDiagram Finset.univ
      (D.loopPoint T J ν hJ J' ν' hJ' n) (D.loopPoint T J ν hJ J' ν' hJ' n') → n = n' := by
  have hiff : ∀ u v : Place (withActive (OrientedTangleDiagram.parallel a c) T),
      SameThrough (D.bigonComposite T J' ν' hJ').linkCode.toUnorientedDiagram Finset.univ
          (D.placePoint (withActive (OrientedTangleDiagram.bigon a c) T) J' ν' hJ'
              (holeIncl (bigonRetraction a c) T u))
          (D.placePoint (withActive (OrientedTangleDiagram.bigon a c) T) J' ν' hJ'
              (holeIncl (bigonRetraction a c) T v)) ↔
        SameThrough (D.flatComposite T J ν hJ).linkCode.toUnorientedDiagram Finset.univ
          (D.placePoint (withActive (OrientedTangleDiagram.parallel a c) T) J ν hJ u)
              (D.placePoint (withActive (OrientedTangleDiagram.parallel a c) T) J ν hJ v) := by
    intro u v
    have h₀ := D.placeRel_iff (withActive (OrientedTangleDiagram.parallel a c) T) J ν hJ
        Finset.univ u v
    have h₁ := D.placeRel_iff (withActive (OrientedTangleDiagram.bigon a c) T) J' ν' hJ' Finset.univ
        (holeIncl (bigonRetraction a c) T u)
      (holeIncl (bigonRetraction a c) T v)
    rw [crossingsIn_univ] at h₀ h₁
    exact h₁.symm.trans ((D.placeRel_holeIncl_iff (bigonRetraction a c) T (Finset.mem_univ _)
      u v).trans h₀)
  have hport : ∀ q, holeIncl (bigonRetraction a c) T
      (holePlace T (OrientedTangleDiagram.parallel a c) q) =
        holePlace T (OrientedTangleDiagram.bigon a c) q := fun q => rfl
  refine ⟨fun k u hs => ?_, fun n' hs => ?_⟩
  · rcases D.loopPoint_spec T J ν hJ J' ν' hJ' n with ⟨e, -, hz⟩ | ⟨q, x, hq, hx, hz⟩ <;>
      rw [hz] at hs
    · rcases hs with h | ⟨_, _, h, -⟩ <;> exact Sum.inr_ne_inl h
    · rw [← hx, ← hport] at hs
      have h2 := hs.trans (D.sameThrough_slotPlace
          (withActive (OrientedTangleDiagram.bigon a c) T) J' ν' hJ'
        (Prod.map (D.keptCrossing T J ν hJ J' ν' hJ') id (k, u)) Finset.univ).symm
      rw [D.slotPlace_crossIncl (bigonRetraction a c) T J ν hJ J' ν' hJ', hiff, hq] at h2
      rcases h2.trans (D.sameThrough_slotPlace (withActive (OrientedTangleDiagram.parallel a c) T) J
          ν hJ (k, u) Finset.univ) with
        h | ⟨_, _, h, -⟩ <;> exact Sum.inr_ne_inl h
  · rcases D.loopPoint_spec T J ν hJ J' ν' hJ' n with ⟨e, he, hz⟩ | ⟨q, x, hq, hx, hz⟩ <;>
      rcases D.loopPoint_spec T J ν hJ J' ν' hJ' n' with ⟨e', he', hz'⟩ |
          ⟨q', x', hq', hx', hz'⟩ <;>
      rw [hz, hz'] at hs
    · rcases hs with h | ⟨_, _, h, -⟩
      · rw [← he, ← he', Sum.inr_injective h]
      · exact absurd h Sum.inr_ne_inl
    · rcases hs with h | ⟨_, _, h, -⟩ <;> exact absurd h Sum.inr_ne_inl
    · rcases hs with h | ⟨_, _, -, h, -⟩
      · exact absurd h Sum.inl_ne_inr
      · exact absurd h Sum.inr_ne_inl
    · rw [← hx, ← hx', ← hport, ← hport, hiff, hq, hq'] at hs
      rcases hs with h | ⟨_, _, h, -⟩
      · exact Sum.inr_injective h
      · exact absurd h Sum.inr_ne_inl

/-- The component of a slot of the renumbered code is that of the slot of the composite. -/
theorem sameThrough_of_componentOf_bigonCode
    {x y : Fin (D.bigonComposite T J' ν' hJ').numCrossings × Fin 4}
    (h : (D.bigonCode T J ν hJ J' ν' hJ').componentOf
        (Prod.map (D.bigonLast T J ν hJ J' ν' hJ') id x) =
      (D.bigonCode T J ν hJ J' ν' hJ').componentOf
        (Prod.map (D.bigonLast T J ν hJ J' ν' hJ') id y)) :
    SameThrough (D.bigonComposite T J' ν' hJ').linkCode.toUnorientedDiagram Finset.univ
      (Sum.inl x) (Sum.inl y) := by
  exact .inr ⟨x, y, rfl, rfl, Canon.LinkDiagram.throughSetoid_of_componentOf_renumber _ h⟩

/-- The corners of the renumbered code bound a bigon, and erasing them gives the flat
composite. -/
theorem isBigon_bigonCode :
    (D.bigonCode T J ν hJ J' ν' hJ').IsBigon (newCrossing rfl 0) (newCrossing rfl 1)
        (bigonSlotA c) (bigonSlotB c) ∧
      (D.bigonCode T J ν hJ J' ν' hJ').IsErasure {newCrossing rfl 0, newCrossing rfl 1}
        (D.flatComposite T J ν hJ).linkCode.toUnorientedDiagram (oldCrossing rfl) := by
  set σ := D.bigonLast T J ν hJ J' ν' hJ'
  have key : ∀ (A B : Fin (D.bigonCode T J ν hJ J' ν' hJ').numCrossings)
      (f : Fin (D.flatComposite T J ν hJ).numCrossings →
        Fin (D.bigonCode T J ν hJ J' ν' hJ').numCrossings),
      σ (D.bigonCorner T J' ν' hJ' 0) = A → σ (D.bigonCorner T J' ν' hJ' 1) = B →
      σ ∘ D.keptCrossing T J ν hJ J' ν' hJ' = f →
      (D.bigonCode T J ν hJ J' ν' hJ').IsBigon A B (bigonSlotA c) (bigonSlotB c) ∧
        (D.bigonCode T J ν hJ J' ν' hJ').IsErasure {A, B}
          (D.flatComposite T J ν hJ).linkCode.toUnorientedDiagram f := by
    rintro _ _ _ rfl rfl rfl
    have hB := Canon.LinkDiagram.isBigon_renumber (D.bigonComposite T J' ν' hJ').linkCode σ
      (D.isBigon_composite T J' ν' hJ').1
    refine ⟨hB, ?_⟩
    have hE := Canon.LinkDiagram.isErasure_renumber (D := (D.bigonComposite T J' ν' hJ').linkCode)
      σ (D.isErasure_hole (bigonRetraction a c) T J ν hJ J' ν' hJ')
    rw [D.crossingsIn_bigon T J' ν' hJ'] at hE
    have hm : ∀ {n k : ℕ} (f : Fin n ≃ Fin k) (u v : Fin n),
        ({u, v} : Finset (Fin n)).map f.toEmbedding = {f u, f v} := fun f u v => by
      rw [Finset.map_insert, Finset.map_singleton]
      rfl
    erw [hm σ] at hE
    exact hE
  exact key _ _ _ (D.bigonLast_corner T J ν hJ J' ν' hJ' 0)
    (D.bigonLast_corner T J ν hJ J' ν' hJ' 1)
    (funext fun k => D.bigonLast_keptCrossing T J ν hJ J' ν' hJ' k)

/-- A point of the composite with the bigon, on the renumbered code. -/
abbrev renumberedPoint :
    MarkedPoint (D.bigonComposite T J' ν' hJ').linkCode.toUnorientedDiagram →
      MarkedPoint (D.bigonCode T J ν hJ J' ν' hJ').toUnorientedDiagram :=
  ((D.bigonComposite T J' ν' hJ').linkCode.renumberRelabelling
    (D.bigonLast T J ν hJ J' ν' hJ')).point

/-- The points that follow the free circles satisfy the conditions of a second move. -/
theorem loopPoint_conditions :
    Function.Injective (fun n => Canon.LinkHomology.markedCircle
        (D.renumberedPoint T J ν hJ J' ν' hJ' (D.loopPoint T J ν hJ J' ν' hJ' n))
        {newCrossing rfl 1}) ∧
      ∀ C : (D.bigonCode T J ν hJ J' ν' hJ').Circle {newCrossing rfl 1},
        (∃ n, Canon.LinkHomology.markedCircle
          (D.renumberedPoint T J ν hJ J' ν' hJ' (D.loopPoint T J ν hJ J' ν' hJ' n))
          {newCrossing rfl 1} = C) ↔
        ∀ (k : Fin (D.flatComposite T J ν hJ).numCrossings) (u : Fin 4),
          (D.bigonCode T J ν hJ J' ν' hJ').circleThrough _ (oldCrossing rfl k, u) ≠ C := by
  set σ := D.bigonLast T J ν hJ J' ν' hJ'
  obtain ⟨hb, he⟩ := D.isBigon_bigonCode T J ν hJ J' ν' hJ'
  have hcases : ∀ n x, D.renumberedPoint T J ν hJ J' ν' hJ'
      (D.loopPoint T J ν hJ J' ν' hJ' n) = Sum.inl x →
      ∃ y, D.loopPoint T J ν hJ J' ν' hJ' n = Sum.inl y ∧ x = Prod.map σ id y := by
    intro n x hx
    rcases hz : D.loopPoint T J ν hJ J' ν' hJ' n with y | e <;> rw [hz] at hx
    · exact ⟨y, rfl, (Sum.inl_injective hx).symm⟩
    · exact absurd hx Sum.inr_ne_inl
  refine hb.markedCircle_of_components (D.isBigon_composite T J' ν' hJ').2 he
    (fun n x hx => ?_) (fun n x hx k u hc => ?_) (fun n n' hnn => ?_)
  · obtain ⟨y, hy, rfl⟩ := hcases n x hx
    have hne : ∀ (k : Fin 2) (u : Fin 4), (k = 0 ∧ (u = bigonSlotA c ∨ u = bigonSlotA c + 3) ∨
        k = 1 ∧ (u = bigonSlotB c ∨ u = bigonSlotB c + 1)) →
        Prod.map σ id y ≠ (newCrossing rfl k, u) := by
      intro k u h hyu
      refine D.loopPoint_ne_inner T J ν hJ J' ν' hJ' hy h ?_
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hyu
      refine Prod.ext (σ.injective (h1.trans ?_)) h2
      exact (D.bigonLast_corner T J ν hJ J' ν' hJ' k).symm
    exact ⟨hne 0 _ (.inl ⟨rfl, .inl rfl⟩), hne 0 _ (.inl ⟨rfl, .inr rfl⟩),
      hne 1 _ (.inr ⟨rfl, .inl rfl⟩), hne 1 _ (.inr ⟨rfl, .inr rfl⟩)⟩
  · obtain ⟨y, hy, rfl⟩ := hcases n x hx
    refine (D.loopPoint_component T J ν hJ J' ν' hJ' n).1 k u ?_
    rw [hy]
    refine D.sameThrough_of_componentOf_bigonCode T J ν hJ J' ν' hJ' (hc.trans ?_)
    exact congrArg _ (Prod.ext (D.bigonLast_keptCrossing T J ν hJ J' ν' hJ' k).symm rfl)
  · refine (D.loopPoint_component T J ν hJ J' ν' hJ' n).2 n' ?_
    rcases hz : D.loopPoint T J ν hJ J' ν' hJ' n with y | e <;>
      rcases hz' : D.loopPoint T J ν hJ J' ν' hJ' n' with y' | e' <;>
      simp only [hz, hz'] at hnn
    · exact D.sameThrough_of_componentOf_bigonCode T J ν hJ J' ν' hJ' hnn
    · exact absurd hnn Sum.inl_ne_inr
    · exact absurd hnn Sum.inr_ne_inl
    · exact .inl (congrArg Sum.inr (Sum.inr_injective hnn))

/-- The data of the second move between the flat composite and the renumbered code of the
composite with the bigon. -/
def bigonTwoData :
    ReidemeisterTwoData (D.flatComposite T J ν hJ).linkCode (D.bigonCode T J ν hJ J' ν' hJ') where
  numCrossings_eq := rfl
  s := bigonSlotA c
  t := bigonSlotB c
  s_even := (D.isBigon_composite T J' ν' hJ').2
  isBigon := (D.isBigon_bigonCode T J ν hJ J' ν' hJ').1
  isErasure := (D.isBigon_bigonCode T J ν hJ J' ν' hJ').2
  isPositive_eq k := by
    show (D.flatComposite T J ν hJ).linkCode.isPositive k =
      (D.bigonComposite T J' ν' hJ').linkCode.isPositive
        ((D.bigonLast T J ν hJ J' ν' hJ').symm (oldCrossing rfl k))
    rw [show (D.bigonLast T J ν hJ J' ν' hJ').symm (oldCrossing rfl k) =
      D.keptCrossing T J ν hJ J' ν' hJ' k from (Equiv.symm_apply_eq _).2
        (D.bigonLast_keptCrossing T J ν hJ J' ν' hJ' k).symm]
    exact (D.isPositive_crossIncl (bigonRetraction a c) T J ν hJ J' ν' hJ' k).symm
  freeCircle n := D.renumberedPoint T J ν hJ J' ν' hJ' (D.loopPoint T J ν hJ J' ν' hJ' n)
  freeCircle_injective := (D.loopPoint_conditions T J ν hJ J' ν' hJ').1
  freeCircle_range := (D.loopPoint_conditions T J ν hJ J' ν' hJ').2

/-- The points that follow the free circles are off the sides of the bigon. -/
theorem bigonTwoData_outer (n : Fin (D.flatComposite T J ν hJ).arcs.loops)
    (x : Fin (D.bigonCode T J ν hJ J' ν' hJ').numCrossings × Fin 4)
    (hx : (D.bigonTwoData T J ν hJ J' ν' hJ').freeCircle n = Sum.inl x) :
    ¬ (Canon.LinkHomology.ReidemeisterMove.two
      (D.bigonTwoData T J ν hJ J' ν' hJ')).IsNewSide x := by
  rw [ReidemeisterTwoData.isNewSide_iff]
  rcases hz : D.loopPoint T J ν hJ J' ν' hJ' n with y | e
  · have hy : Prod.map (D.bigonLast T J ν hJ J' ν' hJ') id y = x := by
      change D.renumberedPoint T J ν hJ J' ν' hJ' _ = _ at hx
      rw [hz] at hx
      exact Sum.inl_injective hx
    subst hy
    have hne : ∀ (k : Fin 2) (u : Fin 4), (k = 0 ∧ (u = bigonSlotA c ∨ u = bigonSlotA c + 3) ∨
        k = 1 ∧ (u = bigonSlotB c ∨ u = bigonSlotB c + 1)) →
        Prod.map (D.bigonLast T J ν hJ J' ν' hJ') id y ≠ (newCrossing rfl k, u) := by
      intro k u h hyu
      refine D.loopPoint_ne_inner T J ν hJ J' ν' hJ' hz h ?_
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hyu
      exact Prod.ext ((D.bigonLast T J ν hJ J' ν' hJ').injective
        (h1.trans (D.bigonLast_corner T J ν hJ J' ν' hJ' k).symm)) h2
    rintro (h | h | h | h)
    exacts [hne 0 _ (.inl ⟨rfl, .inl rfl⟩) h, hne 0 _ (.inl ⟨rfl, .inr rfl⟩) h,
      hne 1 _ (.inr ⟨rfl, .inl rfl⟩) h, hne 1 _ (.inr ⟨rfl, .inr rfl⟩) h]
  · change D.renumberedPoint T J ν hJ J' ν' hJ' _ = _ at hx
    rw [hz] at hx
    exact absurd hx Sum.inr_ne_inl

end OrientedPlanarArcCode

end BarNatan
