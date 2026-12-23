/-
A hole whose crossings are passed straight through, against the hole without crossings.
-/
import Canon.Bridge.Proofs.BarNatan.CompositeStrands

/-!
# Erasing the crossings of a hole

Two diagrams in the hole `0`: `L` without crossings, and `L'` whose strands, run straight through
its crossings, join the ends as the arcs of `L` do.  Then the composite with `L` is the composite
with `L'` with the crossings in the hole erased: this file compares their places, strands and
crossings.

## Main definitions and results

* `BarNatan.HoleRetraction`: the hypotheses on the two diagrams;
* `BarNatan.OrientedPlanarArcCode.holeIncl`, `holeBack`: the two maps of places;
* `BarNatan.OrientedPlanarArcCode.numComponents_hole`: the components are as many;
* `BarNatan.OrientedPlanarArcCode.crossIncl`: a crossing outside the hole in the other composite.
-/

namespace BarNatan

open ArcDiagram
open Canon.LinkHomology (MarkedPoint SameThrough)

/-- The strands of `L'` retract onto the arcs of `L`: every marked point gets an end of its
strand. -/
structure HoleRetraction {s₀ : List Bool} (L L' : OrientedTangleDiagram s₀) where
  /-- The diagram `L` has no crossings. -/
  noCrossing : IsEmpty (Fin L.numCrossings)
  /-- The diagram `L` has no closed curves. -/
  loops : L.arcs.loops = 0
  /-- The diagram `L'` has no closed curves without crossings. -/
  loops' : L'.arcs.loops = 0
  /-- Every strand of `L'` meets a crossing. -/
  pair_end : ∀ q, ∃ c p, L'.arcs.pair (Sum.inl q) = Sum.inr ⟨c, p⟩
  /-- The strands of `L'` join the ends as the arcs of `L` do. -/
  through : ∀ q q', L.arcs.pair (Sum.inl q) = Sum.inl q' →
    L'.toTangleDiagram.LeadsTo (Sum.inl q) q'
  /-- An end on the strand through a marked point. -/
  rep : ArcEnd (Fin L'.numCrossings) (fun _ => 4) s₀.length → Fin s₀.length
  /-- An end is its own end. -/
  rep_end : ∀ q, rep (Sum.inl q) = q
  /-- The chosen end is reached from each dart. -/
  rep_leads : ∀ c p, L'.toTangleDiagram.LeadsTo (Sum.inr ⟨c, p⟩) (rep (Sum.inr ⟨c, p⟩))
  /-- The two ends of an arc get one arc of `L`. -/
  rep_pair : ∀ u, rep (L'.arcs.pair u) = rep u ∨
    L.arcs.pair (Sum.inl (rep u)) = Sum.inl (rep (L'.arcs.pair u))
  /-- Opposite darts get one arc of `L`. -/
  rep_opp : ∀ c (p : Fin 4), rep (Sum.inr ⟨c, p + 2⟩) = rep (Sum.inr ⟨c, p⟩) ∨
    L.arcs.pair (Sum.inl (rep (Sum.inr ⟨c, p⟩))) = Sum.inl (rep (Sum.inr ⟨c, p + 2⟩))

namespace OrientedPlanarArcCode

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (h : HoleRetraction L L')
  (T : ∀ j, OrientedTangleDiagram (ss j))

/-- A marked point of a piece of the first composite in the second one. -/
def holeEnd : ∀ j : Fin (d + 1),
    ArcEnd (Fin (withActive L T j).numCrossings) (fun _ => 4)
        (withActiveString s₀ ss j).length →
      ArcEnd (Fin (withActive L' T j).numCrossings) (fun _ => 4)
        (withActiveString s₀ ss j).length :=
  Fin.cases (Sum.elim Sum.inl fun y => (h.noCrossing.false y.1).elim) fun _ => id

/-- A place of the composite with `L` in the composite with `L'`. -/
def holeIncl : Place (withActive L T) → Place (withActive L' T)
  | Sum.inl z => Sum.inl z
  | Sum.inr ⟨j, u⟩ => Sum.inr ⟨j, holeEnd h T j u⟩

/-- A marked point of a piece of the second composite retracted into the first. -/
def backEnd : ∀ j : Fin (d + 1),
    ArcEnd (Fin (withActive L' T j).numCrossings) (fun _ => 4)
        (withActiveString s₀ ss j).length →
      ArcEnd (Fin (withActive L T j).numCrossings) (fun _ => 4)
        (withActiveString s₀ ss j).length :=
  Fin.cases (fun u => Sum.inl (h.rep u)) fun _ => id

/-- A place of the composite with `L'` retracted onto the composite with `L`. -/
def holeBack : Place (withActive L' T) → Place (withActive L T)
  | Sum.inl z => Sum.inl z
  | Sum.inr ⟨j, u⟩ => Sum.inr ⟨j, backEnd h T j u⟩

/-- An end of the hole, as a place. -/
abbrev holePlace (M : OrientedTangleDiagram s₀) (q : Fin s₀.length) : Place (withActive M T) :=
  Sum.inr ⟨0, Sum.inl q⟩

theorem holeBack_holeIncl (u : Place (withActive L T)) :
    holeBack h T (holeIncl h T u) = u := by
  rcases u with z | ⟨j, u⟩
  · rfl
  cases j using Fin.cases with
  | zero =>
    rcases u with q | ⟨c, p⟩
    · exact congrArg (fun q => (Sum.inr ⟨0, Sum.inl q⟩ : Place (withActive L T))) (h.rep_end q)
    · exact (h.noCrossing.false c).elim
  | succ j => rfl

theorem holeIncl_injective : Function.Injective (holeIncl h T) :=
  Function.LeftInverse.injective (holeBack_holeIncl h T)

theorem holeIncl_seam (u : Place (withActive L T)) :
    holeIncl h T (substSeam u) = substSeam (holeIncl h T u) := by
  rcases u with (q | ⟨j, p⟩) | ⟨j, u⟩
  · rfl
  · cases j using Fin.cases <;> rfl
  · cases j using Fin.cases with
    | zero =>
      rcases u with q | ⟨c, p⟩
      · rfl
      · exact (h.noCrossing.false c).elim
    | succ j => rcases u with q | ⟨c, p⟩ <;> rfl

theorem holeIncl_arc {u : Place (withActive L T)} (hu : ∀ q, u ≠ holePlace T L q) :
    holeIncl h T (substArc D.toPlanarArcCode.toArcDiagram (fun i => (withActive L T i).arcs) u) =
      substArc D.toPlanarArcCode.toArcDiagram (fun i => (withActive L' T i).arcs)
        (holeIncl h T u) := by
  rcases u with z | ⟨j, u⟩
  · rfl
  · cases j using Fin.cases with
    | zero =>
      rcases u with q | ⟨c, p⟩
      · exact absurd rfl (hu q)
      · exact (h.noCrossing.false c).elim
    | succ j => rfl

variable {S : Finset (Fin (d + 1))}

/-- A strand inside the hole is on one strand of the composite. -/
theorem placeRel_of_leadsTo (hS : (0 : Fin (d + 1)) ∈ S)
    {u : ArcEnd (Fin L'.numCrossings) (fun _ => 4) s₀.length} {q : Fin s₀.length}
    (hu : L'.toTangleDiagram.LeadsTo u q) :
    D.PlaceRel (withActive L' T) S (Sum.inr ⟨0, u⟩) (holePlace T L' q) := by
  have key : ∀ n, D.PlaceRel (withActive L' T) S (Sum.inr ⟨0, u⟩)
      (Sum.inr ⟨0, L'.toTangleDiagram.follow n u⟩) := by
    intro n
    induction n with
    | zero => exact .rel _ _ (.inl rfl)
    | succ n ih =>
      have hnext : ∀ w : ArcEnd (Fin L'.numCrossings) (fun _ => 4) s₀.length,
          D.PlaceRel (withActive L' T) S (Sum.inr ⟨0, w⟩) (Sum.inr ⟨0,
            Sum.elim Sum.inl (fun y => L'.arcs.pair (Sum.inr ⟨y.1, (y.2 : Fin 4) + 2⟩)) w⟩) := by
        rintro (q | ⟨c, p⟩)
        · exact .refl _
        · refine .trans _ (Sum.inr ⟨0, Sum.inr ⟨c, (p : Fin 4) + 2⟩⟩) _ (.rel _ _ (.inr ?_))
            (.rel _ _ (.inl rfl))
          simp [passSeam, hS]
      rw [show L'.toTangleDiagram.follow (n + 1) u = _ from Function.iterate_succ_apply' _ n _]
      exact .trans _ _ _ ih (hnext _)
  have h2 := key (2 * L'.numCrossings)
  rwa [hu] at h2

include h in
/-- An arc of `L` is a strand of `L'`. -/
theorem placeRel_pair (hS : (0 : Fin (d + 1)) ∈ S) {q q' : Fin s₀.length}
    (hq : L.arcs.pair (Sum.inl q) = Sum.inl q') :
    D.PlaceRel (withActive L' T) S (holePlace T L' q) (holePlace T L' q') :=
  D.placeRel_of_leadsTo T hS (h.through q q' hq)

/-- Strands of the composite with `L` are strands of that with `L'`. -/
theorem placeRel_holeIncl (hS : (0 : Fin (d + 1)) ∈ S) {u v : Place (withActive L T)}
    (huv : D.PlaceRel (withActive L T) S u v) :
    D.PlaceRel (withActive L' T) S (holeIncl h T u) (holeIncl h T v) := by
  induction huv with
  | rel a b hab =>
    rcases hab with rfl | rfl
    · by_cases ha : ∀ q, a ≠ holePlace T L q
      · exact .rel _ _ (.inl (D.holeIncl_arc h T ha))
      · push Not at ha
        obtain ⟨q, rfl⟩ := ha
        show D.PlaceRel (withActive L' T) S (holePlace T L' q)
          (Sum.inr ⟨0, holeEnd h T 0 (L.arcs.pair (Sum.inl q))⟩)
        rcases hq : L.arcs.pair (Sum.inl q) with q' | ⟨c, p⟩
        · exact D.placeRel_pair h T hS hq
        · exact (h.noCrossing.false c).elim
    · refine .rel _ _ (.inr ?_)
      rcases a with (q | ⟨j, p⟩) | ⟨j, a⟩
      · rfl
      · cases j using Fin.cases <;> rfl
      · cases j using Fin.cases with
        | zero =>
          rcases a with q | ⟨c, p⟩
          · rfl
          · exact (h.noCrossing.false c).elim
        | succ j => rcases a with q | ⟨c, p⟩ <;> rfl
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- Strands of the composite with `L'` retract to strands of that with `L`. -/
theorem placeRel_holeBack {u v : Place (withActive L' T)}
    (huv : D.PlaceRel (withActive L' T) S u v) :
    D.PlaceRel (withActive L T) S (holeBack h T u) (holeBack h T v) := by
  have hrep : ∀ {a b : Fin s₀.length}, (b = a ∨ L.arcs.pair (Sum.inl a) = Sum.inl b) →
      D.PlaceRel (withActive L T) S (holePlace T L a) (holePlace T L b) := by
    rintro a b (rfl | hab)
    · exact .refl _
    · refine .rel _ _ (.inl ?_)
      exact congrArg (fun w => (Sum.inr ⟨0, w⟩ : Place (withActive L T))) hab.symm
  induction huv with
  | rel a b hab =>
    rcases hab with rfl | rfl
    · rcases a with z | ⟨j, a⟩
      · exact .rel _ _ (.inl rfl)
      · cases j using Fin.cases with
        | zero => exact hrep (h.rep_pair a)
        | succ j => exact .rel _ _ (.inl rfl)
    · rcases a with (q | ⟨j, p⟩) | ⟨j, a⟩
      · exact .rel _ _ (.inr rfl)
      · refine .rel _ _ (.inr ?_)
        cases j using Fin.cases with
        | zero =>
          exact congrArg (fun w => (Sum.inr ⟨0, Sum.inl w⟩ : Place (withActive L T)))
            (h.rep_end p)
        | succ j => rfl
      · cases j using Fin.cases with
        | zero =>
          rcases a with q | ⟨c, p⟩
          · refine .rel _ _ (.inr ?_)
            exact congrArg (fun w => (Sum.inl (Sum.inr ⟨0, w⟩) : Place (withActive L T)))
              (h.rep_end q).symm
          · show D.PlaceRel (withActive L T) S (holePlace T L (h.rep (Sum.inr ⟨c, p⟩)))
              (holePlace T L (h.rep (Sum.inr ⟨c, if (0 : Fin (d + 1)) ∈ S then (p : Fin 4) + 2
                else p⟩)))
            by_cases hS : (0 : Fin (d + 1)) ∈ S
            · rw [if_pos hS]
              exact hrep (h.rep_opp c p)
            · rw [if_neg hS]
              exact .refl _
        | succ j =>
          refine .rel _ _ (.inr ?_)
          rcases a with q | ⟨c, p⟩ <;> rfl
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- A place is on the strand of its retraction. -/
theorem placeRel_holeIncl_holeBack (hS : (0 : Fin (d + 1)) ∈ S) (u : Place (withActive L' T)) :
    D.PlaceRel (withActive L' T) S u (holeIncl h T (holeBack h T u)) := by
  rcases u with z | ⟨j, u⟩
  · exact .refl _
  cases j using Fin.cases with
  | zero =>
    show D.PlaceRel (withActive L' T) S (Sum.inr ⟨0, u⟩) (holePlace T L' (h.rep u))
    rcases u with q | ⟨c, p⟩
    · erw [h.rep_end q]
      exact .refl _
    · exact D.placeRel_of_leadsTo T hS (h.rep_leads c p)
  | succ j => exact .refl _

theorem placeRel_holeIncl_iff (hS : (0 : Fin (d + 1)) ∈ S) (u v : Place (withActive L T)) :
    D.PlaceRel (withActive L' T) S (holeIncl h T u) (holeIncl h T v) ↔
      D.PlaceRel (withActive L T) S u v := by
  refine ⟨fun huv => ?_, D.placeRel_holeIncl h T hS⟩
  have := D.placeRel_holeBack h T huv
  rwa [holeBack_holeIncl, holeBack_holeIncl] at this

include h in
/-- The two composites have as many strands. -/
theorem card_strands_hole :
    Nat.card (Quotient (D.strandSetoid (withActive L T))) =
      Nat.card (Quotient (D.strandSetoid (withActive L' T))) := by
  refine Nat.card_congr ⟨Quotient.map (holeIncl h T)
    (fun _ _ => D.placeRel_holeIncl h T (Finset.mem_univ _)),
    Quotient.map (holeBack h T) (fun _ _ => D.placeRel_holeBack h T), fun x => ?_, fun x => ?_⟩
  · induction x using Quotient.ind with
    | _ u => exact congrArg (Quotient.mk _) (holeBack_holeIncl h T u)
  · induction x using Quotient.ind with
    | _ u =>
      exact Quotient.sound (.symm _ _ (D.placeRel_holeIncl_holeBack h T (Finset.mem_univ _) u))

variable {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

include h in
/-- The two codes have as many components. -/
theorem numComponents_hole :
    (D.composite (withActive L T) J ν hJ).linkCode.numComponents =
      (D.composite (withActive L' T) J' ν' hJ').linkCode.numComponents := by
  rw [numComponents_composite, numComponents_composite, D.card_strands_hole h T,
    Fin.sum_univ_succ, Fin.sum_univ_succ]
  show _ + (L.arcs.loops + _) = _ + (L'.arcs.loops + _)
  rw [h.loops, h.loops']
  rfl

/-- A crossing of the first composite, which lies outside the hole, in the second one. -/
def crossIncl (k : Fin (D.composite (withActive L T) J ν hJ).numCrossings) :
    Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings :=
  let w : Σ i, Fin (withActive L T i).numCrossings := finSigmaFinEquiv.symm k
  finSigmaFinEquiv (⟨w.1, Fin.cases (motive := fun i => Fin (withActive L T i).numCrossings →
      Fin (withActive L' T i).numCrossings)
    (fun c => (h.noCrossing.false c).elim) (fun _ => id) w.1 w.2⟩ :
      Σ i, Fin (withActive L' T i).numCrossings)

theorem crossIncl_succ (j : Fin d) (c : Fin (T j).numCrossings) :
    D.crossIncl h T J ν hJ J' ν' hJ'
        (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive L T i).numCrossings)) =
      finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive L' T i).numCrossings) := by
  unfold crossIncl
  rw [Equiv.symm_apply_apply]
  rfl

include h in
theorem exists_succ_eq (k : Fin (D.composite (withActive L T) J ν hJ).numCrossings) :
    ∃ (j : Fin d) (c : Fin (T j).numCrossings),
      finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive L T i).numCrossings) = k := by
  obtain ⟨⟨i, c⟩, rfl⟩ := finSigmaFinEquiv.surjective k
  cases i using Fin.cases with
  | zero => exact (h.noCrossing.false c).elim
  | succ j => exact ⟨j, c, rfl⟩

/-- The crossings keep their order, behind those in the hole. -/
theorem val_crossIncl (k : Fin (D.composite (withActive L T) J ν hJ).numCrossings) :
    (D.crossIncl h T J ν hJ J' ν' hJ' k : ℕ) = L'.numCrossings + k := by
  obtain ⟨j, c, rfl⟩ := D.exists_succ_eq h T J ν hJ k
  rw [crossIncl_succ, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
  have hL : L.numCrossings = 0 :=
    Fintype.card_fin L.numCrossings ▸ Fintype.card_eq_zero_iff.2 h.noCrossing
  have key : ∀ M : OrientedTangleDiagram s₀,
      (∑ i : Fin j.succ.1, (withActive M T (Fin.castLE j.succ.2.le i)).numCrossings) =
        M.numCrossings + ∑ i : Fin j.1, (T (Fin.castLE j.2.le i)).numCrossings := by
    intro M
    refine (Fin.sum_univ_succ (n := j.1) _).trans ?_
    rfl
  dsimp only
  rw [key, key, hL]
  omega

theorem strictMono_crossIncl : StrictMono (D.crossIncl h T J ν hJ J' ν' hJ') := fun a b hab => by
  rw [Fin.lt_def, val_crossIncl, val_crossIncl]
  exact Nat.add_lt_add_left hab _

/-- The crossings in the hole are those that come first. -/
theorem mem_range_crossIncl_iff (k : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings) :
    k ∈ Set.range (D.crossIncl h T J ν hJ J' ν' hJ') ↔
      k ∉ D.crossingsIn (withActive L' T) J' ν' hJ' {0} := by
  obtain ⟨⟨i, c⟩, rfl⟩ := finSigmaFinEquiv.surjective k
  have hmem : finSigmaFinEquiv (⟨i, c⟩ : Σ i, Fin (withActive L' T i).numCrossings) ∈
      D.crossingsIn (withActive L' T) J' ν' hJ' {0} ↔ i = 0 := by
    refine (@Finset.mem_filter _ _ _ _ _).trans ⟨fun h => ?_, fun h => ⟨Finset.mem_univ _, ?_⟩⟩
    · simpa using h.2
    · simpa using h
  refine Iff.trans ?_ (not_congr hmem).symm
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨j, e, rfl⟩ := D.exists_succ_eq h T J ν hJ k
    rw [crossIncl_succ] at hk
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 (finSigmaFinEquiv.injective hk)
    exact Fin.succ_ne_zero j
  · intro hi
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
    exact ⟨_, D.crossIncl_succ h T J ν hJ J' ν' hJ' j c⟩

omit J' ν' hJ' in
theorem start_composite_succ (j : Fin d) (c : Fin (T j).numCrossings) (p : Fin 4) :
    (D.composite (withActive L T) J ν hJ).start (Sum.inr
        ⟨finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive L T i).numCrossings), p⟩) =
      (T j).start (Sum.inr ⟨c, p⟩) := by
  show (fun w : Σ i, Fin (withActive L T i).numCrossings =>
    (withActive L T w.1).start (Sum.inr ⟨w.2, p⟩)) (finSigmaFinEquiv.symm (finSigmaFinEquiv
      (⟨j.succ, c⟩ : Σ i, Fin (withActive L T i).numCrossings))) = _
  rw [Equiv.symm_apply_apply]
  rfl

omit J' ν' hJ' in
theorem oddOver_composite_succ (j : Fin d) (c : Fin (T j).numCrossings) :
    (OrientedTangleDiagram.toPD (D.composite (withActive L T) J ν hJ)).oddOver
        (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive L T i).numCrossings)) =
      (T j).oddOver c := by
  have h' : (OrientedTangleDiagram.toPD (D.composite (withActive L T) J ν hJ)).oddOver
      (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive L T i).numCrossings)) =
      (D.composite (withActive L T) J ν hJ).oddOver
        (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive L T i).numCrossings)) := by
    simp [Diagram.PD.oddOver, OrientedTangleDiagram.toPD, Diagram.PD.overOfOdd]
  refine h'.trans ?_
  show (fun w : Σ i, Fin (withActive L T i).numCrossings => (withActive L T w.1).oddOver w.2)
    (finSigmaFinEquiv.symm (finSigmaFinEquiv
      (⟨j.succ, c⟩ : Σ i, Fin (withActive L T i).numCrossings))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- A crossing outside the hole keeps its sign. -/
theorem isPositive_crossIncl (k : Fin (D.composite (withActive L T) J ν hJ).numCrossings) :
    (D.composite (withActive L' T) J' ν' hJ').linkCode.isPositive
        (D.crossIncl h T J ν hJ J' ν' hJ' k) =
      (D.composite (withActive L T) J ν hJ).linkCode.isPositive k := by
  obtain ⟨j, c, rfl⟩ := D.exists_succ_eq h T J ν hJ k
  rw [crossIncl_succ]
  have key : ∀ {a a' b b' : Bool} {o o' : Bool}, a = a' → b = b' → o = o' →
      ((a == b) != o) = ((a' == b') != o') := by
    rintro a a' b b' o o' rfl rfl rfl
    rfl
  exact key ((D.start_composite_succ T J' ν' hJ' j c 0).trans
      (D.start_composite_succ T J ν hJ j c 0).symm)
    ((D.start_composite_succ T J' ν' hJ' j c 1).trans (D.start_composite_succ T J ν hJ j c 1).symm)
    ((D.oddOver_composite_succ T J' ν' hJ' j c).trans
      (D.oddOver_composite_succ T J ν hJ j c).symm)

/-- A dart outside the hole keeps its slot. -/
theorem dartSlot_crossIncl (k : Fin (D.composite (withActive L T) J ν hJ).numCrossings)
    (p : Fin 4) :
    (D.composite (withActive L' T) J' ν' hJ').dartSlot (D.crossIncl h T J ν hJ J' ν' hJ' k) p =
      Prod.map (D.crossIncl h T J ν hJ J' ν' hJ') id
        ((D.composite (withActive L T) J ν hJ).dartSlot k p) := by
  obtain ⟨j, c, rfl⟩ := D.exists_succ_eq h T J ν hJ k
  rw [crossIncl_succ]
  refine Prod.ext (D.crossIncl_succ h T J ν hJ J' ν' hJ' j c).symm ?_
  have key : ∀ {o o' a a' b b' : Bool}, o = o' → a = a' → b = b' →
      ((ZMod.finEquiv 4).symm ((show ZMod 4 from p) -
          bif o then (bif a then 2 else 0) else bif b then 3 else 1) : Fin 4) =
        (ZMod.finEquiv 4).symm ((show ZMod 4 from p) -
          bif o' then (bif a' then 2 else 0) else bif b' then 3 else 1) := by
    rintro o o' a a' b b' rfl rfl rfl
    rfl
  exact key ((D.oddOver_composite_succ T J' ν' hJ' j c).trans
      (D.oddOver_composite_succ T J ν hJ j c).symm)
    ((D.start_composite_succ T J' ν' hJ' j c 0).trans (D.start_composite_succ T J ν hJ j c 0).symm)
    ((D.start_composite_succ T J' ν' hJ' j c 1).trans (D.start_composite_succ T J ν hJ j c 1).symm)

end OrientedPlanarArcCode

end BarNatan
