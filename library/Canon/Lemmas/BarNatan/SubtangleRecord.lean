/-
The composite of a diagram cut open around a small tangle, with the tangle put back.
-/
import Canon.Lemmas.BarNatan.HoleCut
import Canon.Lemmas.BarNatan.PlanarAssoc
import Canon.Lemmas.BarNatan.SubtangleCut

/-!
# A cut diagram put together again

The diagram outside the disks, with one crossing in each small disk and the small tangle back in
its disk, is the diagram that was cut, up to a relabelling of the record.

## Main definitions and results

* `BarNatan.OrientedTangleDiagram.Subtangle.restPieces`, `fill`, `fillRegion`, `fillOrder`: the
  pieces, their regions and the closed curves through the seams, of which there is none.
* `BarNatan.OrientedTangleDiagram.Subtangle.isRelabelling_record`: the composite relabels to the
  diagram.
-/

noncomputable section

open CombinatorialMapB

namespace BarNatan.OrientedTangleDiagram.Subtangle

open ArcDiagram

variable {s₀ : List Bool} {U : OrientedTangleDiagram []} {L : OrientedTangleDiagram s₀}
  (S : Subtangle U L) (hL : IsCutShape L)

/-- The pieces around the crossings outside the tangle. -/
def restPieces (j : Fin S.restCount) : OrientedTangleDiagram (S.restStrings j) :=
  crossingPiece (U.oddOver (S.restCrossing j).1) _ (U.start_opp (S.restCrossing j).1)

/-- The pieces: the tangle in the first hole, the crossings outside in the others. -/
abbrev fill : ∀ i, OrientedTangleDiagram (S.strings i) := withActive L S.restPieces

/-- The dart of a piece at one of its ends. -/
def fillEnd : ∀ i : Fin (S.restCount + 1), Fin (S.strings i).length →
    Σ _ : Fin (S.fill i).numCrossings, Fin 4 :=
  Fin.cases (motive := fun i => Fin (S.strings i).length →
      Σ _ : Fin (S.fill i).numCrossings, Fin 4)
    (fun q => endDart hL q) fun _ p => ⟨(0 : Fin 1), p⟩

/-- The place in the diagram of a dart of a piece. -/
def place : ∀ i : Fin (S.restCount + 1), (Σ _ : Fin (S.fill i).numCrossings, Fin 4) →
    ArcEnd (Fin U.numCrossings) (fun _ => 4) 0 :=
  Fin.cases (motive := fun i => (Σ _ : Fin (S.fill i).numCrossings, Fin 4) →
      ArcEnd (Fin U.numCrossings) (fun _ => 4) 0)
    (fun y => S.dart y) fun j y => Sum.inr ⟨(S.restCrossing j).1, y.2⟩

theorem place_fillEnd (i : Fin (S.restCount + 1)) (p : Fin (S.strings i).length) :
    S.place i (S.fillEnd hL i p) = S.up hL (Sum.inr ⟨i, p⟩) := by
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

theorem pair_fillEnd (i : Fin (S.restCount + 1)) (p : Fin (S.strings i).length) :
    (S.fill i).arcs.pair (Sum.inl p) = Sum.inr (S.fillEnd hL i p) := by
  cases i using Fin.cases with
  | zero => exact pair_inl hL p
  | succ j => exact (crossingPiece_pair _ _ (U.start_opp (S.restCrossing j).1) p).1

include hL in
/-- An arc between two crossings of a piece is an arc of the diagram. -/
theorem pair_place (i : Fin (S.restCount + 1)) (y y' : Σ _ : Fin (S.fill i).numCrossings, Fin 4)
    (h : (S.fill i).arcs.pair (Sum.inr y) = Sum.inr y') :
    U.arcs.pair (S.place i y) = S.place i y' := by
  cases i using Fin.cases with
  | zero => exact S.pair_eq y y' h
  | succ j =>
    obtain ⟨c, p⟩ := y
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact absurd ((crossingPiece_pair _ _ (U.start_opp (S.restCrossing j).1) p).2.symm.trans h)
      Sum.inl_ne_inr

/-! ### The regions -/

include hL in
/-- A region of the tangle is at an end or is the inner one. -/
theorem region_cases (ℓ : Fin L.regions) :
    (∃ q, L.region (Sum.inl q) = ℓ) ∨ ℓ = L.region (Sum.inr S.innerDart) := by
  have hbij : Function.Bijective
      (fun o : Option (Fin s₀.length) => o.elim (L.region (Sum.inr S.innerDart))
        fun q => L.region (Sum.inl q)) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp [hL.regions_eq]⟩
    rintro (_ | q) (_ | q') h
    · rfl
    · exact absurd h.symm (S.innerDart_ne q')
    · exact absurd h (S.innerDart_ne q)
    · exact congrArg some (hL.region_end_injective h)
  obtain ⟨_ | q, h⟩ := hbij.2 ℓ
  exacts [.inr h.symm, .inl ⟨q, h⟩]

open Classical in
/-- The region of the diagram of a region of the tangle. -/
def tangleRegion (ℓ : Fin L.regions) : Fin U.regions :=
  if h : ∃ q, L.region (Sum.inl q) = ℓ then U.region (S.dart (endDart hL (finRotate _ h.choose)))
  else S.innerRegion

theorem tangleRegion_end (q : Fin s₀.length) :
    S.tangleRegion hL (L.region (Sum.inl q)) = U.region (S.dart (endDart hL (finRotate _ q))) := by
  have h : ∃ q', L.region (Sum.inl q') = L.region (Sum.inl q) := ⟨q, rfl⟩
  rw [tangleRegion, dif_pos h, hL.region_end_injective h.choose_spec]

theorem tangleRegion_dart (y : Σ _ : Fin L.numCrossings, Fin 4) :
    S.tangleRegion hL (L.region (Sum.inr y)) = U.region (S.dart y) := by
  by_cases hy : ∀ q, L.region (Sum.inl q) ≠ L.region (Sum.inr y)
  · rw [tangleRegion, dif_neg fun ⟨q, hq⟩ => hy q hq]
    exact (S.region_dart_of_inner hL hy).symm
  · obtain ⟨q, hq⟩ := not_forall_not.1 hy
    rw [S.region_dart_of_end hL hq.symm, ← hq, tangleRegion_end]

/-- The regions of the composite: those of the diagram. -/
def fillRegion : (S.code hL).PieceRegion S.fill → Fin U.regions :=
  Sum.elim (fun a => S.oldRegion a) fun y =>
    Fin.cases (motive := fun i => Fin (S.fill i).regions → Fin U.regions)
      (fun ℓ => S.tangleRegion hL ℓ)
      (fun j (q : Fin 4) => U.region (Sum.inr ⟨(S.restCrossing j).1, q + 1⟩)) y.1 y.2

theorem isRegionGluing_fillRegion : (S.code hL).IsRegionGluing S.fill (S.fillRegion hL) := by
  classical
  refine ⟨fun r => ?_, fun i p => ?_, fun i => ?_, fun f hseam hbase => ?_⟩
  · by_cases hr : r = S.innerRegion
    · refine ⟨Sum.inr ⟨0, L.region (Sum.inr S.innerDart)⟩, ?_⟩
      exact (S.tangleRegion_dart hL S.innerDart).trans hr.symm
    · exact ⟨Sum.inl (S.cutRegion ⟨r, hr⟩), S.oldRegion_cutRegion _⟩
  · cases i using Fin.cases with
    | zero =>
      show S.oldRegion (S.endRegion hL _) =
        S.tangleRegion hL (L.region (Sum.inl ((finRotate s₀.length).symm p)))
      rw [oldRegion_endRegion, tangleRegion_end]
      exact congrArg (fun a => U.region (S.dart (endDart hL a)))
        ((finRotate s₀.length).apply_symm_apply p).symm
    | succ j =>
      let q : Fin 4 := (S.restPieces j).region (Sum.inl ((finRotate 4).symm p))
      show S.oldRegion (S.endRegion hL _) = U.region (Sum.inr ⟨(S.restCrossing j).1, q + 1⟩)
      have hq : q + 1 = (p : Fin 4) := by
        dsimp only [q, restPieces]
        rw [(crossingPiece_region _ _ _ _).1, ← finRotate_apply]
        exact (finRotate 4).apply_symm_apply _
      rw [oldRegion_endRegion]
      exact congrArg (fun a : Fin 4 => U.region (Sum.inr ⟨(S.restCrossing j).1, a⟩)) hq.symm
  · cases i using Fin.cases with
    | zero =>
      let q : Fin s₀.length := (finRotate s₀.length).symm ⟨0, hL.length_pos⟩
      have hq : (q : ℕ) + 1 = s₀.length := val_finRotate_symm_add_one ⟨0, hL.length_pos⟩ rfl
      show S.oldRegion (S.endRegion hL (Sum.inr ⟨0, ⟨0, hL.length_pos⟩⟩)) =
        S.tangleRegion hL (L.base none)
      rw [← L.isRegions.2.2.1.1 q hq, oldRegion_endRegion, tangleRegion_end,
        Equiv.apply_symm_apply]
      rfl
    | succ j =>
      show S.oldRegion (S.endRegion hL _) =
        U.region (Sum.inr ⟨(S.restCrossing j).1, (3 : Fin 4) + 1⟩)
      rw [oldRegion_endRegion]
      exact congrArg (fun a : Fin 4 => U.region (Sum.inr ⟨(S.restCrossing j).1, a⟩))
        (show (⟨0, Nat.succ_pos 3⟩ : Fin 4) = 3 + 1 by decide)
  · let F : Fin U.regions → Bool := fun r =>
      if hr : r = S.innerRegion then f (Sum.inr ⟨0, L.region (Sum.inr S.innerDart)⟩)
      else f (Sum.inl (S.cutRegion ⟨r, hr⟩))
    have hold : ∀ a, F (S.oldRegion a) = f (Sum.inl a) := fun a => by
      simp only [F, dif_neg (S.oldRegion_ne a)]
      exact congrArg (fun a => f (Sum.inl a))
        (S.oldRegion_injective (S.oldRegion_cutRegion _))
    suffices key : ∀ a, f a = F (S.fillRegion hL a) from
      fun a b hab => (key a).trans ((congrArg F hab).trans (key b).symm)
    rintro (a | ⟨i, ℓ⟩)
    · exact (hold a).symm
    · cases i using Fin.cases with
      | zero =>
        show f (Sum.inr ⟨0, ℓ⟩) = F (S.tangleRegion hL ℓ)
        rcases S.region_cases hL ℓ with ⟨q, rfl⟩ | rfl
        · have h : f (Sum.inl (S.endRegion hL (Sum.inr ⟨0, finRotate _ q⟩))) =
              f (Sum.inr ⟨0, L.region (Sum.inl ((finRotate _).symm (finRotate _ q)))⟩) :=
            hseam 0 (finRotate _ q)
          rw [Equiv.symm_apply_apply] at h
          rw [tangleRegion_end, ← h]
          exact (hold _).symm.trans (congrArg F (S.oldRegion_endRegion hL _))
        · rw [tangleRegion_dart]
          show _ = F S.innerRegion
          simp only [F, dite_true]
      | succ j =>
        let q : Fin 4 := ℓ
        let p : Fin (S.strings j.succ).length := (q + 1 : Fin 4)
        show f (Sum.inr ⟨j.succ, ℓ⟩) = F (U.region (Sum.inr ⟨(S.restCrossing j).1, q + 1⟩))
        refine Eq.trans ?_ (congrArg F (S.oldRegion_endRegion hL (Sum.inr ⟨j.succ, p⟩)))
        rw [hold]
        refine Eq.trans ?_ (hseam j.succ p).symm
        show f (Sum.inr ⟨j.succ, ℓ⟩) = f (Sum.inr ⟨j.succ,
          (S.restPieces j).region (Sum.inl ((finRotate 4).symm (q + 1)))⟩)
        simp only [restPieces]
        rw [(crossingPiece_region _ _ _ _).1, ← finRotate_apply, Equiv.symm_apply_apply]

/-! ### The composite -/

/-- A marked point of the composite before the seams are closed. -/
abbrev FillPoint : Type :=
  SubstEnd (Fin (S.restCount + 1)) (fun i => (S.strings i).length) ([] : List Bool).length
    (fun i => Fin (S.fill i).numCrossings) fun _ _ => 4

include hL in
/-- No closed curve runs through the seams. -/
theorem isEmpty_seamLoop : IsEmpty ((S.code hL).SeamLoop S.fill) := by
  have ha := substArc_involutive (S.code hL).toPlanarArcCode.toArcDiagram
    fun i => (S.fill i).arcs
  have hb := substSeam_involutive (ι := Fin (S.restCount + 1))
    (ks := fun i => (S.strings i).length) (k := ([] : List Bool).length)
    (κ := fun i => Fin (S.fill i).numCrossings) (ls := fun _ _ => 4)
  refine ⟨fun c => ?_⟩
  obtain ⟨c, hc⟩ : ClosedCurve ha hb := c
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c
  rcases x with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩
  · exact Fin.elim0 q
  · refine hc (Sum.inr ⟨i, Sum.inr (S.fillEnd hL i p)⟩) (Quotient.sound ?_) rfl
    exact (curveSetoid ha hb).symm (Or.inl ⟨1, by
      rw [zpow_one, throughPerm_apply]
      exact congrArg (fun y => (Sum.inr ⟨i, y⟩ : S.FillPoint)) (S.pair_fillEnd hL i p)⟩)
  · refine hc (Sum.inr ⟨i, Sum.inr (S.fillEnd hL i p)⟩) (Quotient.sound ?_) rfl
    exact (curveSetoid ha hb).symm (Or.inr ⟨1, by
      rw [zpow_one, throughPerm_apply, hb]
      exact congrArg (fun y => (Sum.inr ⟨i, y⟩ : S.FillPoint)) (S.pair_fillEnd hL i p)⟩)
  · exact hc _ rfl rfl

/-- The order of the closed curves through the seams, of which there is none. -/
def fillOrder : Fin (Fintype.card ((S.code hL).SeamLoop S.fill)) ≃ (S.code hL).SeamLoop S.fill :=
  (Fintype.equivFin _).symm

/-- The diagram put together from the cut. -/
abbrev record : OrientedTangleDiagram [] :=
  (S.code hL).composite S.fill (S.fillRegion hL) (S.fillOrder hL) (S.isRegionGluing_fillRegion hL)

/-- The crossing in the diagram of a crossing of a piece. -/
def crossingPlace : ∀ i : Fin (S.restCount + 1), Fin (S.fill i).numCrossings → Fin U.numCrossings :=
  Fin.cases (motive := fun i => Fin (S.fill i).numCrossings → Fin U.numCrossings)
    S.crossing fun j _ => (S.restCrossing j).1

/-- The crossings of the composite are those of the diagram. -/
def sigmaCrossing : (Σ i, Fin (S.fill i).numCrossings) ≃ Fin U.numCrossings :=
  Equiv.ofBijective (fun y => S.crossingPlace y.1 y.2) <| by
    constructor
    · rintro ⟨i, c⟩ ⟨i', c'⟩ h
      cases i using Fin.cases with
      | zero =>
        cases i' using Fin.cases with
        | zero => rw [show c = c' from S.crossing_injective h]
        | succ j' => exact absurd ⟨c, h⟩ (S.restCrossing j').2
      | succ j =>
        cases i' using Fin.cases with
        | zero => exact absurd ⟨c', h.symm⟩ (S.restCrossing j).2
        | succ j' =>
          obtain rfl : j = j' :=
            Fin.ext (congrArg Fin.val (S.restCrossing.injective (Subtype.ext h)))
          rw [show c = c' from Subsingleton.elim (α := Fin 1) c c']
    · intro u
      by_cases hu : u ∈ Set.range S.crossing
      · obtain ⟨c, rfl⟩ := hu
        exact ⟨⟨0, c⟩, rfl⟩
      · obtain ⟨j, hj⟩ := S.restCrossing.surjective ⟨u, hu⟩
        exact ⟨⟨j.succ, (0 : Fin 1)⟩, congrArg Subtype.val hj⟩

/-- A crossing of the composite as a crossing of a piece. -/
def recordSplit : Fin (S.record hL).numCrossings ≃ Σ i, Fin (S.fill i).numCrossings :=
  finSigmaFinEquiv.symm

/-- The crossings of the composite, renumbered. -/
def recordCrossing : Fin (S.record hL).numCrossings ≃ Fin U.numCrossings :=
  (S.recordSplit hL).trans S.sigmaCrossing

/-- The turns of the darts at the crossings of the pieces. -/
def turn : ∀ i : Fin (S.restCount + 1), Fin (S.fill i).numCrossings → Fin 4 :=
  Fin.cases (motive := fun i => Fin (S.fill i).numCrossings → Fin 4) S.rot fun _ _ => 0

/-- The turns of the darts at the crossings of the composite. -/
def recordTurn (n : Fin (S.record hL).numCrossings) : Fin 4 :=
  S.turn (S.recordSplit hL n).1 (S.recordSplit hL n).2

/-- A dart of a piece among the marked points of the composite. -/
def recordEnd (i : Fin (S.restCount + 1)) (y : Σ _ : Fin (S.fill i).numCrossings, Fin 4) :
    ArcEnd (Fin (S.record hL).numCrossings) (fun _ => 4) 0 :=
  Sum.inr ⟨(S.recordSplit hL).symm ⟨i, y.1⟩, y.2⟩

theorem relabel_recordEnd (i : Fin (S.restCount + 1))
    (y : Σ _ : Fin (S.fill i).numCrossings, Fin 4) :
    TangleDiagram.relabel (S.recordCrossing hL) (S.recordTurn hL) (S.recordEnd hL i y) =
      S.place i y := by
  obtain ⟨c, p⟩ := y
  have hw : S.recordSplit hL ((S.recordSplit hL).symm ⟨i, c⟩) = ⟨i, c⟩ :=
    Equiv.apply_symm_apply _ _
  have hturn : S.recordTurn hL ((S.recordSplit hL).symm ⟨i, c⟩) = S.turn i c :=
    congrArg (fun w : (Σ i, Fin (S.fill i).numCrossings) => S.turn w.1 w.2) hw
  have hcross : S.recordCrossing hL ((S.recordSplit hL).symm ⟨i, c⟩) = S.crossingPlace i c :=
    congrArg S.sigmaCrossing hw
  show (Sum.inr ⟨S.recordCrossing hL _, p + S.recordTurn hL _⟩ :
    ArcEnd (Fin U.numCrossings) (fun _ => 4) 0) = _
  rw [hturn, hcross]
  cases i using Fin.cases with
  | zero => rfl
  | succ j => exact congrArg (fun a : Fin 4 => (Sum.inr ⟨(S.restCrossing j).1, a⟩ :
      ArcEnd (Fin U.numCrossings) (fun _ => 4) 0)) (add_zero (p : Fin 4))

theorem exists_recordEnd_eq (x : ArcEnd (Fin (S.record hL).numCrossings) (fun _ => 4) 0) :
    ∃ i y, x = S.recordEnd hL i y := by
  rcases x with q | ⟨n, p⟩
  · exact q.elim0
  · obtain ⟨⟨i, c⟩, rfl⟩ := (S.recordSplit hL).symm.surjective n
    exact ⟨i, ⟨c, p⟩, rfl⟩

/-- The arcs of the composite. -/
theorem pair_recordEnd (i : Fin (S.restCount + 1))
    (y : Σ _ : Fin (S.fill i).numCrossings, Fin 4) :
    ∃ i' y', (S.record hL).arcs.pair (S.recordEnd hL i y) = S.recordEnd hL i' y' ∧
      U.arcs.pair (S.place i y) = S.place i' y' := by
  let D := (S.code hL).toPlanarArcCode.toArcDiagram
  let P := fun i => (S.fill i).arcs
  have ha := substArc_involutive D P
  have hb := substSeam_involutive (ι := Fin (S.restCount + 1))
    (ks := fun i => (S.strings i).length) (k := ([] : List Bool).length)
    (κ := fun i => Fin (S.fill i).numCrossings) (ls := fun _ _ => 4)
  let incl : ∀ i, (Σ _ : Fin (S.fill i).numCrossings, Fin 4) →
      ArcEnd (Σ i, Fin (S.fill i).numCrossings) (fun _ => 4) ([] : List Bool).length :=
    fun i y => Sum.inr ⟨⟨i, y.1⟩, y.2⟩
  suffices ∃ i' y', through (substArc D P) substSeam (substIncl (incl i y)) =
      substIncl (incl i' y') ∧ U.arcs.pair (S.place i y) = S.place i' y' by
    obtain ⟨i', y', h1, h2⟩ := this
    refine ⟨i', y', ?_, h2⟩
    have h3 : (D.subst P).pair (incl i y) = incl i' y' :=
      substIncl_injective ((substIncl_subst_pair D P _).trans h1)
    show reindexEnd finSigmaFinEquiv ((D.subst P).pair (reindexEndSymm finSigmaFinEquiv
      (reindexEnd finSigmaFinEquiv (incl i y)))) = reindexEnd finSigmaFinEquiv (incl i' y')
    rw [reindexEndSymm_reindexEnd, h3]
  rcases hy : (S.fill i).arcs.pair (Sum.inr y) with q | y'
  · obtain ⟨i', p', hz⟩ : ∃ i' p', D.pair (Sum.inr ⟨i, q⟩) = Sum.inr ⟨i', p'⟩ := by
      rcases D.pair (Sum.inr ⟨i, q⟩) with q' | ⟨i', p'⟩
      · exact Fin.elim0 q'
      · exact ⟨i', p', rfl⟩
    refine ⟨i', S.fillEnd hL i' p', ?_, ?_⟩
    · refine through_eq_of_iterate ha hb rfl 2 ?_ rfl
      have h1 : substArc D P (substIncl (incl i y)) = (Sum.inr ⟨i, Sum.inl q⟩ : S.FillPoint) :=
        congrArg (fun x => (Sum.inr ⟨i, x⟩ : S.FillPoint)) hy
      rw [h1]
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
      have h3 : throughStep (substArc D P) substSeam (Sum.inr ⟨i, Sum.inl q⟩ : S.FillPoint) =
          Sum.inl (Sum.inr ⟨i', p'⟩) :=
        (if_neg Sum.inl_ne_inr).trans (congrArg Sum.inl hz)
      rw [h3]
      exact (if_neg Sum.inr_ne_inl).trans
        (congrArg (fun x => (Sum.inr ⟨i', x⟩ : S.FillPoint)) (S.pair_fillEnd hL i' p'))
    · have hyq : y = S.fillEnd hL i q := by
        have h := congrArg (S.fill i).arcs.pair hy
        rw [(S.fill i).arcs.pair_pair, S.pair_fillEnd hL] at h
        exact Sum.inr_injective h
      rw [hyq, place_fillEnd, place_fillEnd, ← up_pair]
      exact congrArg (S.up hL) hz
  · refine ⟨i, y', ?_, S.pair_place hL i y y' hy⟩
    exact through_eq_of_iterate ha hb rfl 0
      (congrArg (fun x => (Sum.inr ⟨i, x⟩ : S.FillPoint)) hy) rfl

theorem oddOver_recordEnd (n : Fin (S.record hL).numCrossings) :
    U.oddOver (S.recordCrossing hL n) =
      ((S.record hL).oddOver n != decide (S.recordTurn hL n = 1 ∨ S.recordTurn hL n = 3)) := by
  show U.oddOver (S.sigmaCrossing (S.recordSplit hL n)) =
    ((S.fill (S.recordSplit hL n).1).oddOver (S.recordSplit hL n).2 !=
      decide (S.turn (S.recordSplit hL n).1 (S.recordSplit hL n).2 = 1 ∨
        S.turn (S.recordSplit hL n).1 (S.recordSplit hL n).2 = 3))
  generalize S.recordSplit hL n = w
  obtain ⟨i, c⟩ := w
  cases i using Fin.cases with
  | zero => exact S.oddOver_eq c
  | succ j =>
    show U.oddOver (S.restCrossing j).1 =
      (U.oddOver (S.restCrossing j).1 != decide ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3))
    simp

theorem start_recordEnd (i : Fin (S.restCount + 1))
    (y : Σ _ : Fin (S.fill i).numCrossings, Fin 4) :
    (S.record hL).start (S.recordEnd hL i y) = U.start (S.place i y) := by
  show (S.fill (S.recordSplit hL ((S.recordSplit hL).symm ⟨i, y.1⟩)).1).start
    (Sum.inr ⟨(S.recordSplit hL ((S.recordSplit hL).symm ⟨i, y.1⟩)).2, y.2⟩) = _
  rw [Equiv.apply_symm_apply]
  cases i using Fin.cases with
  | zero => exact (S.start_eq y).symm
  | succ j => rfl

theorem region_recordEnd (i : Fin (S.restCount + 1))
    (y : Σ _ : Fin (S.fill i).numCrossings, Fin 4) :
    (S.record hL).region (S.recordEnd hL i y) = U.region (S.place i y) := by
  show S.fillRegion hL (Sum.inr ⟨(S.recordSplit hL ((S.recordSplit hL).symm ⟨i, y.1⟩)).1,
    (S.fill (S.recordSplit hL ((S.recordSplit hL).symm ⟨i, y.1⟩)).1).region
      (Sum.inr ⟨(S.recordSplit hL ((S.recordSplit hL).symm ⟨i, y.1⟩)).2, y.2⟩)⟩) = _
  rw [Equiv.apply_symm_apply]
  cases i using Fin.cases with
  | zero => exact S.tangleRegion_dart hL y
  | succ j =>
    obtain ⟨c, p⟩ := y
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    let q : Fin 4 := (S.restPieces j).region (Sum.inr ⟨(0 : Fin 1), p⟩)
    show U.region (Sum.inr ⟨(S.restCrossing j).1, q + 1⟩) =
      U.region (Sum.inr ⟨(S.restCrossing j).1, p⟩)
    dsimp only [q, restPieces]
    rw [(crossingPiece_region _ _ _ p).2, sub_add_cancel]

include hL in
theorem isEmpty_loops (i : Fin (S.restCount + 1)) : IsEmpty (Fin (S.fill i).arcs.loops) := by
  cases i using Fin.cases with
  | zero => exact ⟨fun l => Fin.elim0 (Fin.cast hL.loops_eq l)⟩
  | succ j => exact inferInstanceAs (IsEmpty (Fin 0))

/-- The closed curves of the diagram among those of the composite. -/
def recordLoop : Fin U.arcs.loops ≃ Fin (S.record hL).arcs.loops :=
  haveI := S.isEmpty_seamLoop hL
  haveI : IsEmpty (Σ i, Fin (S.fill i).arcs.loops) :=
    ⟨fun y => (S.isEmpty_loops hL y.1).false y.2⟩
  ((Equiv.sumEmpty (Fin U.arcs.loops) (Σ i, Fin (S.fill i).arcs.loops)).symm.trans
    (Equiv.sumEmpty _ ((S.code hL).SeamLoop S.fill)).symm).trans
      ((S.code hL).loopKind S.fill (S.fillOrder hL)).symm

theorem loopKind_recordLoop (l : Fin U.arcs.loops) :
    (S.code hL).loopKind S.fill (S.fillOrder hL) (S.recordLoop hL l) = Sum.inl (Sum.inl l) :=
  ((S.code hL).loopKind S.fill (S.fillOrder hL)).apply_symm_apply _

/-- **The diagram put together from the cut is the diagram, relabelled.** -/
theorem isRelabelling_record :
    (S.record hL).IsRelabelling U (S.recordCrossing hL) (S.recordTurn hL)
      (S.recordLoop hL).symm := by
  refine isRelabelling_of_map (fun x => ?_) (S.oddOver_recordEnd hL) (fun x => ?_) id
    (fun x => ?_) ?_ (fun l => ?_) fun l => ?_
  · obtain ⟨i, y, rfl⟩ := S.exists_recordEnd_eq hL x
    obtain ⟨i', y', h1, h2⟩ := S.pair_recordEnd hL i y
    rw [relabel_recordEnd, h2, h1, relabel_recordEnd]
  · obtain ⟨i, y, rfl⟩ := S.exists_recordEnd_eq hL x
    rw [relabel_recordEnd, start_recordEnd]
  · obtain ⟨i, y, rfl⟩ := S.exists_recordEnd_eq hL x
    rw [relabel_recordEnd, region_recordEnd]
    rfl
  · exact (S.oldRegion_cutRegion ⟨U.base none, S.base_ne⟩).symm
  · obtain ⟨l, rfl⟩ := (S.recordLoop hL).surjective l
    rw [Equiv.symm_apply_apply]
    refine Eq.trans ?_ (congrFun Sym2.map_id _).symm
    show _ = OrientedPlanarArcCode.compositeSides _ _ _
    unfold OrientedPlanarArcCode.compositeSides
    rw [loopKind_recordLoop]
    exact (S.map_oldRegion_cutSides l).symm
  · obtain ⟨l, rfl⟩ := (S.recordLoop hL).surjective l
    rw [Equiv.symm_apply_apply, id_eq]
    show _ = OrientedPlanarArcCode.compositeLeft _ _ _
    unfold OrientedPlanarArcCode.compositeLeft
    rw [loopKind_recordLoop]
    exact (S.oldRegion_cutRegion ⟨U.left l,
      fun h => S.sides_ne l (show S.innerRegion ∈ U.sides l from h ▸ U.left_mem l)⟩).symm

end BarNatan.OrientedTangleDiagram.Subtangle

end
