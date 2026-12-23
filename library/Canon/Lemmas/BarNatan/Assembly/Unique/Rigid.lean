/-
Tangle diagrams in a small disk that are determined by the curves that an exchange keeps.
-/
import Canon.Lemmas.BarNatan.Assembly.Unique.Exchange

/-!
# Rigid tangle diagrams in a small disk

The curves that an exchange keeps determine where a rigid tangle diagram lies in the record: the
arcs between its crossings are not kept, and they are told apart by their directions and by the
heights of their ends.

## Main definitions and results

* `BarNatan.OrientedTangleDiagram.IsRigid`: a tangle diagram without closed curves, whose arcs
  between crossings are told apart by their directions and heights.
* `BarNatan.Exchange.cross_eq_of_isRigid`, `BarNatan.Exchange.inner_eq_of_isRigid`: exchanges that
  keep the same curves agree on a rigid tangle diagram.
-/

namespace BarNatan

open ArcDiagram

variable {s₀ s : List Bool}

namespace OrientedTangleDiagram

variable (L : OrientedTangleDiagram s)

/-- The strand at a dart passes under the other strand at the crossing. -/
def isUnder (x : Σ _ : Fin L.numCrossings, Fin 4) : Bool :=
  L.oddOver x.1 != decide (x.2 = 1 ∨ x.2 = 3)

/-- A tangle diagram is **rigid** if it has no closed curves, if its ends lead to crossings, if
every crossing is an end of an arc between crossings, and if the darts where such arcs start are
told apart by the direction and by the heights of the arc at its ends. -/
structure IsRigid : Prop where
  loops_eq : L.arcs.loops = 0
  exists_dart : ∀ q, ∃ x, L.arcs.pair (Sum.inl q) = Sum.inr x
  exists_arc : ∀ c, ∃ p x, L.arcs.pair (Sum.inr ⟨c, p⟩) = Sum.inr x
  eq_of_arc : ∀ x x' y y', L.arcs.pair (Sum.inr x) = Sum.inr x' →
    L.arcs.pair (Sum.inr y) = Sum.inr y' → L.start (Sum.inr x) = L.start (Sum.inr y) →
    L.isUnder x = L.isUnder y → L.isUnder x' = L.isUnder y' → x = y

/-- The two ends of a curve have different directions. -/
theorem eq_of_thru_eq {x y : ArcEnd (Fin L.numCrossings) (fun _ => 4) s.length}
    (h : (Curves.thru x : L.Strand) = Curves.thru y) (hs : L.start x = L.start y) : x = y := by
  rcases Curves.eq_or_eq_of_thru L.arcs.pair_pair h with rfl | rfl
  · rfl
  · rw [L.start_pair] at hs
    exact absurd hs (by cases L.start x <;> decide)

end OrientedTangleDiagram

namespace OrientedPlanarArcCode.Presentation

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool}
  {D : OrientedPlanarArcCode ι ss s} {V : ∀ i, OrientedTangleDiagram (ss i)}
  {X : OrientedTangleDiagram s} (P : D.Presentation V X) (i : ι)

/-- A dart of a record in a hole, as a dart of the record put together. -/
def dart (x : Σ _ : Fin (V i).numCrossings, Fin 4) : Σ _ : Fin X.numCrossings, Fin 4 :=
  ⟨P.cross ⟨i, x.1⟩, x.2 + P.turn ⟨i, x.1⟩⟩

theorem inner_thru (x) :
    P.inner ⟨i, Curves.thru (Sum.inr x)⟩ = Curves.thru (Sum.inr (P.dart i x)) :=
  P.inner_dart i x.1 x.2

theorem start_dart (x) : X.start (Sum.inr (P.dart i x)) = (V i).start (Sum.inr x) :=
  P.start_cross ⟨i, x.1⟩ x.2

theorem isUnder_dart (x) : X.isUnder (P.dart i x) = (V i).isUnder x := by
  unfold OrientedTangleDiagram.isUnder
  refine (congrArg (· != _) (P.oddOver_cross ⟨i, x.1⟩)).trans ?_
  change (((V i).oddOver x.1 != decide (P.turn ⟨i, x.1⟩ = 1 ∨ P.turn ⟨i, x.1⟩ = 3)) !=
    decide (x.2 + P.turn ⟨i, x.1⟩ = 1 ∨ x.2 + P.turn ⟨i, x.1⟩ = 3)) =
    ((V i).oddOver x.1 != decide (x.2 = 1 ∨ x.2 = 3))
  generalize (V i).oddOver x.1 = b
  generalize P.turn ⟨i, x.1⟩ = r
  generalize (x.2 : Fin 4) = p
  revert b r p
  decide

theorem dart_injective : Function.Injective (P.dart i) := by
  rintro ⟨c, p⟩ ⟨c', p'⟩ h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj h
  obtain rfl : c = c' := eq_of_heq (Sigma.mk.inj (P.cross.injective h1)).2
  exact congrArg _ (add_right_cancel (eq_of_heq h2))

theorem pair_dart {x x'} (h : (V i).arcs.pair (Sum.inr x) = Sum.inr x') :
    X.arcs.pair (Sum.inr (P.dart i x)) = Sum.inr (P.dart i x') := by
  have h1 : (Curves.thru (Sum.inr (P.dart i x)) : X.Strand) =
      Curves.thru (Sum.inr (P.dart i x')) := by
    rw [← P.inner_thru, ← P.inner_thru, ← h, Curves.thru_apply]
  refine ((Curves.eq_or_eq_of_thru X.arcs.pair_pair h1).resolve_left fun h2 => ?_).symm
  exact (V i).arcs.pair_ne _ (h.trans (congrArg _ (P.dart_injective i (Sum.inr_injective h2))))

end OrientedPlanarArcCode.Presentation

namespace Exchange

variable {L L' : OrientedTangleDiagram s₀} {X Y : OrientedTangleDiagram s} {E F : Exchange L L' X Y}
  (h : ∀ u v, E.Keeps u v ↔ F.Keeps u v)

include h in
/-- A curve inside the small disk is not kept. -/
theorem notMem_range_rest {c : L.Strand} (hc : ∀ q, Curves.thru (Sum.inl q) ≠ c) :
    E.before.inner ⟨0, c⟩ ∉ Set.range F.before.rest := by
  rintro ⟨o, ho⟩
  obtain ⟨o', ho', -⟩ := (h _ _).2 ⟨o, ho, rfl⟩
  obtain ⟨q, hq⟩ := E.before.isGlued_rest.exists_seam ho'
  exact hc q hq

include h in
/-- A curve inside the small disk is a curve inside the other one. -/
theorem exists_inner_eq {c : L.Strand} (hc : ∀ q, Curves.thru (Sum.inl q) ≠ c) :
    ∃ c', F.before.inner ⟨0, c'⟩ = E.before.inner ⟨0, c⟩ ∧ ∀ q, Curves.thru (Sum.inl q) ≠ c' := by
  have h1 := notMem_range_rest h hc
  obtain ⟨c', hc'⟩ := (F.before.isGlued_rest.cover _).resolve_left h1
  refine ⟨c', hc', ?_⟩
  rintro q rfl
  exact h1 ⟨_, (F.before.isGlued_rest.seam q).trans hc'⟩

include h in
/-- The arcs between the crossings of a rigid tangle diagram are found in one way. -/
theorem dart_eq_of_isRigid (hL : L.IsRigid) {x x'} (hx : L.arcs.pair (Sum.inr x) = Sum.inr x') :
    E.before.dart 0 x = F.before.dart 0 x := by
  have hend : ∀ {x x'}, L.arcs.pair (Sum.inr x) = Sum.inr x' → ∀ q,
      (Curves.thru (Sum.inl q) : L.Strand) ≠ Curves.thru (Sum.inr x) := fun {x x'} hx q hq => by
    rcases Curves.eq_or_eq_of_thru L.arcs.pair_pair hq with h1 | h1
    · exact nomatch h1
    · have h2 := congrArg L.arcs.pair h1
      rw [L.arcs.pair_pair, hx] at h2
      exact nomatch h2
  obtain ⟨c, hc, hc'⟩ := exists_inner_eq h (hend hx)
  obtain ⟨y, rfl⟩ : ∃ y, Curves.thru (Sum.inr y) = c := by
    rcases c.exists_rep with ⟨q | y, rfl⟩ | ⟨l, rfl⟩
    · exact absurd rfl (hc' q)
    · exact ⟨y, rfl⟩
    · exact Fin.elim0 (hL.loops_eq ▸ l)
  obtain ⟨y', hy⟩ : ∃ y', L.arcs.pair (Sum.inr y) = Sum.inr y' := by
    rcases hy : L.arcs.pair (Sum.inr y) with q | y'
    · exact absurd ((congrArg Curves.thru hy).symm.trans (Curves.thru_apply _)) (hc' q)
    · exact ⟨y', rfl⟩
  replace hc := (F.before.inner_thru 0 y).symm.trans (hc.trans (E.before.inner_thru 0 x))
  have key : ∀ {y y'}, L.arcs.pair (Sum.inr y) = Sum.inr y' →
      F.before.dart 0 y = E.before.dart 0 x → E.before.dart 0 x = F.before.dart 0 x := by
    intro y y' hy h1
    have h2 : F.before.dart 0 y' = E.before.dart 0 x' := Sum.inr_injective
      ((F.before.pair_dart 0 hy).symm.trans ((congrArg (fun z => X.arcs.pair (Sum.inr z)) h1).trans
        (E.before.pair_dart 0 hx)))
    have h3 : y = x := by
      refine hL.eq_of_arc y y' x x' hy hx ?_ ?_ ?_
      · exact (F.before.start_dart 0 y).symm.trans
          ((congrArg (fun z => X.start (Sum.inr z)) h1).trans (E.before.start_dart 0 x))
      · exact (F.before.isUnder_dart 0 y).symm.trans
          ((congrArg X.isUnder h1).trans (E.before.isUnder_dart 0 x))
      · exact (F.before.isUnder_dart 0 y').symm.trans
          ((congrArg X.isUnder h2).trans (E.before.isUnder_dart 0 x'))
    rw [← h1, h3]
  rcases Curves.eq_or_eq_of_thru X.arcs.pair_pair hc with h1 | h1
  · exact key hy (Sum.inr_injective h1.symm)
  · refine key (y := y') (y' := y) ?_ ?_
    · rw [← hy, L.arcs.pair_pair]
    · rw [F.before.pair_dart 0 hy] at h1
      exact (Sum.inr_injective h1).symm

include h in
/-- **The crossings of a rigid tangle diagram** are found in one way. -/
theorem cross_eq_of_isRigid (hL : L.IsRigid) (c : Fin L.numCrossings) :
    E.before.cross ⟨0, c⟩ = F.before.cross ⟨0, c⟩ ∧
      E.before.turn ⟨0, c⟩ = F.before.turn ⟨0, c⟩ := by
  obtain ⟨p, x, hx⟩ := hL.exists_arc c
  obtain ⟨h1, h2⟩ := Sigma.mk.inj (dart_eq_of_isRigid h hL hx)
  exact ⟨h1, add_left_cancel (eq_of_heq h2)⟩

include h in
/-- **The curves of a rigid tangle diagram** are found in one way. -/
theorem inner_eq_of_isRigid (hL : L.IsRigid) (c : L.Strand) :
    E.before.inner ⟨0, c⟩ = F.before.inner ⟨0, c⟩ := by
  have key : ∀ x, E.before.inner ⟨0, Curves.thru (Sum.inr x)⟩ =
      F.before.inner ⟨0, Curves.thru (Sum.inr x)⟩ := fun x => by
    obtain ⟨h1, h2⟩ := cross_eq_of_isRigid h hL x.1
    exact (E.before.inner_thru 0 x).trans ((congrArg (fun x => Curves.thru (Sum.inr x))
      (congrArg₂ (fun c r => (⟨c, x.2 + r⟩ : Σ _ : Fin X.numCrossings, Fin 4)) h1 h2)).trans
        (F.before.inner_thru 0 x).symm)
  rcases c.exists_rep with ⟨q | x, rfl⟩ | ⟨l, rfl⟩
  · obtain ⟨x, hx⟩ := hL.exists_dart q
    rw [← Curves.thru_apply, hx]
    exact key x
  · exact key x
  · exact Fin.elim0 (hL.loops_eq ▸ l)

end Exchange

end BarNatan
