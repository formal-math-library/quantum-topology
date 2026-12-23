import Canon.ChainFactorization.BoundaryIso
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

/-!
# Tests of identifications of boundary objects

Boundary objects with two branes: renumbering gives an identification, while changing a brane at
either end, or the number of boundaries of either kind, leaves none.  Identifications compose and
invert, and unions may be exchanged.
-/

namespace ChainFactorization.BoundaryIsoSanity

variable {L : Type*} {α β γ : OpenClosedBoundary L}

/-- Two closed boundaries and two open ones, from brane `0` to brane `1` and from `1` to `0`. -/
abbrev pair : OpenClosedBoundary (Fin 2) := ⟨2, 2, ![0, 1], ![1, 0]⟩

/-- The same boundaries listed in the other order. -/
abbrev pairSwapped : OpenClosedBoundary (Fin 2) := ⟨2, 2, ![1, 0], ![0, 1]⟩

/-- The sources and numbers of `pair`, with both open boundaries ending on brane `1`. -/
abbrev bothToOne : OpenClosedBoundary (Fin 2) := ⟨2, 2, ![0, 1], ![1, 1]⟩

/-- The targets and numbers of `pair`, with both open boundaries starting on brane `0`. -/
abbrev bothFromZero : OpenClosedBoundary (Fin 2) := ⟨2, 2, ![0, 0], ![1, 0]⟩

/-- An example: exchanging the open and exchanging the closed boundaries identifies the two
listings. -/
theorem exists_pair_pairSwapped :
    ∃ e : BoundaryIso pair pairSwapped, ∀ o : Fin 2, e.intervals o ≠ o ∧ e.closed o ≠ o :=
  ⟨⟨Equiv.swap (0 : Fin 2) 1, Equiv.swap (0 : Fin 2) 1, (by decide : ∀ o : Fin 2,
      ![(1 : Fin 2), 0] (Equiv.swap (0 : Fin 2) 1 o) = ![(0 : Fin 2), 1] o),
    (by decide : ∀ o : Fin 2,
      ![(0 : Fin 2), 1] (Equiv.swap (0 : Fin 2) 1 o) = ![(1 : Fin 2), 0] o)⟩,
    fun o => ⟨(by decide : ∀ o : Fin 2, Equiv.swap (0 : Fin 2) 1 o ≠ o) o,
      (by decide : ∀ o : Fin 2, Equiv.swap (0 : Fin 2) 1 o ≠ o) o⟩⟩

/-- On open boundaries the two listings can only be identified by the exchange. -/
theorem intervals_pair_pairSwapped (e : BoundaryIso pair pairSwapped) (o : Fin 2) :
    e.intervals o ≠ o := fun h =>
  (by decide : ∀ o : Fin 2, ![(1 : Fin 2), 0] o ≠ ![(0 : Fin 2), 1] o) o
    ((congrArg pairSwapped.src h).symm.trans (e.src_eq o))

/-- The brane at a starting end matters: `pair` has no identification with `bothFromZero`. -/
theorem isEmpty_bothFromZero : IsEmpty (BoundaryIso pair bothFromZero) :=
  ⟨fun e => (by decide : ∀ o : Fin 2, ![(0 : Fin 2), 0] o ≠ 1) _ (e.src_eq (1 : Fin 2))⟩

/-- The brane at a final end matters: `pair` has no identification with `bothToOne`. -/
theorem isEmpty_bothToOne : IsEmpty (BoundaryIso pair bothToOne) :=
  ⟨fun e => (by decide : ∀ o : Fin 2, ![(1 : Fin 2), 1] o ≠ 0) _ (e.tgt_eq (1 : Fin 2))⟩

/-- A boundary from brane `0` to brane `1` is none from `1` to `0`. -/
theorem isEmpty_reversed :
    IsEmpty (BoundaryIso (⟨0, 1, ![0], ![1]⟩ : OpenClosedBoundary (Fin 2)) ⟨0, 1, ![1], ![0]⟩) :=
  ⟨fun e => (by decide : ∀ o : Fin 1, ![(1 : Fin 2)] o ≠ 0) _ (e.src_eq (0 : Fin 1))⟩

/-- Identified objects have equally many closed and equally many open boundaries. -/
theorem card_eq (e : BoundaryIso α β) :
    α.numClosed = β.numClosed ∧ α.numOpen = β.numOpen :=
  ⟨Fin.equiv_iff_eq.1 ⟨e.closed⟩, Fin.equiv_iff_eq.1 ⟨e.intervals⟩⟩

/-- The number of times a pair of branes occurs is the same in identified objects. -/
theorem card_branes_eq [DecidableEq L] (e : BoundaryIso α β) (a b : L) :
    Fintype.card {o // α.src o = a ∧ α.tgt o = b} =
      Fintype.card {o // β.src o = a ∧ β.tgt o = b} :=
  Fintype.card_congr (e.intervals.subtypeEquiv fun o => by rw [e.src_eq, e.tgt_eq])

/-- Conversely, objects with equally many closed boundaries and with every pair of branes occurring
equally often are identified. -/
theorem nonempty_of_card_branes_eq [DecidableEq L] (h : α.numClosed = β.numClosed)
    (h' : ∀ p : L × L, Fintype.card {o // (α.src o, α.tgt o) = p} =
      Fintype.card {o // (β.src o, β.tgt o) = p}) :
    Nonempty (BoundaryIso α β) :=
  let e := Equiv.ofFiberEquiv (f := fun o => (α.src o, α.tgt o)) (g := fun o => (β.src o, β.tgt o))
    fun p => Fintype.equivOfCardEq (h' p)
  ⟨⟨finCongr h, e, fun o => congrArg Prod.fst (Equiv.ofFiberEquiv_map (f := fun o => (α.src o, α.tgt o))
    (g := fun o => (β.src o, β.tgt o)) _ o),
    fun o => congrArg Prod.snd (Equiv.ofFiberEquiv_map (f := fun o => (α.src o, α.tgt o))
    (g := fun o => (β.src o, β.tgt o)) _ o)⟩⟩

/-- An identification is determined by its two bijections. -/
theorem eq_of_bijections {e e' : BoundaryIso α β} (hc : e.closed = e'.closed)
    (hi : e.intervals = e'.intervals) : e = e' := by
  cases e; cases e'; cases hc; cases hi; rfl

/-- Identifications compose, and every one has an inverse. -/
theorem exists_trans_symm (e : BoundaryIso α β) (e' : BoundaryIso β γ) :
    (∃ f : BoundaryIso α γ, f.closed = e.closed.trans e'.closed ∧
        f.intervals = e.intervals.trans e'.intervals) ∧
      ∃ f : BoundaryIso β α, f.closed = e.closed.symm ∧ f.intervals = e.intervals.symm :=
  ⟨⟨⟨_, _, fun o => (e'.src_eq _).trans (e.src_eq o), fun o => (e'.tgt_eq _).trans (e.tgt_eq o)⟩,
    rfl, rfl⟩,
    ⟨⟨_, _, fun o => (e.src_eq _).symm.trans (congrArg β.src (e.intervals.apply_symm_apply o)),
      fun o => (e.tgt_eq _).symm.trans (congrArg β.tgt (e.intervals.apply_symm_apply o))⟩,
    rfl, rfl⟩⟩

/-- The closed boundaries may be permuted in any way. -/
theorem exists_closed (c : Equiv.Perm (Fin α.numClosed)) :
    ∃ e : BoundaryIso α α, e.closed = c :=
  ⟨⟨c, Equiv.refl _, fun _ => rfl, fun _ => rfl⟩, rfl⟩

end ChainFactorization.BoundaryIsoSanity
