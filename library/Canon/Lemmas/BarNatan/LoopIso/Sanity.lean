/-
Tests for renamings of the loops of smoothings.
-/
import Canon.Lemmas.BarNatan.LoopIso
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin

/-!
# Tests for renamings of loops

A renaming between two smoothings exists exactly when they have the same arcs and equally many
loops.  The renamings of a smoothing to itself are all the permutations of its loops: the swap of
two loops is one, besides the trivial one.
-/

namespace BarNatan.LoopIsoSanity

/-- A renaming exists exactly when the arcs agree and there are equally many loops. -/
theorem nonempty_iso_iff {k : ℕ} (O O' : Smoothing k) :
    Nonempty (O.Iso O') ↔ O.pair = O'.pair ∧ Fintype.card O.Loop = Fintype.card O'.Loop := by
  constructor
  · rintro ⟨a⟩
    exact ⟨a.pair_eq', Fintype.card_congr a.loop⟩
  · rintro ⟨h, h'⟩
    exact ⟨⟨congrFun h, Fintype.equivOfCardEq h'⟩⟩

/-- Two loops in a disk without boundary points. -/
def twoLoops : Smoothing 0 :=
  ⟨fun i => i, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, Fin 2⟩

/-- The exchange of the two loops. -/
def exchange : twoLoops.Iso twoLoops :=
  ⟨fun i => i.elim0, show Fin 2 ≃ Fin 2 from Equiv.swap 0 1⟩

/-- The exchange of two loops is a renaming other than the trivial one, and is its own inverse. -/
theorem exchange_ne_refl :
    exchange ≠ Smoothing.Iso.refl twoLoops ∧
      exchange.trans exchange = Smoothing.Iso.refl twoLoops := by
  refine ⟨fun h => ?_, Smoothing.Iso.ext (Equiv.ext fun i => ?_)⟩
  · have h' : Equiv.swap (0 : Fin 2) 1 0 = 0 := congrArg (fun a => a.loop (0 : Fin 2)) h
    simp at h'
  · revert i
    decide +kernel

/-- The first smoothing of a crossing. -/
def sideways : Smoothing 4 := ⟨![1, 0, 3, 2], by decide, by decide, by decide, Fin 0⟩

/-- The second smoothing of a crossing. -/
def upright : Smoothing 4 := ⟨![3, 2, 1, 0], by decide, by decide, by decide, Fin 0⟩

/-- The two smoothings of a crossing are not renamings of one another. -/
theorem not_iso_crossing : ¬ Nonempty (sideways.Iso upright) := fun ⟨a⟩ =>
  absurd (a.pair_eq 0) (by decide)

end BarNatan.LoopIsoSanity
