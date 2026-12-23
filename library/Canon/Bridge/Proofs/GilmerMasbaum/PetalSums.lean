/-
The points of a row of petals.
-/
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalPairing
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.TwistedPetals

/-!
# Sums over a row of petals

Each petal of a row brings two bundles.  Their sums are the points of the row, and of its part
before a petal.

## Main results

* `Canon.TL.sum_range_add_self_eq_petalSize`
* `Canon.TL.sum_range_add_self_eq_rowOffset`
-/

open Finset
open Canon.PlanarMatching (petalSize)
open Canon.StrandShift (rowOffset)

namespace Canon.TL

/-- The bundles of a row, two to a petal. -/
theorem sum_range_add_self_eq_petalSize {b : ℕ → ℕ} : ∀ {g : ℕ} (a : Fin g → ℕ),
    (∀ j : Fin g, b j = a j) → ∑ t ∈ range g, (b t + b t) = petalSize a
  | 0, _, _ => rfl
  | g + 1, a, hb => by
    rw [petalSize, sum_range_succ,
      sum_range_add_self_eq_petalSize (fun j => a j.castSucc) fun j => hb j.castSucc,
      show b g = a (Fin.last g) from hb (Fin.last g)]
    ring

/-- The points of a row before a petal. -/
theorem sum_range_add_self_eq_rowOffset {g : ℕ} (a : Fin g → ℕ) {a' : ℕ → ℕ}
    (ha : ∀ j : Fin g, a' j = a j) {n : ℕ} (hn : n ≤ g) :
    ∑ t ∈ range n, (a' t + a' t) = rowOffset a n := by
  induction n with
  | zero => simp [rowOffset]
  | succ n ih =>
    rw [sum_range_succ, ih (by omega), StrandShift.rowOffset_succ a (show n < g by omega),
      ← show a' n = a ⟨n, by omega⟩ from ha ⟨n, by omega⟩]
    omega

end Canon.TL
