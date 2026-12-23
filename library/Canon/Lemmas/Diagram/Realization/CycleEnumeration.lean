/-
Listing the cycles of a permutation of a finite type.
-/
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.EquivFin

/-!
# Listing the cycles of a permutation

A permutation of a finite type splits the type into cycles.  Numbering the cycles, and the points
of each cycle in the order in which the permutation runs through them, identifies the type with
a family of cyclic lists: the form in which the vertices of the polygons of a polygonal link are
given in `Canon.Diagram.Polygonal`.

* `Diagram.minimalPeriod_perm_pos`: every point has a positive period.
* `Diagram.exists_iterate_eq_of_sameCycle`: a point of a cycle is reached from any other in fewer
  steps than the period.
* `Diagram.exists_cycle_enumeration`: the listing.
-/

open Function

namespace Diagram

variable {W : Type*}

/-- Every point of a finite type has a positive period under a permutation. -/
theorem minimalPeriod_perm_pos [Finite W] (σ : Equiv.Perm W) (w : W) :
    0 < minimalPeriod σ w := by
  obtain ⟨n, hn, h1⟩ := (isOfFinOrder_of_finite σ).exists_pow_eq_one
  refine IsPeriodicPt.minimalPeriod_pos hn ?_
  have h : (σ ^ n) w = w := by rw [h1]; rfl
  rwa [← Equiv.Perm.iterate_eq_pow] at h

/-- Two points in one cycle of a permutation of a finite type: the second is reached from the
first in fewer steps than the period. -/
theorem exists_iterate_eq_of_sameCycle [Finite W] {σ : Equiv.Perm W} {x y : W}
    (h : σ.SameCycle x y) : ∃ i < minimalPeriod σ x, σ^[i] x = y := by
  obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
  refine ⟨i % minimalPeriod σ x, Nat.mod_lt _ (minimalPeriod_perm_pos σ x), ?_⟩
  rw [iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow, hi]

/-- The cycles of a permutation of a finite type can be listed: the points of the type are
numbered by a cycle `j` and a position `i` on it, the permutation leading from each position to
the next and from the last position of a cycle back to its first. -/
theorem exists_cycle_enumeration [Finite W] (σ : Equiv.Perm W) :
    ∃ (k : ℕ) (m : Fin k → ℕ) (φ : (Σ j : Fin k, Fin (m j + 1)) ≃ W),
      ∀ (j : Fin k) (i : Fin (m j + 1)), φ ⟨j, i + 1⟩ = σ (φ ⟨j, i⟩) := by
  classical
  let Q := Quotient (Equiv.Perm.SameCycle.setoid σ)
  let e : Fin (Nat.card Q) ≃ Q := (Finite.equivFin Q).symm
  let r : Fin (Nat.card Q) → W := fun j => (e j).out
  let m : Fin (Nat.card Q) → ℕ := fun j => minimalPeriod σ (r j) - 1
  have hm : ∀ j, m j + 1 = minimalPeriod σ (r j) := fun j =>
    Nat.sub_add_cancel (minimalPeriod_perm_pos σ (r j))
  let f : (Σ j : Fin (Nat.card Q), Fin (m j + 1)) → W := fun x => σ^[(x.2 : ℕ)] (r x.1)
  have hr : ∀ j j', σ.SameCycle (r j) (r j') → j = j' := by
    intro j j' h
    have h2 : (⟦r j⟧ : Q) = ⟦r j'⟧ := Quotient.sound h
    simp only [r, Quotient.out_eq] at h2
    exact e.injective h2
  have hsame : ∀ j (i : ℕ), σ.SameCycle (r j) (σ^[i] (r j)) := by
    intro j i
    rw [Equiv.Perm.iterate_eq_pow]
    exact ⟨i, by simp⟩
  have hinj : Injective f := by
    rintro ⟨j, i⟩ ⟨j', i'⟩ h
    simp only [f] at h
    have hj : j = j' := hr j j' ((hsame j i).trans (h ▸ (hsame j' i').symm))
    subst hj
    have hi : (i : ℕ) = i' := by
      refine iterate_injOn_Iio_minimalPeriod (f := σ) (x := r j) ?_ ?_ h
      · simpa [← hm j] using i.2
      · simpa [← hm j] using i'.2
    rw [Fin.ext hi]
  have hsurj : Surjective f := by
    intro w
    have hw : σ.SameCycle (r (e.symm ⟦w⟧)) w := by
      have : (⟦r (e.symm ⟦w⟧)⟧ : Q) = ⟦w⟧ := by simp [r]
      exact Quotient.exact this
    obtain ⟨i, hi, hiw⟩ := exists_iterate_eq_of_sameCycle hw
    exact ⟨⟨e.symm ⟦w⟧, ⟨i, by rw [hm]; exact hi⟩⟩, hiw⟩
  refine ⟨Nat.card Q, m, Equiv.ofBijective f ⟨hinj, hsurj⟩, fun j i => ?_⟩
  show σ^[((i + 1 : Fin (m j + 1)) : ℕ)] (r j) = σ (σ^[(i : ℕ)] (r j))
  by_cases hi : (i : ℕ) + 1 < m j + 1
  · have h1 : ((i + 1 : Fin (m j + 1)) : ℕ) = i + 1 := by
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt hi]
    rw [h1, iterate_succ_apply']
  · have hi' : (i : ℕ) = m j := by have := i.2; omega
    have h1 : ((i + 1 : Fin (m j + 1)) : ℕ) = 0 := by
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, hi', Nat.mod_self]
    rw [h1, hi', ← iterate_succ_apply' (f := σ), Nat.succ_eq_add_one, hm j, iterate_minimalPeriod]
    rfl

end Diagram
