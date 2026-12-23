/-
Walks of two involutions between the fixed points of one.
-/
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Logic.Equiv.Defs

/-!
# Walks

Two involutions of a finite type, the first without fixed points, make the type into paths and
circles. A fixed point of the second is an end of a path, and the other end is reached by half a
period of their composite.

## Main definitions

* `SmithConjecture.Exchange.otherEnd`: the other end of a path.

## Main results

* `SmithConjecture.Exchange.otherEnd_spec`, `SmithConjecture.Exchange.eq_or_eq_otherEnd`: paths
  have two ends.
* `SmithConjecture.Exchange.walk_inj`: the walks from different ends are apart.
-/

open Function

namespace SmithConjecture.Exchange

variable {ι : Type*} {α β : ι → ι} {X X' : ι}

/-- The other end of the path from an end. -/
noncomputable def otherEnd (α β : ι → ι) (X : ι) : ι := (β ∘ α)^[minimalPeriod (β ∘ α) X / 2] X

/-- Turning back along a walk. -/
theorem iterate_turn (hα : Involutive α) (hβ : Involutive β) (hX : β X = X) :
    ∀ k, (β ∘ α)^[k] (β ((β ∘ α)^[k] X)) = X ∧ (β ∘ α)^[k + 1] (α ((β ∘ α)^[k] X)) = X := by
  have key : ∀ y, (β ∘ α) (α y) = β y ∧ (β ∘ α) (β ((β ∘ α) y)) = β y := fun y => by
    simp [hα y, hβ (α y)]
  intro k
  induction k with
  | zero => exact ⟨hX, by simpa [hα X] using hX⟩
  | succ k ih =>
    have e₁ : (β ∘ α)^[k + 1] (β ((β ∘ α)^[k + 1] X)) = X := by
      rw [iterate_succ_apply (β ∘ α) k, iterate_succ_apply' (β ∘ α) k X, (key _).2, ih.1]
    exact ⟨e₁, by rw [iterate_succ_apply (β ∘ α) (k + 1), (key _).1, e₁]⟩

variable [Finite ι]

/-- An end is periodic. -/
theorem mem_periodicPts_end (hα : Involutive α) (hβ : Involutive β) (X : ι) :
    X ∈ periodicPts (β ∘ α) :=
  (hβ.injective.comp hα.injective).mem_periodicPts X

/-- The period of an end is even and positive. -/
theorem period_end (hα : Involutive α) (hne : ∀ x, α x ≠ x) (hβ : Involutive β) (hX : β X = X) :
    0 < minimalPeriod (β ∘ α) X ∧ Even (minimalPeriod (β ∘ α) X) := by
  set n := minimalPeriod (β ∘ α) X
  have hpos : 0 < n := minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_end hα hβ X)
  refine ⟨hpos, Nat.not_odd_iff_even.1 fun ⟨k, hk⟩ => ?_⟩
  apply hne ((β ∘ α)^[k] X)
  refine ((hβ.injective.comp hα.injective).iterate (k + 1)) ?_
  rw [(iterate_turn hα hβ hX k).2, ← iterate_add_apply, show k + 1 + k = n by omega,
    iterate_minimalPeriod]

/-- An end in a walk is the first or the middle of it. -/
theorem eq_zero_or_half (hα : Involutive α) (hne : ∀ x, α x ≠ x) (hβ : Involutive β)
    (hX : β X = X) {k : ℕ} (hk : k < minimalPeriod (β ∘ α) X)
    (hend : β ((β ∘ α)^[k] X) = (β ∘ α)^[k] X) :
    k = 0 ∨ k = minimalPeriod (β ∘ α) X / 2 := by
  obtain ⟨-, j, hj⟩ := period_end hα hne hβ hX
  have h := (iterate_turn hα hβ hX k).1
  rw [hend, ← iterate_add_apply] at h
  obtain ⟨i, hi⟩ : minimalPeriod (β ∘ α) X ∣ k + k := IsPeriodicPt.minimalPeriod_dvd h
  rcases i with - | - | i
  · omega
  · omega
  · exfalso
    have : minimalPeriod (β ∘ α) X * 2 ≤ minimalPeriod (β ∘ α) X * (i + 1 + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

/-- **The other end** is an end, different from the first, whose other end is the first. -/
theorem otherEnd_spec (hα : Involutive α) (hne : ∀ x, α x ≠ x) (hβ : Involutive β)
    (hX : β X = X) :
    β (otherEnd α β X) = otherEnd α β X ∧ otherEnd α β X ≠ X ∧
      otherEnd α β (otherEnd α β X) = X := by
  obtain ⟨hpos, j, hj⟩ := period_end hα hne hβ hX
  have hhalf : minimalPeriod (β ∘ α) X / 2 = j := by omega
  have e : (β ∘ α)^[j] ((β ∘ α)^[j] X) = X := by
    rw [← iterate_add_apply, ← hj, iterate_minimalPeriod]
  refine ⟨((hβ.injective.comp hα.injective).iterate j) ?_, fun h => ?_, ?_⟩
  · rw [otherEnd, hhalf, (iterate_turn hα hβ hX j).1, e]
  · rw [otherEnd, hhalf] at h
    have := Nat.le_of_dvd (by omega) (IsPeriodicPt.minimalPeriod_dvd (n := j) h)
    omega
  · conv_lhs => rw [otherEnd]
    rw [show minimalPeriod (β ∘ α) (otherEnd α β X) = minimalPeriod (β ∘ α) X from
      minimalPeriod_apply_iterate (mem_periodicPts_end hα hβ X) _, hhalf, otherEnd, hhalf, e]

/-- The only ends on the path of an end are it and the other end. -/
theorem eq_or_eq_otherEnd (hα : Involutive α) (hne : ∀ x, α x ≠ x) (hβ : Involutive β)
    (hX : β X = X) {k : ℕ} (hend : β ((β ∘ α)^[k] X) = (β ∘ α)^[k] X) :
    (β ∘ α)^[k] X = X ∨ (β ∘ α)^[k] X = otherEnd α β X := by
  rw [← iterate_mod_minimalPeriod_eq] at hend ⊢
  rcases eq_zero_or_half hα hne hβ hX (Nat.mod_lt _ (period_end hα hne hβ hX).1) hend with e | e
  · exact Or.inl (by rw [e, iterate_zero_apply])
  · exact Or.inr (by rw [e, otherEnd])

/-- The two parts of a period from different ends are apart. -/
theorem walk_inj (hα : Involutive α) (hne : ∀ x, α x ≠ x) (hβ : Involutive β) (hX : β X = X)
    (hX' : β X' = X') {i j : ℕ} (hi : i < minimalPeriod (β ∘ α) X / 2)
    (hj : j < minimalPeriod (β ∘ α) X' / 2) (h : (β ∘ α)^[i] X = (β ∘ α)^[j] X') :
    X = X' ∧ i = j := by
  set n := minimalPeriod (β ∘ α) X
  have hper : minimalPeriod (β ∘ α) X' = n := by
    rw [← minimalPeriod_apply_iterate (mem_periodicPts_end hα hβ X') j, ← h,
      minimalPeriod_apply_iterate (mem_periodicPts_end hα hβ X) i]
  obtain ⟨hpos, m, hm⟩ := period_end hα hne hβ hX
  have hX'eq : X' = (β ∘ α)^[n - j + i] X := by
    rw [iterate_add_apply, h, ← iterate_add_apply, show n - j + j = n by omega, ← hper,
      iterate_minimalPeriod]
  rcases eq_or_eq_otherEnd hα hne hβ hX (hX'eq ▸ hX') with e | e
  · obtain rfl : X' = X := hX'eq.trans e
    exact ⟨rfl, iterate_injOn_Iio_minimalPeriod (show i < n by omega) (show j < n by omega) h⟩
  · exfalso
    rw [hX'eq.trans e, otherEnd, ← iterate_add_apply] at h
    have := iterate_injOn_Iio_minimalPeriod (show i < n by omega) (show j + n / 2 < n by omega) h
    omega

end SmithConjecture.Exchange
