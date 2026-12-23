/-
Elementary facts on the Ising sectors and their fusion rules.
-/
import Canon.Anyon.Basic
import Canon.Lemmas.Anyon.Ising.Phase

/-!
# The Ising sectors: sums over the sectors

An auxiliary lemma for computations with the Ising data of `Canon.Anyon.Basic`: a sum over the
three sectors is a sum of three terms.
-/

namespace Anyon.Ising

/-- A sum over the three Ising sectors is the sum of the values at `1`, `ε` and `σ`. -/
theorem sum_univ {A : Type*} [AddCommMonoid A] (f : Ising → A) :
    ∑ r, f r = f one + f ε + f σ := by
  rw [show (Finset.univ : Finset Ising) = {one, ε, σ} from rfl]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

end Anyon.Ising
