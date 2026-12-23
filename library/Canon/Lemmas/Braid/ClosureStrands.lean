import Canon.Braid.Closure

/-!
# A braid whose closure has a component has a strand

The closed braid of a word on `n` strands has one component for each cycle of the permutation of
the word, and each component starts in one of the `n` slots. So a link with at least one
component is a closure of braids on at least one strand only: the braid on no strand closes to
the empty link.

## Main results

* `Braid.IsClosure.neZero`: a braid with a closure that has at least one component has at least
  one strand.
* `Braid.IsClosure.neZero_of_word`: the same for the braid of a word in the generators.
-/

open scoped Manifold

namespace Braid

/-- A braid with a closure that has at least one component has at least one strand: a component
of a closed braid starts in one of the slots of the braid. -/
theorem IsClosure.neZero {n m : ℕ} [NeZero m] {β : BraidGroup n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosure β L) : NeZero n := by
  obtain ⟨w, L₀, -, ⟨g, -⟩, -⟩ := h
  exact ⟨fun h0 => (h0 ▸ g ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩).elim0⟩

/-- A braid word whose braid has a closure with at least one component is a word on at least one
strand. -/
theorem IsClosure.neZero_of_word {n m : ℕ} [NeZero m] {w : List (Fin (n - 1) × Bool)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L) : NeZero n :=
  h.neZero

end Braid
