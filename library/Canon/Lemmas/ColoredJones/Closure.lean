import Canon.Lemmas.ColoredJones.ClosureParity
import Canon.Lemmas.ColoredJones.Invariance

/-!
# Braid words whose closure is a knot

For a braid word whose closure is a knot the permutation of the strands is a single cycle
through all positions, and the number of strands minus one has the parity of the exponent sum.
These are the hypotheses under which the coloured Jones polynomial of the word is the normalised
Verma-type state sum of `Canon.Lemmas.MelvinMorton.StateSum`.
-/

open scoped Manifold

namespace ColoredJones

open Braid MelvinMorton

variable {m : ℕ}

/-- The permutation of the crossings of a word is the permutation of the slots along it. -/
theorem wordPerm_map_toCrossing (u : List (Fin (m - 1) × Bool)) :
    wordPerm (u.map toCrossing) = strandPerm u := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [List.map_cons, wordPerm, ih, strandPerm_cons]
    rfl

/-- For a braid word whose closure is a knot the coloured Jones polynomial is the normalised
Verma-type state sum of the reversed word at `Q = T⁴`, `t = Q ^ N`, over the labels below `N`,
and the permutation of its crossings is a single cycle through all positions. -/
theorem normalized_eq_of_isClosure (N : ℕ) (hN : 1 ≤ N) (w : List (Fin (m - 1) × Bool))
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : IsClosure (BraidGroup.mk m (FreeGroup.mk w)) K) :
    ∃ hm : 0 < m, (wordPerm (w.reverse.map toCrossing)).IsCycleOn Set.univ ∧
      normalized N m w =
        normalisedStateSum ((v ^ 2) ^ N) (v ^ 2) (w.reverse.map toCrossing) (⟨0, hm⟩ : Fin m)
          (N - 1) := by
  obtain ⟨hm, hcyc⟩ := isCycleOn_of_isClosure w K h
  refine ⟨hm, ?_, normalized_eq_normalisedStateSum N m hN hm w (even_of_isCycleOn hm w hcyc)⟩
  rw [wordPerm_map_toCrossing, strandPerm_reverse]
  exact hcyc.inv

end ColoredJones
