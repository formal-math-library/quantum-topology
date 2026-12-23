/-
Every closed braid is isotopic to a closed braid on a power of two strands.
-/
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation

/-!
# Closed braids on a power of two strands

A closed braid of a word on `n` strands is isotopic to a closed braid of the stabilised word on
`n + 1` strands. Stabilising repeatedly gives closed braids of nonempty words on every larger
number of strands, in particular on a power of two strands.

## Main results

* `Braid.IsClosedBraid.exists_isotopic_of_lt`: a closed braid on at least one strand is isotopic
  to a closed braid of a nonempty word on any larger number of strands.
* `Braid.IsClosedBraid.exists_isotopic_two_pow`: a closed braid on at least one strand is
  isotopic to a closed braid of a nonempty word on a power of two strands.
-/

open scoped Manifold

namespace Braid

/-- A closed braid on at least one strand is isotopic to a closed braid of a nonempty word on
any larger number of strands. -/
theorem IsClosedBraid.exists_isotopic_of_lt {n m : ℕ} (hn : 0 < n)
    {w : List (Fin (n - 1) × Bool)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraid w L) {N : ℕ} (hN : n < N) :
    ∃ (w' : List (Fin (N - 1) × Bool))
      (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      w' ≠ [] ∧ IsClosedBraid w' L' ∧ L.IsotopicB L' := by
  induction N, hN using Nat.le_induction with
  | base =>
    obtain ⟨L', hL', hiso⟩ :=
      hL.exists_isotopic_stabilised ⟨n - 1, by omega⟩ (by change n - 1 + 1 = n; omega) true
    exact ⟨_, L', by simp, hL', hiso⟩
  | succ N hN ih =>
    obtain ⟨w', L', -, hL', hiso⟩ := ih
    obtain ⟨L'', hL'', hiso'⟩ :=
      hL'.exists_isotopic_stabilised ⟨N - 1, by omega⟩ (by change N - 1 + 1 = N; omega) true
    exact ⟨_, L'', by simp, hL'', hiso.trans hiso'⟩

/-- **Every closed braid on at least one strand is isotopic to a closed braid of a nonempty word
on a number of strands that is a power of two.** -/
theorem IsClosedBraid.exists_isotopic_two_pow {n m : ℕ} (hn : 0 < n)
    {w : List (Fin (n - 1) × Bool)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraid w L) :
    ∃ (a : ℕ) (w' : List (Fin (2 ^ a - 1) × Bool))
      (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      w' ≠ [] ∧ IsClosedBraid w' L' ∧ L.IsotopicB L' :=
  ⟨n, hL.exists_isotopic_of_lt hn Nat.lt_two_pow_self⟩

end Braid
