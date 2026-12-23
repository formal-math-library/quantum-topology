import Canon.Bordism.Higher.ExtendedSimplex

/-!
# Smooth families of ordered closed intervals

Calaque and Scheimbauer record the places where a bordism may be cut by ordered tuples of
closed intervals `I_0 ≤ ⋯ ≤ I_k` in the real line, `I_j = [a_j, b_j]`. The simplices of their
spaces of such tuples are smooth families of tuples, parametrised by an extended simplex.

## Main definitions

* `HigherBord.IntSimplex k l`: the smooth families, over the extended simplex `|Δ^l|_e`, of
  ordered `(k+1)`-tuples of closed intervals with non-empty interior.
-/

namespace HigherBord

/-- A closed interval bundle with `k + 1` subintervals over the extended simplex `|Δ^l|_e`,
that is, an `l`-simplex of the level `k` of the space of ordered closed intervals: left end
points `a_0, …, a_k` and right end points `b_0, …, b_k`, each a smooth real function on
`|Δ^l|_e`, such that at every parameter value `a_j < b_j` for every `j`, and `a_i ≤ a_j` and
`b_i ≤ b_j` whenever `i ≤ j`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.31
See more: calaque-scheimbauer-infinity-n-cobordisms p.30 -/
@[ext]
structure IntSimplex (k l : ℕ) where
  /-- The left end points `a j s` and the right end points `b j s` of the intervals. -/
  (a b : Fin (k + 1) → ExtSimplex l → ℝ)
  smooth_a : ∀ j, ExtSimplex.IsSmooth (a j)
  smooth_b : ∀ j, ExtSimplex.IsSmooth (b j)
  lt : ∀ j s, a j s < b j s
  a_mono : ∀ i j, i ≤ j → ∀ s, a i s ≤ a j s
  b_mono : ∀ i j, i ≤ j → ∀ s, b i s ≤ b j s

end HigherBord
