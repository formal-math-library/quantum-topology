import Canon.Bordism.Higher.PBordSimplex

/-!
# Bordisms embedded in a box

An element of a level of the space of embedded bordisms of Calaque and Scheimbauer is a pair
`(M, I)`: tuples `I` of ordered closed intervals, one for each box direction, and a submanifold
`M` of `V × B(I)`, the product of a vector space and the open box spanned by the intervals,
that is closed, bounded in the direction of `V`, proper over the box and cut transversally over
the intervals.

## Main definitions

* `HigherBord.IsBoxBordism r n I M`: the pair `(M, I)` is an element of the level
  `(k_1, …, k_d)` of the space of `n`-dimensional bordisms embedded in `ℝ^r × ℝ^d`.
-/

namespace HigherBord

/-- The pair `(M, I)` is an element of the level `(k_1, …, k_d)` of the space of
`n`-dimensional bordisms embedded in `V × ℝ^d`, `V = ℝ^r`: the `0`-simplices of that level are
the families over the one-point extended simplex `|Δ^0|_e`, and the pair is one of them. Here
`I i = (a^i, b^i)` lists the end points of `k_i + 1` intervals `I^i_0 ≤ ⋯ ≤ I^i_{k_i}` in the
`i`-th box direction, and `M` is a subset of `V × ℝ^d`. The conditions are: each `I i` is a
tuple of ordered closed intervals with non-empty interior; `M` is an `n`-dimensional
submanifold of `V` times the open box `B(I)`, closed in it, with bounded image in `V`, and
compact over each compact subset of the box; and for each direction `i` and each `j`, at every
point of `M` whose `i`-th box coordinate lies in `I^i_j` the projection of `M` to the box
coordinates `i, …, d` is submersive.

See more: calaque-scheimbauer-infinity-n-cobordisms p.35
See more: calaque-scheimbauer-infinity-n-cobordisms p.35
Convention: stated for d box directions and manifolds of dimension n; the source has d = n. Bounded: the image of M in V is bounded. -/
def IsBoxBordism (r n : ℕ) {d : ℕ} {k : Fin d → ℕ}
    (I : ∀ i : Fin d, (Fin (k i + 1) → ℝ) × (Fin (k i + 1) → ℝ))
    (M : Set ((Fin r → ℝ) × (Fin d → ℝ))) : Prop :=
  ∃ σ : PBordSimplex r n d k 0,
    (∀ i s, ((fun j => (σ.I i).a j s), (fun j => (σ.I i).b j s)) = I i) ∧
      σ.M = {x | (x.1, x.2.1) ∈ M}

end HigherBord
