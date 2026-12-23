import Canon.Bordism.Higher.PBordSimplex

/-!
# Families of bordisms embedded in boxes

The simplices of the space of embedded bordisms of Calaque and Scheimbauer, described on raw
data: for each point `s` of the extended simplex a tuple of intervals `I(s)` in each box
direction, and one subset `M` of `V × ℝ^d × |Δ^l|_e` whose member over `s` is embedded in `V`
times the box of `I(s)`.

## Main definitions

* `HigherBord.IsBoxBordismFamily r n I M`: the pair `(M, I(s))` is an `l`-simplex of the level
  `(k_1, …, k_d)` of the space of `n`-dimensional bordisms embedded in `ℝ^r × ℝ^d`.
-/

open scoped ContDiff

namespace HigherBord

/-- The data `(M, I(s))`, `s ∈ |Δ^l|_e`, form an `l`-simplex of the level `(k_1, …, k_d)` of the
space of `n`-dimensional bordisms embedded in `V × ℝ^d`, `V = ℝ^r`. Here `I s i = (a^i(s), b^i(s))`
lists the end points of the `k_i + 1` intervals in the `i`-th box direction at the parameter `s`,
and `M` is a subset of `V × ℝ^d × |Δ^l|_e`. The conditions are:

* the end points depend smoothly on `s` and give ordered closed intervals with non-empty
  interior, so that they form an `l`-simplex of the space of tuples of intervals;
* `M` is an `(n + l)`-dimensional submanifold of `V` times the family of open boxes `B(I(s))`,
  closed in it, with bounded image in `V`; it is compact over compact subsets of the family of
  boxes; it submerses onto the extended simplex; and at every point whose `i`-th box coordinate
  lies in an interval `I^i_j(s)` it submerses onto the box coordinates `i, …, d` and the simplex;
* the submersion `M → |Δ^l|_e` is trivial away from the standard simplex `|Δ^l|`: over the
  points with a negative barycentric coordinate it is diffeomorphic, by mutually inverse maps
  over those points, to the product of a single member `F ⊆ V × ℝ^d` with those points. Smooth
  maps on subsets are ambiently smooth near them.

See more: calaque-scheimbauer-infinity-n-cobordisms p.38
See more: calaque-scheimbauer-infinity-n-cobordisms p.38
Convention: stated for d box directions and members of dimension n, the source having d = n; V is ℝ^r with its standard coordinates; bounded means that the image of M in V is bounded. -/
def IsBoxBordismFamily (r n : ℕ) {d l : ℕ} {k : Fin d → ℕ}
    (I : ExtSimplex l → ∀ i : Fin d, (Fin (k i + 1) → ℝ) × (Fin (k i + 1) → ℝ))
    (M : Set (Total r d l)) : Prop :=
  (∃ σ : PBordSimplex r n d k l,
      (∀ i s, ((fun j => (σ.I i).a j s), (fun j => (σ.I i).b j s)) = I s i) ∧ σ.M = M) ∧
    ∃ (F : Set ((Fin r → ℝ) × (Fin d → ℝ))) (Θ Ψ : Ambient r d l → Ambient r d l),
      let A : Set (Ambient r d l) := Total.toAmbient '' {x | x ∈ M ∧ ∃ i, x.2.2.1 i < 0}
      let P : Set (Ambient r d l) :=
        Total.toAmbient '' {x : Total r d l | (x.1, x.2.1) ∈ F ∧ ∃ i, x.2.2.1 i < 0}
      Set.MapsTo Θ A P ∧ Set.MapsTo Ψ P A ∧ Set.InvOn Ψ Θ A P ∧
        (∀ e ∈ A, ContDiffAt ℝ ∞ Θ e ∧ (Θ e).2.2 = e.2.2) ∧
        ∀ e ∈ P, ContDiffAt ℝ ∞ Ψ e ∧ (Ψ e).2.2 = e.2.2

end HigherBord
