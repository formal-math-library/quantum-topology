import Canon.Bordism.Higher.Stable

/-!
# Framing graphs in `ℝ^∞ × ℝ^n`

A framed manifold of dimension `n` in some `ℝ^r × ℝ^n ⊂ ℝ^∞ × ℝ^n` is recorded by its framing
graph: the set of
the triples of a point of the manifold, a tangent vector at this point and the coordinates of
the vector in the framing.  This is the form in which the spaces of framed bordisms record a
framing.

## Main definitions

* `FactorizationHomology.GLn n`: the group of invertible linear maps of `ℝ^n`.
* `FactorizationHomology.Inf n`: the space `ℝ^∞ × ℝ^n`.
* `FactorizationHomology.FrGraph n`: framing graphs, and `FrGraph.support`, the manifold.
-/

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

/-- The group of invertible linear maps of `ℝ^n`. -/
abbrev GLn (n : ℕ) : Type := ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))ˣ

/-- The space `ℝ^∞ × ℝ^n`, with `ℝ^∞` written as the space of all real sequences.  It is used
only for subsets that lie in some `ℝ^r × ℝ^n`, on which the product topology is the Euclidean
one (`isEmbedding_toInf`). -/
abbrev Inf (n : ℕ) : Type := (ℕ → ℝ) × (Fin n → ℝ)

/-- The inclusion of `ℝ^r × ℝ^n` in `ℝ^∞ × ℝ^n` that extends a vector of `ℝ^r` by zero. -/
def toInf (r n : ℕ) (p : (Fin r → ℝ) × (Fin n → ℝ)) : Inf n := (HigherBord.extendZero r p.1, p.2)

/-- Framing graphs in `ℝ^∞ × ℝ^n`: sets of triples `(y, u, v)` of a point `y` of
`ℝ^∞ × ℝ^n`, a vector `u` of `ℝ^∞ × ℝ^n` and a vector `v` of `ℝ^n`.  The graph of a framed
`n`-dimensional submanifold `M` consists of the triples of a point `y` of `M`, a tangent vector
`u` of `M` at `y` and the coordinates `v` of `u` in the framing at `y`. -/
abbrev FrGraph (n : ℕ) : Type := Set (Inf n × Inf n × (Fin n → ℝ))

/-- The support of a framing graph: the set of the points `y` that occur in it.  For the graph
of a framed submanifold this is the submanifold. -/
def FrGraph.support (G : FrGraph n) : Set (Inf n) := {y | ∃ u v, (y, u, v) ∈ G}

end FactorizationHomology
