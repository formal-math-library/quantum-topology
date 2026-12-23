import Canon.Bordism.Higher.Submanifold
import Canon.Bordism.Higher.TangentSpace
import Canon.FactorizationHomology.FramingGraph
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.Homeomorph.Defs

/-!
# Framed manifolds

A framing of a manifold is a trivialisation of its tangent bundle.  A framed manifold of
dimension `n` is presented here as a smooth submanifold `M` of some `ℝ^r × ℝ^n`, which is
regarded inside `ℝ^∞ × ℝ^n` by extending vectors by zero, with a framing, and it is recorded by
its framing graph: the triples of a point of `M`, a tangent vector at this point and the
coordinates of the vector in the framing.  This is the form in which the manifolds of framed
bordisms occur.

## Main definitions

* `FactorizationHomology.IsFramingGraph G`: the set of triples `G` is the framing graph of a
  framed `n`-dimensional submanifold of some `ℝ^r × ℝ^n`.
* `FactorizationHomology.FramedManifold n`: framed manifolds of dimension `n`, with
  `FramedManifold.graph`, the framing graph, and `FramedManifold.support`, the manifold.
-/

noncomputable section

namespace FactorizationHomology

open HigherBord

variable {n : ℕ}

/-- A set `G` of triples is *the framing graph of a framed `n`-dimensional submanifold* of some
`ℝ^r × ℝ^n`: there are a smooth `n`-dimensional submanifold `M` of `ℝ^r × ℝ^n` and linear
isomorphisms `φ y` from its tangent spaces onto `ℝ^n` that form a trivialisation of the tangent
bundle, a homeomorphism from the pairs of a point of `M` and a tangent vector at it onto
`M × ℝ^n`, such that `G` consists of the triples of a point `y` of `M`, a tangent vector `u` at
`y` and the coordinates `φ y u`, points and vectors being extended by zero to `ℝ^∞ × ℝ^n`. -/
def IsFramingGraph (G : FrGraph n) : Prop :=
  ∃ (r : ℕ) (M : Set ((Fin r → ℝ) × (Fin n → ℝ)))
    (φ : ∀ y : M, tangentSpace M (y : (Fin r → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] (Fin n → ℝ)),
    IsSubmanifold n M ∧
    IsHomeomorph (fun p : {p : M × ((Fin r → ℝ) × (Fin n → ℝ)) //
        p.2 ∈ tangentSpace M (p.1 : (Fin r → ℝ) × (Fin n → ℝ))} =>
      ((p.1.1, φ p.1.1 ⟨p.1.2, p.2⟩) : M × (Fin n → ℝ))) ∧
    G = {g | ∃ (y : M) (u : tangentSpace M (y : (Fin r → ℝ) × (Fin n → ℝ))),
      g = (toInf r n y, toInf r n u, φ y u)}

/-- A *framed `n`-manifold*: a smooth `n`-dimensional manifold, compact or not, with a
trivialisation of its tangent bundle.  It is presented as a submanifold of some `ℝ^r × ℝ^n`
inside `ℝ^∞ × ℝ^n` and recorded by its framing graph.

See more: lurie-classification-tft-cobordism-hypothesis p.14
See more: lurie-classification-tft-cobordism-hypothesis p.90
Convention: manifolds are smooth, without boundary and embedded in some ℝ^r × ℝ^n, which by Whitney's theorem loses none that are Hausdorff and second countable; a framing is continuous, and it is recorded by its graph. -/
@[ext]
structure FramedManifold (n : ℕ) where
  /-- The triples of a point, a tangent vector at it and the coordinates of the vector. -/
  graph : FrGraph n
  /-- The graph is the graph of a framed submanifold of some `ℝ^r × ℝ^n`. -/
  isFramingGraph : IsFramingGraph graph

/-- The points of a framed manifold, a subspace of `ℝ^∞ × ℝ^n`. -/
abbrev FramedManifold.support (M : FramedManifold n) : Set (Inf n) := M.graph.support

end FactorizationHomology
