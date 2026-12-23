/-
Feynman graphs of BF-like theories on manifolds with boundary.
-/
import Canon.FieldTheory.BVBFV.BFLikeTheory
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Feynman graphs of BF-like theories

The interaction of a BF-like theory is a polynomial in the fields `A^i` and `B_i`.  In a Feynman
graph each bulk vertex carries one of its monomials, with an outgoing half-edge for every field
`A^i` and an incoming one for every field `B_i`.  A boundary vertex carries a composite boundary
field, `[𝔸^I]` with one incoming half-edge for each letter of the word `I`, or `[𝔹_I]` with
outgoing ones.  An edge joins an outgoing half-edge to an incoming one of the same component, and
half-edges that stay loose are the leaves.

The exponent of the state of a theory is a sum over connected graphs, and the state itself one over
their disjoint unions.  An edge from a vertex to itself is a short loop.  Those of a unimodular
theory contribute nothing, so that only graphs without short loops are summed.

## Main definitions

* `Supplements.FeynmanDiagram V k J`: the Feynman graphs with `k` bulk vertices and the
  boundary fields `J`.
* `Supplements.FeynmanDiagram.IsConnected`: the connected ones.
* `BVBFV.FeynmanGraph V k J`: those without short loops.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVBFV.FeynmanGraph

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {ι : Type} {s : ι → ℤ}

/-- The half-edges at `k` bulk vertices with the monomials `τ`, one for each field of a monomial,
and at `m` boundary vertices with the composite fields `J`, one for each letter.  A composite field
is given by its word, with `true` for `[𝔸^I]` and `false` for `[𝔹_I]`. -/
abbrev HalfEdge (V : BFLikeTheory n M s) {k m : ℕ} (τ : Fin k → V.Monomial)
    (J : Fin m → Bool × List ι) : Type :=
  (Σ v : Fin k, Fin (V.arity (τ v))) ⊕ Σ b : Fin m, Fin (J b).2.length

variable {V : BFLikeTheory n M s} {k m : ℕ} {τ : Fin k → V.Monomial} {J : Fin m → Bool × List ι}

/-- The vertex of a half-edge. -/
def HalfEdge.vertex : HalfEdge V τ J → Fin k ⊕ Fin m :=
  Sum.map Sigma.fst Sigma.fst

/-- The field of a half-edge: `A^i`, which is outgoing, or `B_i`, which is incoming.  The
half-edges at a vertex of `[𝔸^I]` are the `B_i` of the word, those at one of `[𝔹_I]` the `A^i`. -/
def HalfEdge.field : HalfEdge V τ J → ι ⊕ ι
  | Sum.inl h => V.field (τ h.1) h.2
  | Sum.inr h =>
      if (J h.1).1 then Sum.inr ((J h.1).2.get h.2) else Sum.inl ((J h.1).2.get h.2)

end BVBFV.FeynmanGraph

namespace Supplements

open BVBFV BVBFV.FeynmanGraph

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {ι : Type} {s : ι → ℤ}

/-- A **Feynman graph** of the theory `V` with `k` bulk vertices and the composite boundary fields
`J` at its boundary vertices: a monomial of `V` at each bulk vertex, and edges between some of the
half-edges.  The other half-edges are its leaves.

See more: cmr-perturbative-quantum-gauge p.59
See more: cmr-perturbative-quantum-gauge p.50
See more: cmr-perturbative-quantum-gauge p.53
Convention: disjoint unions of connected graphs, as on p.59, and the empty graph; a boundary vertex of the full state (p.53) has a half-edge for each letter of its composite field, so a single one for a word of one letter; vertices are numbered; a bulk vertex carries one monomial of its vertex tensor. -/
structure FeynmanDiagram (V : BFLikeTheory n M s) (k : ℕ) {m : ℕ} (J : Fin m → Bool × List ι) where
  /-- The monomials at the bulk vertices. -/
  monomial : Fin k → V.Monomial
  /-- Each boundary vertex has a half-edge. -/
  word_ne_nil : ∀ b, (J b).2 ≠ []
  /-- The other half of the edge of a half-edge, none for a leaf. -/
  partner : HalfEdge V monomial J → Option (HalfEdge V monomial J)
  /-- The halves of an edge belong to each other. -/
  partner_partner : ∀ {h h'}, partner h = some h' → partner h' = some h
  /-- An edge joins `A^i` to `B_i`. -/
  field_partner : ∀ {h h'}, partner h = some h' → h'.field = h.field.swap

/-- A Feynman graph is **connected** if it has a vertex and its edges connect all its vertices.

See more: cmr-perturbative-quantum-gauge p.50 -/
def FeynmanDiagram.IsConnected {V : BFLikeTheory n M s} {k m : ℕ} {J : Fin m → Bool × List ι}
    (Γ : FeynmanDiagram V k J) : Prop :=
  (SimpleGraph.fromRel fun a b => ∃ h h', Γ.partner h = some h' ∧ h.vertex = a ∧
    h'.vertex = b).Connected

end Supplements

namespace BVBFV

open FeynmanGraph

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {ι : Type} {s : ι → ℤ}

/-- A Feynman graph **without short loops** of the theory `V`, with `k` bulk vertices and the
composite boundary fields `J` at its boundary vertices: no edge joins a vertex to itself.

See more: cmr-perturbative-quantum-gauge p.50
See more: cmr-perturbative-quantum-gauge p.59
See more: cmr-perturbative-quantum-gauge p.51
Convention: disjoint unions of connected graphs (p.59) and the empty graph; short loops are left out for every `V`, as in the source for unimodular `V` or Euler characteristic zero; vertices numbered; one monomial at a bulk vertex; a half-edge for each letter of the composite field at a boundary vertex (p.53), so a single one for a one-letter word. -/
structure FeynmanGraph (V : BFLikeTheory n M s) (k : ℕ) {m : ℕ} (J : Fin m → Bool × List ι) extends
    Supplements.FeynmanDiagram V k J where
  /-- An edge joins different vertices. -/
  vertex_partner : ∀ {h h'}, partner h = some h' → h'.vertex ≠ h.vertex

instance {V : BFLikeTheory n M s} {k m : ℕ} {J : Fin m → Bool × List ι} :
    Fintype (FeynmanGraph V k J) :=
  Fintype.ofInjective
    (β := Σ τ : Fin k → V.Monomial, (HalfEdge V τ J → Option (HalfEdge V τ J)))
    (fun Γ => ⟨Γ.monomial, Γ.partner⟩) fun Γ Γ' h => by
      obtain ⟨⟨⟩, _⟩ := Γ; obtain ⟨⟨⟩, _⟩ := Γ'; cases h; rfl

end BVBFV
