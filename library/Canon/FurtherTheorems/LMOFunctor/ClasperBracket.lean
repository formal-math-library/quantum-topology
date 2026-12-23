/-
The surgery bracket of a graph clasper in a cobordism, after Cheptea–Habiro–Massuyeau, A functorial
LMO invariant for Lagrangian cobordisms, §7.3.
-/
import Canon.FiniteTypeFoundations.FiniteType.YSurgery
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Finsupp.Pi

/-!
# The surgery bracket of a graph clasper

A graph clasper in a cobordism need not be connected. Surgery along some of its connected
components gives other cobordisms, and the surgery bracket is the alternating sum of these over the
sets of components.

## Main definitions

* `FurtherTheorems.LMOFunctor.IsClasperBracket M₀ P G x`: `x` is the surgery bracket of the graph
  clasper `G`.
-/

open scoped Manifold

noncomputable section

namespace FurtherTheorems.LMOFunctor

open FiniteTypeFoundations

variable {g f : ℕ}

/-- `x` is the **surgery bracket** `[M, G]` of the graph clasper `G` in the interior piece `P` of the
cobordism `M`: the sum, over the sets `p` of connected components of `G`, of `(-1) ^ |p|` times the
class of a result of surgery on `M` along the components in `p`. An allowable graph clasper in a
member of the class has exactly one bracket
(`FurtherTheorems.LMOFunctor.existsUnique_graphClasperBracket`), and the brackets of the claspers with
`k` nodes span the step `k` of the Y-filtration
(`FurtherTheorems.LMOFunctor.yFiltration_eq_span_graphClasperBracket`).

The finite set `C` consists of the connected components of the surface of `G`, and `κ` of solid tori
around its framed link, two for each edge. Surgery along the components in `p` is surgery along the
solid tori of the edges that lie in them.

See more: chm-functorial-lmo-invariant p.40
Convention: a relation, as surgery is one, with values in the span of the class of `M₀`; graph claspers are allowable, without disk-leaves and with a node in every component, as the source has them. -/
def IsClasperBracket (M₀ : LagrangianClass g f) {M : Cobordism g f} (P : Cobordism.InteriorPiece M)
    (G : Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier))
    (x : yGraphClass M₀ →₀ ℚ) : Prop :=
  G.IsAllowable ∧
  ∃ (C : Finset (Set P.space.carrier)) (U : Set P.space.carrier)
    (κ : Fin G.numEdges × Bool → ℝ × ℂ → P.space.carrier)
    (W : Finset (Set P.space.carrier) → yGraphClass M₀),
    (∀ K, K ∈ C ↔ ∃ y ∈ G.carrier, K = connectedComponentIn G.carrier y) ∧
    G.IsSurgeryTube U κ ∧
    (∀ p ⊆ C, ∃ R : Cobordism g f, Quot.mk _ R = (W p).1.1 ∧
      M.IsSurgeryAlong P
        (fun e : {e : Fin G.numEdges × Bool // ∃ K ∈ p, G.edge e.1 ⊆ K} => κ e) R) ∧
    x = ∑ p ∈ C.powerset, ((-1 : ℚ) ^ p.card) • Finsupp.single (W p) 1

end FurtherTheorems.LMOFunctor

end
