/-
Spines of handlebodies as decorated cobordisms, and their recolourings.
-/
import Canon.DGGPR.DecoratedCobordism

/-!
# Coloured spines of handlebodies

## Main definitions

* `DGGPR.DecoratedCobordism.edgeColourings`: the colourings that extend those of the marks.
* `DGGPR.DecoratedCobordism.admissibleColourings`: those with non-zero morphisms at every vertex.
* `DGGPR.DecoratedCobordism.recolour`: the same cobordism with another colouring of its graph
  that agrees with the old one on the ribbons with free ends.
* `DGGPR.CobordismGraph.IsSpine`: the graph is a spine of the filling in which it lies.
* `DGGPR.DecoratedCobordism.IsSpineHandlebody`: a standard handlebody with its graph as a spine.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C}

/-- The graph `G` in the 3-manifold `W` with boundary `S` is a spine of `W`: its vertices are at
most trivalent and `W` is a regular neighbourhood of it.  The second condition is stated through the
complement, and `DGGPR.CobordismGraph.isSpine_iff_regularNeighbourhood` shows that it is the usual
one: `W` is the set `{r ≤ 1}` of a smooth function `r ≥ 0` that vanishes on the graph alone and has
no other critical point.

Every vertex of the graph, a coupon, has at most three edge ends, all on its top base, and the
complement of the graph is `(Σ ∖ P) × [0, 1)`, by a homeomorphism that is the identity on `Σ ∖ P`.
So the components of `W` are handlebodies, and the graph meets the surface in the marked points
alone. Every surface with marked points bounds a manifold with a spine
(`SkeinStructure.GraphBasis.exists_spineHandlebody`).

See more: freedman-walker-wang p.9
See more: freedman-walker-wang p.10
See more: gilmer-masbaum-integral-lattices-tqft p.3
Convention: inner vertices have valence 0 to 3, at most trivalent in freedman-walker-wang p.9; with three at each it is the uni-trivalent spine of gilmer-masbaum p.3 (test); a vertex is a coupon, ends listed from a chosen one; circles without vertices allowed; `W` may be disconnected, a disjoint union of handlebodies. -/
def CobordismGraph.IsSpine {W : BordismB (DecoratedSurface.empty (C := C)).surface S.surface}
    (G : CobordismGraph (S := DecoratedSurface.empty) (S' := S) W) : Prop :=
  (∀ c, G.diagram.graph.legs c false = [] ∧ (G.diagram.graph.legs c true).length ≤ 3) ∧
    ∃ h : {x : W.carrier // x ∉ G.support} ≃ₜ
        {p : S.surface.carrier // p ∉ MarkedPoint.pt '' S.marks} × Ico (0 : ℝ) 1,
      ∀ x p, x.1 = W.outEnd p.1 → h x = (p, ⟨0, le_rfl, zero_lt_one⟩)

namespace DecoratedCobordism

/-- The colourings of the edges of the graph of `M` by a list of colours `V` that extend the
colours of the marked points: every ribbon gets a colour of the list, and a ribbon that ends at a
marked point gets the colour of that point.  Nothing is asked at the vertices: a colouring without
non-zero morphisms at some vertex adds nothing to the sum of the spaces of morphisms at the vertices
(`DGGPR.DecoratedCobordism.exists_directSum_equiv`).  The others are
`DGGPR.DecoratedCobordism.admissibleColourings`.

See more: gilmer-masbaum-integral-lattices-tqft p.7
See more: freedman-walker-wang p.10
Convention: all labellings that extend the marks' (freedman-walker-wang p.10), wider than the admissible ones: no rule at vertices, a colouring with a zero morphism space at a vertex gives no basis vector (test); colours at free ends are read from the graph of `M`, whose ribbons end at marks with their colours. -/
def edgeColourings (M : DecoratedCobordism S S') {ι : Type*} (V : ι → C) :
    Set (Fin M.graph.diagram.graph.ribbons → ι) :=
  {c | ∀ b, M.graph.diagram.graph.IsFree b →
    V (c b.1) = M.graph.diagram.colouring.ribbon b.1}

/-- The admissible colourings of the graph of `M` by a list of colours `V`: those that extend the
colours of the marked points and have a non-zero space of morphisms at every vertex.  For quantum
`sl₂` this is the condition of the source on the three colours at a vertex
(`DGGPR.DecoratedCobordism.mem_admissibleColourings_quantumSl2_iff`).

See more: gilmer-masbaum-integral-lattices-tqft p.7
See more: freedman-walker-wang p.9
Convention: the colours at the marked points are the given ones; for a general category the rule at a vertex is that its space of morphisms is not zero, which for the simple objects of quantum `sl₂` and three edges is the parity condition, the triangle inequalities and the bound by the level. -/
def admissibleColourings (M : DecoratedCobordism S S') {ι : Type*} (V : ι → C) :
    Set (Fin M.graph.diagram.graph.ribbons → ι) :=
  {c ∈ M.edgeColourings V | ∀ v,
    Nontrivial (M.graph.diagram.graph.baseColour (fun r => V (c r)) v false ⟶
      M.graph.diagram.graph.baseColour (fun r => V (c r)) v true)}

/-- The cobordism `M` with the colouring `χ` of the ribbons and coupons of its graph, for a
colouring that keeps the colours of the ribbons with free ends: the manifold, the drawing and the
weight are those of `M`. In the graph theory of a modular category the vector of the recoloured
filling of a surface is multilinear in the colours of the coupons
(`SkeinStructure.GraphBasis.exists_multilinearMap_fillingVector`).

See more: gilmer-masbaum-integral-lattices-tqft p.7
Convention: a colouring gives every ribbon an object and every coupon a morphism; the ribbons at marked points keep the colours of the points. -/
def recolour (M : DecoratedCobordism S S') (χ : M.graph.diagram.graph.Colouring C)
    (h : ∀ b, M.graph.diagram.graph.IsFree b →
      χ.ribbon b.1 = M.graph.diagram.colouring.ribbon b.1) :
    DecoratedCobordism S S' :=
  { M with
    graph :=
      { M.graph with
        diagram :=
          { M.graph.diagram with
            colouring := χ
            free_end := fun b hb => by
              obtain ⟨top, a, ha, hc, h'⟩ := M.graph.diagram.free_end b hb
              exact ⟨top, a, ha, (h b hb).trans hc, h'⟩ } } }

/-- The cobordism `M` from the empty surface to `S` is a standard handlebody with its graph as a
spine: the graph is a spine of the manifold of `M`, the weight is `0`, and the Lagrangian subspace
of `S` is the kernel of the map from the homology of the surface to that of the manifold
(`DGGPR.DecoratedCobordism.isSpineHandlebody_iff_kernel`).

See more: gilmer-masbaum-integral-lattices-tqft p.3
See more: gilmer-masbaum-integral-lattices-tqft p.7
See more: gilmer-masbaum-integral-lattices-tqft p.26
See more: freedman-walker-wang p.9
Convention: inner vertices have valence 0 to 3 (freedman-walker-wang p.9), a generalisation: with three at each it is the uni-trivalent spine (test); a vertex is a coupon, ends listed from a chosen one; circles allowed; the kernel is given by its Poincaré dual, the classes of the surface that extend to the manifold (test), as are the Lagrangian subspaces of `BordismB.ExtendedSurface`. -/
def IsSpineHandlebody (M : DecoratedCobordism DecoratedSurface.empty S) : Prop :=
  M.graph.IsSpine ∧ S.lagrangian = M.toBordismB.pushLagrangian ⊥ ∧ M.weight = 0

end DecoratedCobordism

end DGGPR

end
