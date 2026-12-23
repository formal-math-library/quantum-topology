/-
Localisation relative to a base.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Localisation relative to a base

For a map `q : C ⟶ S` and a set `W` of edges of `C`, the edges in `W` that lie over degenerate
edges of `S` are made invertible over `S`: a coherent isomorphism is glued to each of them, and
the map to `S` is then factored as an inner anodyne map followed by an inner fibration.  When
`S` is a point this is the localisation of `C` at `W`.

The edges are inverted in `C`, not in its fibres one at a time: an edge inverted over one vertex of
`S` can be part of a new edge over another.  For a functor of categories with cocartesian lifts
whose transport keeps `W` the fibres are the localisations of the fibres of `C`, but not in general.

## Main definitions

* `InfinityCat.relativeLocalization q W`: the localisation.
* `InfinityCat.relativeLocalization.toBase q W`: its inner fibration to `S`.
* `InfinityCat.relativeLocalization.unit q W`: the map of `C` to it.
-/

universe u

open CategoryTheory SSet Simplicial Limits Opposite

namespace InfinityCat

variable {C S : SSet.{u}} (q : C ⟶ S) (W : Set (C _⦋1⦌))

/-- The edges in `W` that lie over degenerate edges of the base. -/
abbrev VerticalEdge : Type u :=
  {e : C _⦋1⦌ // e ∈ W ∧ q.app _ e = S.σ 0 (q.app _ (C.δ 1 e))}

/-- The edges to be inverted, as a map from a disjoint union of intervals. -/
noncomputable def verticalEdges : (∐ fun _ : VerticalEdge q W => (Δ[1] : SSet.{u})) ⟶ C :=
  Sigma.desc fun e => SSet.yonedaEquiv.symm e.1

/-- The inclusion of each interval as the forward edge of a coherent isomorphism. -/
noncomputable def intervalsToIsos :
    (∐ fun _ : VerticalEdge q W => (Δ[1] : SSet.{u})) ⟶
      ∐ fun _ : VerticalEdge q W => (coherentIso.{u} : SSet.{u}) :=
  Limits.Sigma.map fun _ => SSet.yonedaEquiv.symm coherentIso.hom.edge

/-- Each coherent isomorphism lies over the base at the source of its edge. -/
noncomputable def isosToBase :
    (∐ fun _ : VerticalEdge q W => (coherentIso.{u} : SSet.{u})) ⟶ S :=
  Sigma.desc fun e => SSet.const (q.app _ (C.δ 1 e.1))

theorem verticalEdges_comp : verticalEdges q W ≫ q = intervalsToIsos q W ≫ isosToBase q W := by
  refine Sigma.hom_ext _ _ fun e => ?_
  rw [verticalEdges, intervalsToIsos, isosToBase, Sigma.ι_desc_assoc, Limits.Sigma.ι_map_assoc,
    Sigma.ι_desc, SSet.comp_const]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, e.2.2]
  exact congrArg (fun f => (S.map (Quiver.Hom.op f)) (q.app _ (C.δ 1 e.1))) (Subsingleton.elim _ _)

/-- The simplicial set `C` with a coherent isomorphism glued to each edge to be inverted. -/
noncomputable abbrev withInverses : SSet.{u} :=
  pushout (verticalEdges q W) (intervalsToIsos q W)

/-- The map to the base of the simplicial set with inverses glued in. -/
noncomputable def withInverses.toBase : withInverses q W ⟶ S :=
  pushout.desc q (isosToBase q W) (verticalEdges_comp q W)

/-- The factorisation of the map to the base by an inner anodyne map and an inner fibration. -/
noncomputable def relativeLocalizationData :
    MorphismProperty.MapFactorizationData innerHornInclusions.{u}.rlp.llp
      innerHornInclusions.{u}.rlp (withInverses.toBase q W) :=
  MorphismProperty.factorizationData _ _ _

/-- The *localisation of `q : C ⟶ S` relative to the base* at the edges `W`: coherent inverses
are glued to the edges of `W` that lie over degenerate edges of `S`, and the result is replaced
by an inner fibration over `S` along an inner anodyne map.  Over a point it is the localisation
`C[W⁻¹]`; over any quasicategory it is `C[W₀⁻¹]` with its map to `S`, where `W₀` are the edges of
`W` over degenerate edges.  Its fibres need not be the localisations of the fibres of `C`.

See more: lurie-ha p.108
Convention: C[W⁻¹] over a base S, not fibre by fibre: only edges of W over degenerate edges are inverted, and one can give new edges over other vertices; over a point (any simplicial set C) it is the source's. Maps: `unit`, `toBase`. Of the replacements, equivalent over S, the small object argument's is taken. -/
noncomputable def relativeLocalization : SSet.{u} :=
  (relativeLocalizationData q W).Z

namespace relativeLocalization

/-- The map to the base. -/
noncomputable def toBase : relativeLocalization q W ⟶ S :=
  (relativeLocalizationData q W).p

/-- The map of `C` to its localisation. -/
noncomputable def unit : C ⟶ relativeLocalization q W :=
  pushout.inl _ _ ≫ (relativeLocalizationData q W).i

end relativeLocalization

end InfinityCat
