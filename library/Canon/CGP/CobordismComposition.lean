/-
The composition of decorated cobordisms.
-/
import Canon.CGP.CobordismGluing

/-!
# Composition of decorated cobordisms

Two decorated cobordisms `M₁` from `S` to `S'` and `M₂` from `S'` to `S''` of Blanchet,
Costantino, Geer and Patureau-Mirand, the outgoing surface of the first being the incoming
surface of the second, have a composition `M₂ ∘ M₁` from `S` to `S''`: the manifolds are glued
along `S'`, the graphs are joined at the marked points of `S'`, the classes are glued, and the
weight is the sum of the weights corrected by a Maslov index.

## Main definitions

* `CGP.DecoratedCobordism.IsComposition M₁ M₂ X`: `X` is a composition `M₂ ∘ M₁`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

namespace CGP

namespace DecoratedCobordism

variable {r : ℕ} [NeZero r] {S S' S'' : DecoratedSurface r}

/-- The decorated cobordism `X` from `S` to `S''` is a **composition** `M₂ ∘ M₁` of the decorated
cobordisms `M₁` from `S` to `S'` and `M₂` from `S'` to `S''`: there are maps `j₁` and `j₂` of
the manifolds of `M₁` and `M₂` into that of `X` such that

1. the manifold of `X` is `M₁ ∪ M₂`, glued along `S'` by the parametrisations of the boundary,
   with the boundary of `X` parametrised by `S` through `M₁` and by `S''` through `M₂`;
2. the graph of `X` is `T₁ ∪ T₂`, joined at the marked points of `S'`: its points are the
   images of the points of the two graphs, and away from the seam, which the graph meets in
   the marked points of `S'` only, its figure is the union of the images of the two figures;
3. the class of `X` is the restriction of a class, relative to the base points of `S`, `S'`
   and `S''`, whose pull-backs along `j₁` and `j₂` are the classes of `M₁` and `M₂`;
4. the weight of `X` is `n₁ + n₂ - μ(M₁_*(L), L', M₂^*(L''))`: the sum of the weights minus
   the Maslov index, for the intersection form of `S'`, of the Lagrangian subspace of `S`
   carried through `M₁`, that of `S'`, and that of `S''` carried back through `M₂`.

See more: bcgp-non-semisimple-tqft p.12
Convention: a relation between representatives, the same as `CGP.DecoratedCobordism.IsGluing`: `X` is any decorated cobordism so glued (`BordismB.IsGluing`); the two surfaces coincide by the typing of `M₁` and `M₂`; the Lagrangian subspaces are those of the Poincaré dual cohomology classes. -/
def IsComposition (M₁ : DecoratedCobordism S S') (M₂ : DecoratedCobordism S' S'')
    (X : DecoratedCobordism S S'') : Prop :=
  ∃ (j₁ : M₁.toBordismB.carrier → X.toBordismB.carrier)
    (j₂ : M₂.toBordismB.carrier → X.toBordismB.carrier),
    BordismB.IsGluing M₁.toBordismB M₂.toBordismB X.toBordismB j₁ j₂ ∧
    X.graph.support = j₁ '' M₁.graph.support ∪ j₂ '' M₂.graph.support ∧
    {z ∈ X.graph.figure.1 | z.1 ∉ range (j₁ ∘ M₁.toBordismB.outEnd)} =
      (M₁.graph.figure.map j₁).1 ∪ (M₂.graph.figure.map j₂).1 ∧
    X.graph.figure.2 = (M₁.graph.figure.map j₁).2 ∪ (M₂.graph.figure.map j₂).2 ∧
    (∃ c : relativeCohomology ℤ ↥(X.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (X.graph.basePoints ∪ Subtype.val ⁻¹' ((j₁ ∘ M₁.toBordismB.outEnd) '' range S'.base)) 1,
      relativeCohomology.IsPullbackOn ℤ _ 1 j₁ M₁.cohomologyClass c ∧
      relativeCohomology.IsPullbackOn ℤ _ 1 j₂ M₂.cohomologyClass c ∧
      relativeCohomology.IsPullbackOn ℤ _ 1 id X.cohomologyClass c) ∧
    ∃ β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S'.surface.carrier ℝ 1),
      S'.surface.IsCupPairing (p := 1) (q := 1) ℝ β ∧
      X.weight = M₁.weight + M₂.weight -
        β.maslovIndexB (M₁.toBordismB.pushLagrangian S.lagrangian) S'.lagrangian
          (M₂.toBordismB.pullLagrangian S''.lagrangian)

end DecoratedCobordism

end CGP
