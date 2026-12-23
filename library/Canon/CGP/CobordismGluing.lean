/-
Composition and disjoint union of decorated cobordisms.
-/
import Canon.CGP.DecoratedCobordism

/-!
# Gluing and disjoint union of decorated cobordisms

Decorated cobordisms are composed by gluing along a common decorated surface, with the correction
of the weights by a Maslov index, and their tensor product is the disjoint union.  Both
operations are relations between representatives here, as for collared bordisms
(`BordismB.IsGluing`) and extended bordisms (`BordismB.ExtendedBordismB.IsGluing`).

## Main definitions

* `CGP.DecoratedCobordism.IsGluing M₁ M₂ X`: `X` is a composition of `M₁` followed by `M₂`.
* `CGP.DecoratedCobordism.IsDisjointUnion M₁ M₂ X`: `X` is a disjoint union of `M₁` and `M₂`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

noncomputable section

namespace CGP

namespace DecoratedCobordism

variable {r : ℕ} [NeZero r] {S S' S'' : DecoratedSurface r}

/-- The decorated cobordism `X` from `S` to `S''` is a **gluing** (a composition `M₂ ∘ M₁`) of
the decorated cobordisms `M₁` from `S` to `S'` and `M₂` from `S'` to `S''` along `S'`: there are
maps `j₁` and `j₂` of the manifolds of `M₁` and `M₂` into that of `X` such that

* the bordism of `X` is a gluing of the bordisms of `M₁` and `M₂` (`BordismB.IsGluing`);
* the graph of `X` is the union of the graphs of `M₁` and `M₂`, joined at the marked points of
  `S'`: its points are the images of the points of the two graphs, and away from the seam its
  figure is the union of the images of the two figures;
* the class of `X` is the restriction of a class `c`, relative to the base points of the three
  surfaces, whose pull-backs along `j₁` and `j₂` are the classes of `M₁` and `M₂`;
* the weight of `X` is `n₁ + n₂ - μ(M₁_*(L), L', M₂^*(L''))`: the sum of the weights minus the
  Maslov index, for the intersection form of `S'`, of the Lagrangian subspace of `S` carried
  through `M₁`, the Lagrangian subspace of `S'`, and the Lagrangian subspace of `S''` carried
  back through `M₂`.

See more: bcgp-non-semisimple-tqft p.12
Convention: a relation between representatives; the bordisms are glued as in `BordismB.IsGluing`; the class is the restriction of the class of the source's Lemma 3.6, relative to the base points of the three surfaces; the Lagrangian subspaces are those of the Poincaré dual cohomology classes. -/
def IsGluing (M₁ : DecoratedCobordism S S') (M₂ : DecoratedCobordism S' S'')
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

variable {S₁ S₁' S₂ S₂' : DecoratedSurface r}

/-- The decorated cobordism `X` from `S₁ ⊔ S₂` to `S₁' ⊔ S₂'` is a **disjoint union** of the
decorated cobordisms `M₁` from `S₁` to `S₁'` and `M₂` from `S₂` to `S₂'`: there is an
orientation-preserving diffeomorphism `ψ` from the disjoint union of the bordisms of `M₁` and
`M₂` onto the bordism of `X`, which respects the collars near the boundary, such that the graph
of `X` is the union of the images of the graphs of `M₁` and `M₂`, the class of `X` pulls back to
the classes of `M₁` and `M₂`, and the weight of `X` is the sum of the weights.

See more: bcgp-non-semisimple-tqft p.13
Convention: a relation between representatives: `X` is any decorated cobordism whose manifold is identified with the disjoint union `BordismB.sum`, compatibly with the collars of the ends. -/
def IsDisjointUnion (M₁ : DecoratedCobordism S₁ S₁') (M₂ : DecoratedCobordism S₂ S₂')
    (X : DecoratedCobordism (S₁.sum S₂) (S₁'.sum S₂')) : Prop :=
  ∃ ψ : (M₁.toBordismB.sum M₂.toBordismB).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
      X.toBordismB.carrier,
    IsBordismEquiv (M₁.toBordismB.sum M₂.toBordismB) X.toBordismB ψ ∧
    X.graph.figure.1 = (M₁.graph.figure.map (ψ ∘ Sum.inl)).1 ∪
      (M₂.graph.figure.map (ψ ∘ Sum.inr)).1 ∧
    X.graph.figure.2 = (M₁.graph.figure.map (ψ ∘ Sum.inl)).2 ∪
      (M₂.graph.figure.map (ψ ∘ Sum.inr)).2 ∧
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 (ψ ∘ Sum.inl)
      M₁.cohomologyClass X.cohomologyClass ∧
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 (ψ ∘ Sum.inr)
      M₂.cohomologyClass X.cohomologyClass ∧
    X.weight = M₁.weight + M₂.weight

end DecoratedCobordism

end CGP
