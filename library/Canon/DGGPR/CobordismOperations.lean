/-
Composition, disjoint union and cylinders of decorated cobordisms coloured by a category.
-/
import Canon.CGP.Cylinder
import Canon.DGGPR.DecoratedCobordism

/-!
# Operations on decorated cobordisms

The operations of the category of decorated cobordisms, as relations between representatives.

## Main definitions

* `DGGPR.DecoratedCobordism.IsGluing`: composition, with the Maslov correction of the weight.
* `DGGPR.DecoratedCobordism.IsDisjointUnion`: the tensor product.
* `DGGPR.DecoratedCobordism.IsMappingCylinder`: mapping cylinders, for identities and structure
  morphisms.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory Set

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The vertical ribbons over the marked points of `S` in a cylinder parametrised by `j`, with
the colours, signs and framings of the points. -/
def verticalFigure (S : DecoratedSurface C) {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (j : ℝ → S.surface.carrier → X) :
    BordismFigure C X :=
  ({z | ∃ p ∈ S.marks, ∃ t ∈ Ioo (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = ⟨j t p.pt,
      (a * if p.positive then 1 else -1) •
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s p.pt) t 1,
      b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j t) p.pt p.vec +
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s p.pt) t 1,
      p.colour⟩}, ∅)

namespace DecoratedCobordism

variable {S S' S'' : DecoratedSurface C}

/-- `X` is a composite of `M₁` followed by `M₂`: the manifolds are glued along the middle
surface, the graphs along its marked points, and the weight is
`n₁ + n₂ - μ (M₁_* L, L', M₂^* L'')` with the Maslov index `μ`.

See more: rggpr-3-dimensional-tqfts p.27
See more: cmrss-reshetikhin-turaev-tqfts p.12
Convention: a relation between representatives; the Lagrangian subspaces are those of the Poincaré dual cohomology classes. -/
def IsGluing (M₁ : DecoratedCobordism S S') (M₂ : DecoratedCobordism S' S'')
    (X : DecoratedCobordism S S'') : Prop :=
  ∃ (j₁ : M₁.toBordismB.carrier → X.toBordismB.carrier)
    (j₂ : M₂.toBordismB.carrier → X.toBordismB.carrier),
    BordismB.IsGluing M₁.toBordismB M₂.toBordismB X.toBordismB j₁ j₂ ∧
    X.graph.support = j₁ '' M₁.graph.support ∪ j₂ '' M₂.graph.support ∧
    {z ∈ X.graph.figure.1 | z.1 ∉ range (j₁ ∘ M₁.toBordismB.outEnd)} =
      (M₁.graph.figure.map j₁).1 ∪ (M₂.graph.figure.map j₂).1 ∧
    X.graph.figure.2 = (M₁.graph.figure.map j₁).2 ∪ (M₂.graph.figure.map j₂).2 ∧
    ∃ β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S'.surface.carrier ℝ 1),
      S'.surface.IsCupPairing (p := 1) (q := 1) ℝ β ∧
      X.weight = M₁.weight + M₂.weight -
        β.maslovIndexB (M₁.toBordismB.pushLagrangian S.lagrangian) S'.lagrangian
          (M₂.toBordismB.pullLagrangian S''.lagrangian)

variable {S₁ S₁' S₂ S₂' : DecoratedSurface C}

/-- `X` is a disjoint union of `M₁` and `M₂`: manifold and graph are the disjoint unions and the
weights add.

See more: rggpr-3-dimensional-tqfts p.27
See more: cmrss-reshetikhin-turaev-tqfts p.12
Convention: a relation between representatives. -/
def IsDisjointUnion (M₁ : DecoratedCobordism S₁ S₁') (M₂ : DecoratedCobordism S₂ S₂')
    (X : DecoratedCobordism (S₁.sum S₂) (S₁'.sum S₂')) : Prop :=
  ∃ ψ : (M₁.toBordismB.sum M₂.toBordismB).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
      X.toBordismB.carrier,
    CGP.IsBordismEquiv (M₁.toBordismB.sum M₂.toBordismB) X.toBordismB ψ ∧
    X.graph.figure.1 = (M₁.graph.figure.map (ψ ∘ Sum.inl)).1 ∪
      (M₂.graph.figure.map (ψ ∘ Sum.inr)).1 ∧
    X.graph.figure.2 = (M₁.graph.figure.map (ψ ∘ Sum.inl)).2 ∪
      (M₂.graph.figure.map (ψ ∘ Sum.inr)).2 ∧
    X.weight = M₁.weight + M₂.weight

/-- `M` is a mapping cylinder of the diffeomorphism `f` of the surfaces: `[0, 1] × Σ'` with the
incoming end read through `f`, the vertical ribbons over the marked points and weight `0`.  For
`f` the identity it is the identity `(Σ × I, P × I, 0)`.

See more: rggpr-3-dimensional-tqfts p.27
See more: cmrss-reshetikhin-turaev-tqfts p.12
Convention: a relation between representatives; the Lagrangian subspaces are not compared. -/
def IsMappingCylinder (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (M : DecoratedCobordism S S') : Prop :=
  ∃ ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ 1).prod (𝓡 2)⟯
      (Icc (0 : ℝ) 1 × S'.surface.carrier),
    CGP.IsCylinderMap M.toBordismB f ψ ∧
    M.graph.figure =
      verticalFigure S' (fun t x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)) ∧
    M.weight = 0

end DecoratedCobordism

end DGGPR

end
