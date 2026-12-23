/-
Coloured cobordisms with Lagrangian subspaces and weights.
-/
import Canon.Bordism.Extended
import Canon.FurtherTheory.GraphHQFT.Gluing

/-!
# Extended coloured cobordisms

The surgery theory of a crossed category acts on coloured cobordisms with extension data: Lagrangian
subspaces of the surfaces and integer weights of the cobordisms.  The weight of a composite is
corrected by a Maslov index.

## Main definitions

* `DefectTQFT.ExtendedColouredSurface`: coloured surfaces with a Lagrangian subspace.
* `DefectTQFT.ExtendedColouredXGraph`: coloured cobordisms between them with a weight.
* `DefectTQFT.ExtendedColouredXGraph.IsComposite`: their composition.
-/

open AlgebraicTopology TensorCat CategoryTheory MonoidalCategory FurtherTheory.GraphHQFT

universe w w' v' v u

noncomputable section

namespace DefectTQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- The closed oriented surface under a coloured surface, forgetting all points and the colours. -/
def closedSurface {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
    (M : ColouredSurface S φ) : BordismB.ClosedOrientedManifold 2 where
  carrier := M.M
  orientation := M.orientation.toOrientation

/-- An **extended coloured surface** `(M, λ)`: a coloured `G`-surface `M`, which has coloured marked
points, a base point in every component and a class of maps to `X`, together with a Lagrangian
subspace `λ` of its first real cohomology for the intersection form.  By Poincaré duality this is a
Lagrangian subspace of the first real homology, as in the sources
(`DefectTQFT.ExtendedColouredSurface.exists_equiv_lagrangianHomology`).  For the trivial group and a
one-point space they are, up to isomorphism, the punctured surfaces with a Lagrangian subspace of
the theory of Reshetikhin and Turaev, wherever their base points are:
`DefectTQFT.ExtendedColouredSurface.exists_isPunctured`.

See more: cmrss-reshetikhin-turaev-tqfts p.12
See more: turaev-virelizier-3-dimensional-homotopy p.18
See more: bcgp-non-semisimple-tqft p.10
Convention: Turaev–Virelizier's coloured `G`-surfaces, so with base points and a class of maps to `X`, not a cohomology class; for trivial `G` and a point `X` all base points give isomorphic surfaces; components not ordered; `λ` in first real cohomology, Poincaré dual, as in `BordismB.ExtendedSurface`. -/
structure ExtendedColouredSurface (S : BraidedGCrossed k G C)
    (φ : FundamentalGroup.Concat X x ≃* G) extends ColouredSurface S φ where
  /-- The Lagrangian subspace. -/
  lagrangian : Submodule ℝ (singularCohomologyB ℝ M ℝ 1)
  /-- It is Lagrangian for the intersection form. -/
  isLagrangian : (closedSurface toColouredSurface).IsLagrangianB lagrangian

variable [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- An **extended coloured `G`-graph** `(P, n)` from the extended coloured surface `M` to `N`: a
coloured `G`-cobordism `P` from `M` to `N`, a 3-manifold with a coloured ribbon graph and a class of
maps to `X`, together with an integer `n`, its weight. The composite of two of them has the weight
of the sources, with Lagrangian subspaces of the first real homology, by
`DefectTQFT.ExtendedColouredXGraph.isComposite_iff_homology`.

See more: cmrss-reshetikhin-turaev-tqfts p.12
See more: turaev-virelizier-3-dimensional-homotopy p.25
See more: bcgp-non-semisimple-tqft p.11
Convention: a representative of a morphism, not its class, compared with others by `ColouredCobordism.SameMorphism` and weight; CMRSS's extension data on Turaev–Virelizier's `G`-cobordisms; `λ` in first cohomology; no admissibility, which BCGP's colours need; graphs, colours and smoothness as `ColouredXGraph`. -/
structure ExtendedColouredXGraph (M N : ExtendedColouredSurface S φ) extends
    toCobordism : ColouredCobordism M.toColouredSurface N.toColouredSurface where
  /-- The weight. -/
  weight : ℤ

namespace ExtendedColouredXGraph

/-- The restriction of cohomology classes of the manifold of a coloured graph to a surface that is
identified with an end of it. -/
def restrict {M : ColouredSurface S φ} {P : ColouredXGraph S φ} {o : Bool} (f : M.EndIso P o) :
    singularCohomologyB ℝ P.space.W ℝ 1 →ₗ[ℝ] singularCohomologyB ℝ M.M ℝ 1 :=
  singularCohomologyB.map ℝ ℝ 1 ⟨f.toFun, by
    refine Continuous.comp ?_ f.toDiffeomorph.continuous
    cases o
    exacts [P.space.isClosedEmbedding₀.continuous, P.space.isClosedEmbedding₁.continuous]⟩

variable {L M N : ExtendedColouredSurface S φ} (P : ExtendedColouredXGraph L M)

/-- The extended coloured graph `(Q, m)` from `L` to `N` is **composed** of `(P, n)` from `L` to `M`
and `(R, n')` from `M` to `N`: `Q` is composed of `P` and `R`, and
`m = n + n' - μ(P_* λ, λ', R^* λ'')`.  Here `λ`, `λ'` and `λ''` are the Lagrangian subspaces of `L`,
`M` and `N`, the subspace `P_* λ` consists of the restrictions to `M` of the classes of `P` that
restrict into `λ`, the subspace `R^* λ''` likewise, and `μ` is the Maslov index for the intersection
form of `M`.  With Lagrangian subspaces of the first real homology, as in the sources, the
composites and their weights are the same
(`DefectTQFT.ExtendedColouredXGraph.isComposite_iff_homology`).  If `X` is a CW complex of type
`K(G, 1)`, there is a composite, and all composites represent one morphism
(`DefectTQFT.ExtendedColouredXGraph.exists_isComposite_forall`).

See more: cmrss-reshetikhin-turaev-tqfts p.12
See more: turaev-virelizier-3-dimensional-homotopy p.21
See more: bcgp-non-semisimple-tqft p.12
Convention: a relation between representatives; Lagrangian subspaces in Poincaré dual cohomology, as for `BordismB.ExtendedBordismB.IsGluing`; Turaev's Maslov index for the form `(a, b) ↦ ⟨a ∪ b, M⟩`; coloured `G`-cobordisms glued as on Turaev–Virelizier p.21. -/
def IsComposite (R : ExtendedColouredXGraph M N) (Q : ExtendedColouredXGraph L N) : Prop :=
  Nonempty (P.toCobordism.Composite R.toCobordism Q.toCobordism) ∧
    ∃ β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ M.M ℝ 1),
      (closedSurface M.toColouredSurface).IsCupPairing (p := 1) (q := 1) ℝ β ∧
        Q.weight = P.weight + R.weight -
          β.maslovIndexB ((L.lagrangian.comap (restrict P.source)).map (restrict P.target))
            M.lagrangian ((N.lagrangian.comap (restrict R.target)).map (restrict R.source))

end ExtendedColouredXGraph

end DefectTQFT

end
