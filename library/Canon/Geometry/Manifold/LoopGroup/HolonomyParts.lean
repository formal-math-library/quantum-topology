/-
The holonomy manifold of a loop group space, given by its parts of each dimension.
-/
import Canon.Geometry.Manifold.LoopGroup.Correspondence

/-!
# The parts of a holonomy manifold

A manifold is modelled on one space, while the quotient `N / ΩG` of a Hamiltonian loop group
space may have components of several dimensions. Such a quotient is given here by one manifold
with an action of `G` and a map to `G` in each dimension, over an invariant open cover of `N` by
disjoint sets. Its two-form is no datum: it is constructed by the equivalence theorem.

## Main definitions

* `LieGroup.HolonomyParts`: the parts of the holonomy manifold.
* `LieGroup.HolonomyParts.IsInducedForm`: the two-form of a part comes from `σ + Ψ^* ϖ`.
* `LieGroup.HolonomyParts.space`: a part with a two-form as a quasi-Hamiltonian space.
-/

open scoped Manifold ContDiff

universe v

noncomputable section

namespace LieGroup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]
  {m : OrthogonalStructure 𝓘(ℝ, E) G}

/-- The **holonomy manifold** `Hol(N)` of a Hamiltonian loop group space `N`, with its action of
`G` and its map to `G`, given by its parts in the dimensions `d`: disjoint invariant open sets
cover `N`, and each is projected onto a manifold of dimension `d` with the based loops as fibres,
the loops acting through their value at `0` and the map to `G` induced by the moment map and the
holonomy.

See more: amm-lie-group-valued p.17
Convention: a manifold has one model space here, so components of different dimension are different parts; a part may be empty; Hausdorff manifolds diffeomorphic to the quotients by the based loops qualify; they exist for a proper moment map. -/
structure HolonomyParts (N : HamiltonianLoopSpace.{v} m s) where
  /-- The points of the part of dimension `d`. -/
  part : ℕ → Type v
  /-- The topology of a part. -/
  [topologicalSpace : ∀ d, TopologicalSpace (part d)]
  [t2Space : ∀ d, T2Space (part d)]
  /-- The charts of a part. -/
  [chartedSpace : ∀ d, ChartedSpace (EuclideanSpace ℝ (Fin d)) (part d)]
  [isManifold : ∀ d, IsManifold (𝓡 d) ∞ (part d)]
  /-- The action of `G` on a part. -/
  [mulAction : ∀ d, MulAction G (part d)]
  /-- The map of a part to `G`. -/
  momentMap : ∀ d, part d → G
  /-- The points of `N` over that part. -/
  preimage : ℕ → TopologicalSpace.Opens N.carrier
  /-- The loops preserve them. -/
  smul_mem : ∀ (d : ℕ) (γ : SobolevLoop E G s), ∀ x ∈ preimage d, γ • x ∈ preimage d
  /-- The projection onto the part. -/
  proj : ∀ d, (N.restrict (preimage d) (smul_mem d)).carrier → part d
  /-- A point lies over one part at most. -/
  pairwise_disjoint : Pairwise (Function.onFun Disjoint preimage)
  /-- Every point lies over some part. -/
  iSup_eq_top : (⨆ d, preimage d) = ⊤
  /-- Each part is the quotient of its piece of `N` by the based loops. -/
  isHolonomyManifold : ∀ d,
    IsHolonomyManifold 𝓘(ℝ, (N.restrict (preimage d) (smul_mem d)).Model) (𝓡 d) m
      (N.restrict (preimage d) (smul_mem d)).form (N.restrict (preimage d) (smul_mem d)).momentMap
      (momentMap d) (proj d)

namespace HolonomyParts

variable {N : HamiltonianLoopSpace.{v} m s}

instance instTopologicalSpacePart (P : HolonomyParts N) (d : ℕ) : TopologicalSpace (P.part d) :=
  P.topologicalSpace d

instance instT2SpacePart (P : HolonomyParts N) (d : ℕ) : T2Space (P.part d) :=
  P.t2Space d

instance instChartedSpacePart (P : HolonomyParts N) (d : ℕ) :
    ChartedSpace (EuclideanSpace ℝ (Fin d)) (P.part d) :=
  P.chartedSpace d

instance instIsManifoldPart (P : HolonomyParts N) (d : ℕ) : IsManifold (𝓡 d) ∞ (P.part d) :=
  P.isManifold d

instance instMulActionPart (P : HolonomyParts N) (d : ℕ) : MulAction G (P.part d) :=
  P.mulAction d

/-- A two-form `τ` on the part of dimension `d`, whose tangent spaces are `ℝ^d`, is the one **induced**
by the loop group space: the form `σ + Ψ^* ϖ` on the points over that part is its pullback by the
projection.

See more: amm-lie-group-valued p.17
Convention: any field of alternating forms on the part may be tested; that exactly one passes when the moment map is proper is part of the equivalence theorem. -/
def IsInducedForm (P : HolonomyParts N) (d : ℕ)
    (τ : P.part d → EuclideanSpace ℝ (Fin d) [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  Manifold.pullback 𝓘(ℝ, (N.restrict _ (P.smul_mem d)).Model) (𝓡 d) (P.proj d) τ =
    (N.restrict _ (P.smul_mem d)).form +
      Manifold.pullback 𝓘(ℝ, (N.restrict _ (P.smul_mem d)).Model) 𝓘(ℝ, LoopConnection E s)
        (N.restrict _ (P.smul_mem d)).momentMap (loopConnectionForm m)

/-- The **quasi-Hamiltonian space of a part**: the manifold of the part of dimension `d`, with its
action of `G`, its map to `G` and a two-form `τ` that satisfies the axioms with them. For the
induced form this is the structure that the holonomy manifold carries.

See more: amm-lie-group-valued p.17
Convention: the two-form is given, with the proof of the axioms; the equivalence theorem shows that the induced one is such a form. -/
def space (P : HolonomyParts N) (d : ℕ)
    (τ : (p : P.part d) → TangentSpace (𝓡 d) p [⋀^Fin 2]→L[ℝ] ℝ)
    (h : IsQuasiHamiltonian (𝓡 d) m τ (P.momentMap d)) : QuasiHamiltonianSpace.{v} m d :=
  ⟨P.part d, τ, P.momentMap d, h⟩

end HolonomyParts

end LieGroup
