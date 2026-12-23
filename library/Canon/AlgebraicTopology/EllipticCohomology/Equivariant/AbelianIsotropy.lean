import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Homotopy.HomotopyGroup

universe w u

open scoped Manifold ContDiff Topology

namespace MulAction

/-- A `G`-space `X` (`G` a compact Lie group) is a model of `E^ab G`, the classifying space for
abelian isotropy, if for every closed subgroup `H ⊆ G` the fixed points `X^H` are empty when `H`
is nonabelian and weakly contractible (nonempty, with all homotopy groups `π_n(X^H, x)`, `n ≥ 0`,
trivial at every basepoint) when `H` is abelian.
See more: Lurie, A survey of elliptic cohomology, Proposition 3.3(5), p. 26.
Catalogue: ht-con-e-ab-g-the-classifying-space-for-abelian-isotropy. -/
def IsClassifyingSpaceAbelianIsotropy (V : Type u) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (G : Type u) [Group G] [TopologicalSpace G]
    [ChartedSpace V G] [LieGroup 𝓘(ℝ, V) ω G] [CompactSpace G]
    (X : Type w) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] : Prop :=
  ∀ H : Subgroup G, IsClosed (H : Set G) →
    (IsMulCommutative H → Nonempty (fixedPoints H X) ∧
      ∀ (n : ℕ) (x : fixedPoints H X), Subsingleton (π_ n (fixedPoints H X) x)) ∧
    (¬ IsMulCommutative H → IsEmpty (fixedPoints H X))

end MulAction

/-- `E^ab G`, the classifying `G`-space for abelian isotropy of a compact Lie group `G`: a
topological space with a continuous `G`-action whose fixed points `(E^ab G)^H`, `H ⊆ G` closed,
are empty for `H` nonabelian and weakly contractible for `H` abelian.
See more: Lurie, A survey of elliptic cohomology, Proposition 3.3(5), p. 26.
Catalogue: ht-con-e-ab-g-the-classifying-space-for-abelian-isotropy. -/
structure ClassifyingSpaceAbelianIsotropy (V : Type u) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (G : Type u) [Group G] [TopologicalSpace G]
    [ChartedSpace V G] [LieGroup 𝓘(ℝ, V) ω G] [CompactSpace G] where
  /-- The underlying space of `E^ab G`. -/
  carrier : Type w
  /-- Its topology. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- The action of `G`. -/
  [mulAction : MulAction G carrier]
  /-- The action map `G × E^ab G → E^ab G` is continuous. -/
  [continuousSMul : ContinuousSMul G carrier]
  /-- Fixed points: empty for closed nonabelian, weakly contractible for closed abelian `H`. -/
  isClassifying : MulAction.IsClassifyingSpaceAbelianIsotropy V G carrier

namespace ClassifyingSpaceAbelianIsotropy

attribute [instance] topologicalSpace mulAction continuousSMul

/-- The underlying space of `E^ab G`, used as a type.
See more: Lurie, A survey of elliptic cohomology, Proposition 3.3(5), p. 26.
Catalogue: ht-con-e-ab-g-the-classifying-space-for-abelian-isotropy. -/
instance (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (G : Type u) [Group G] [TopologicalSpace G] [ChartedSpace V G] [LieGroup 𝓘(ℝ, V) ω G]
    [CompactSpace G] : CoeSort (ClassifyingSpaceAbelianIsotropy.{w} V G) (Type w) :=
  ⟨ClassifyingSpaceAbelianIsotropy.carrier⟩

end ClassifyingSpaceAbelianIsotropy
