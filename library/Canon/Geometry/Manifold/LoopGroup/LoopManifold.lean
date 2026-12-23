/-
Hamiltonian loop group spaces whose components may have different model spaces.
-/
import Canon.Geometry.Manifold.LoopGroup.Correspondence
import Mathlib.Algebra.Group.Action.Sigma

/-!
# Loop group spaces of several models

A Banach manifold may have components modelled on different Banach spaces, as a finite-dimensional
manifold may have components of different dimensions.  A Hamiltonian loop group space of this kind
is a disjoint union of spaces that each have one model.  For a nontrivial group one model is
enough; over the trivial group the compact quasi-Hamiltonian spaces with components of several
dimensions need several.

## Main definitions

* `LieGroup.HamiltonianLoopManifold`: the disjoint unions.
* `LieGroup.HamiltonianLoopManifold.carrier`, `LieGroup.HamiltonianLoopManifold.momentMap`: the
  manifold and its moment map.
* `LieGroup.HamiltonianLoopManifold.IsIsomorphic`: their isomorphisms.
* `LieGroup.HamiltonianLoopManifold.IsHolonomyManifold`: their holonomy manifolds.
-/

open Filter
open scoped Manifold ContDiff Topology

universe v

noncomputable section

namespace LieGroup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]
  {m : OrthogonalStructure 𝓘(ℝ, E) G}

/-- A **Hamiltonian loop group space of several models**: the disjoint union of Hamiltonian loop
group spaces, each modelled on a Banach space of its own.

See more: amm-lie-group-valued p.17
Convention: a Banach manifold may be modelled on different spaces on different components; it is given by countably many open invariant pieces of one model each, a piece may be empty. For a proper moment map finitely many pieces are nonempty. -/
structure HamiltonianLoopManifold (m : OrthogonalStructure 𝓘(ℝ, E) G) (s : ℝ)
    [Fact (1 / 2 < s)] where
  /-- The pieces. -/
  part : ℕ → HamiltonianLoopSpace.{v} m s

namespace HamiltonianLoopManifold

/-- The **underlying space** of a loop group space of several models: the disjoint union of its
pieces, with the topology of the disjoint union and the action of the loops on each piece.

See more: amm-lie-group-valued p.17
Convention: a Banach manifold with several models is given by its pieces, so its space is their topological sum. -/
abbrev carrier (N : HamiltonianLoopManifold.{v} m s) : Type v :=
  Σ i, (N.part i).carrier

/-- The **moment map** of a loop group space of several models, with values in the connections: on
each piece it is the moment map of that piece.

See more: amm-lie-group-valued p.17
Convention: the values are connections of class `H^(s-1)`, as for the pieces. -/
def momentMap (N : HamiltonianLoopManifold.{v} m s) (x : N.carrier) : LoopConnection E s :=
  (N.part x.1).momentMap x.2

/-- A map of disjoint unions is near each point a smooth map of two pieces that pulls back the
two-form. -/
def PullsBackForm (N N' : HamiltonianLoopManifold.{v} m s) (e : N.carrier → N'.carrier) : Prop :=
  ∀ (i : ℕ) (x : (N.part i).carrier),
    ∃ f : (N.part i).carrier → (N'.part (e ⟨i, x⟩).1).carrier,
      (∀ᶠ z in 𝓝 x, e ⟨i, z⟩ = ⟨_, f z⟩) ∧
        ContMDiffAt 𝓘(ℝ, (N.part i).Model) 𝓘(ℝ, (N'.part (e ⟨i, x⟩).1).Model) ∞ f x ∧
          Manifold.pullback 𝓘(ℝ, (N.part i).Model) 𝓘(ℝ, (N'.part (e ⟨i, x⟩).1).Model) f
            (N'.part (e ⟨i, x⟩).1).form x = (N.part i).form x

/-- Two Hamiltonian loop group spaces of several models are **isomorphic** if an equivariant
diffeomorphism carries the two-form and the moment map of one to those of the other: an
equivariant homeomorphism that keeps the moment map and that, with its inverse, is near each point
a smooth map pulling back the two-forms.

See more: amm-lie-group-valued p.13
See more: amm-lie-group-valued p.17
Convention: pieces need not correspond; a homeomorphism smooth in both directions is a diffeomorphism of the manifolds. -/
def IsIsomorphic (N N' : HamiltonianLoopManifold.{v} m s) : Prop :=
  ∃ e : N.carrier ≃ₜ N'.carrier,
    (∀ (γ : SobolevLoop E G s) (x : N.carrier), e (γ • x) = γ • e x) ∧
      (∀ x, N'.momentMap (e x) = N.momentMap x) ∧
        N.PullsBackForm N' e ∧ N'.PullsBackForm N e.symm

/-- The family `M`, one quasi-Hamiltonian space in each dimension, is the **holonomy manifold** of
`N`: the quotient `N / ΩG` is the disjoint union of the spaces `M d`, the loops act on it through
their value at `0`, its map to `G` is the holonomy of the moment map of `N`, and the projection is
a smooth submersion by which the two-form of `M` pulls back to `σ + Ψ^* ϖ`.

See more: amm-lie-group-valued p.17
Convention: a manifold with components of several dimensions is one manifold in each dimension; for a proper moment map the points over one dimension can be modelled on one Banach space. `M` carries the two-form of the page's theorem, by which such an `M` exists. The quotient alone is `HolonomyQuotient`. -/
def IsHolonomyManifold (N : HamiltonianLoopManifold.{v} m s)
    (M : (d : ℕ) → QuasiHamiltonianSpace.{v} m d) : Prop :=
  ∃ e : HolonomyQuotient E G s N.carrier ≃ₜ Σ d, (M d).carrier,
    (∀ (γ : SobolevLoop E G s) (x : N.carrier),
      e (Quotient.mk _ (γ • x)) = γ (0 : AddCircle (1 : ℝ)) • e (Quotient.mk _ x)) ∧
    (∀ x : N.carrier, (M (e (Quotient.mk _ x)).1).momentMap (e (Quotient.mk _ x)).2 =
      loopHolonomy (N.momentMap x) 1) ∧
    ∀ x : N.carrier, ∃ (d : ℕ) (f : (N.part x.1).carrier → (M d).carrier),
      (∀ᶠ z in 𝓝 x.2, e (Quotient.mk _ ⟨x.1, z⟩) = ⟨d, f z⟩) ∧
        ContMDiffAt 𝓘(ℝ, (N.part x.1).Model) (𝓡 d) ∞ f x.2 ∧
          Function.Surjective (mfderiv 𝓘(ℝ, (N.part x.1).Model) (𝓡 d) f x.2) ∧
            Manifold.pullback 𝓘(ℝ, (N.part x.1).Model) (𝓡 d) f (M d).form x.2 =
              (N.part x.1).form x.2 + Manifold.pullback 𝓘(ℝ, (N.part x.1).Model)
                𝓘(ℝ, LoopConnection E s) (N.part x.1).momentMap (loopConnectionForm m) x.2

end HamiltonianLoopManifold

end LieGroup

end
