import Mathlib.Algebra.Group.Pointwise.Set.Scalar
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

open Set
open scoped Pointwise

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- A set `A` *eventually does not return* under the flow `φ`: `A` is measurable and there is a
`T > 0` with `μ(A ∩ φ_t(A)) = 0` for all `t > T`.
See more: Thurston, The Geometry and Topology of Three-Manifolds, Theorem 9.9.1(b),
parenthetical definition.
Catalogue: qt-def-dissipative-flow. -/
def IsEventuallyNonreturning (φ : ℝ → X → X) (μ : Measure X) (A : Set X) : Prop :=
  MeasurableSet A ∧ ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T < t → μ (A ∩ φ t '' A) = 0

/-- A flow `φ` on `(X, μ)` is *recurrent* when, for every measurable `A` with `μ A > 0` and every
`T > 0`, there is a `t ≥ T` with `μ(A ∩ φ_t(A)) > 0`.
This is more general than the source (Theorem 9.9.1(c), p. 277). The source's `φ_t` is a flow,
with the laws that word carries (`φ_0 = id`, `φ_{s+t} = φ_s ∘ φ_t`; the source does not state
them); here `φ` is any family of maps `ℝ → X → X`: neither the flow laws nor measurability of the
maps nor invariance of the measure class is asked. The source's "measure set" is read as a
measurable set.
See more: Thurston, The Geometry and Topology of Three-Manifolds, Theorem 9.9.1(c),
parenthetical definition.
Catalogue: qt-def-recurrent-dynamical-system. -/
def IsRecurrentFlow (φ : ℝ → X → X) (μ : Measure X) : Prop :=
  ∀ A : Set X, MeasurableSet A → μ A ≠ 0 → ∀ T : ℝ, 0 < T →
    ∃ t : ℝ, T ≤ t ∧ μ (A ∩ φ t '' A) ≠ 0

/-- A flow `φ` on `(X, μ)` is *dissipative* when `X` is covered, up to a null set, by countably
many sets that eventually do not return. The source covers `X` by the translates `φ_t(A)` of one
such set. That union is uncountable and must be read up to null sets: a null set meeting every orbit
never returns, and would make every rotation of the circle dissipative.
See more: Thurston, The Geometry and Topology of Three-Manifolds, Theorem 9.9.1(b),
parenthetical definition.
Catalogue: qt-def-dissipative-flow. -/
def IsDissipativeFlow (φ : ℝ → X → X) (μ : Measure X) : Prop :=
  ∃ A : ℕ → Set X, (∀ n, IsEventuallyNonreturning φ μ (A n)) ∧ μ (⋃ n, A n)ᶜ = 0

/-- A Hopf decomposition `X = D ∪ R` of the flow `φ` on `(X, μ)`. The dissipative part `D` is the
essential union of the sets that eventually do not return: it is a countable union of such sets,
and up to a null set it contains every such set. The recurrent part is `R = X \ D`.
See more: Thurston, The Geometry and Topology of Three-Manifolds, p. 279, prose (unnumbered).
Catalogue: qt-def-hopf-decomposition. -/
structure HopfDecomposition (φ : ℝ → X → X) (μ : Measure X) where
  /-- The dissipative part `D`. -/
  dissipativePart : Set X
  /-- `D` is a countable union of sets that eventually do not return. -/
  exists_eq_iUnion : ∃ A : ℕ → Set X,
    (∀ n, IsEventuallyNonreturning φ μ (A n)) ∧ dissipativePart = ⋃ n, A n
  /-- Every set that eventually does not return lies in `D` up to a null set. -/
  ae_subset : ∀ A : Set X, IsEventuallyNonreturning φ μ A → A ≤ᵐ[μ] dissipativePart

/-- The recurrent part `R = X \ D` of a Hopf decomposition.
See more: Thurston, The Geometry and Topology of Three-Manifolds, p. 279, prose (unnumbered).
Catalogue: qt-def-hopf-decomposition. -/
def HopfDecomposition.recurrentPart {φ : ℝ → X → X} {μ : Measure X}
    (D : HopfDecomposition φ μ) : Set X :=
  D.dissipativePartᶜ

end MeasureTheory

namespace MulAction

variable (G : Type*) {α : Type*} [Group G] [MulAction G α] [TopologicalSpace α]

/-- `K` is a *minimal set* of the action of `G`: `K` is nonempty, closed and `G`-invariant, and
`K` contains no smaller nonempty closed `G`-invariant set.
See more: Thurston, The Geometry and Topology of Three-Manifolds, p. 172, unnumbered.
Catalogue: qt-def-minimal-set. -/
@[to_additive
/-- `K` is a *minimal set* of the additive action of `G` (for `G = ℝ`, of a flow): `K` is
nonempty, closed and `G`-invariant, and contains no smaller nonempty closed invariant set.
See more: Thurston, The Geometry and Topology of Three-Manifolds, p. 172, unnumbered.
Catalogue: qt-def-minimal-set. -/]
def IsMinimalSet (K : Set α) : Prop :=
  K.Nonempty ∧ IsClosed K ∧ (∀ g : G, g • K ⊆ K) ∧
    ∀ L ⊆ K, L.Nonempty → IsClosed L → (∀ g : G, g • L ⊆ L) → L = K

end MulAction
