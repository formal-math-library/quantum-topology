import Canon.AlgebraicTopology.TQFT.Defect.Bordism
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Topology.Order.UpperLowerSetTopology

universe u v

namespace CategoryTheory

open MonoidalCategory

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞]

/-- `μ : X ⊗ Y ⟶ 𝟙` exhibits `Y` as a weak left dual `∨X` of `X`: for every `Y'`,
`f ↦ (X ◁ f) ≫ μ` is a bijection `(Y' ⟶ Y) ≃ (X ⊗ Y' ⟶ 𝟙)` (Lurie: a homotopy equivalence
of mapping spaces; in a 1-category, a bijection of hom-sets).
This is the 1-categorical case: it agrees with Remark 5.2.5.6 exactly for `C = N(𝒞)`, whose
mapping spaces are discrete. Not claimed: the ∞-categorical notion (Mathlib has no monoidal
∞-categories).
See more: Lurie, Higher Algebra, Remark 5.2.5.6.
Catalogue: qt-def-dual-object-weak-left-handed-version. -/
def IsWeakLeftDual {X Y : 𝒞} (μ : X ⊗ Y ⟶ 𝟙_ 𝒞) : Prop :=
  ∀ Y' : 𝒞, Function.Bijective fun f : Y' ⟶ Y => X ◁ f ≫ μ

/-- `μ : X ⊗ Y ⟶ 𝟙` exhibits `X` as a weak right dual `Y∨` of `Y`: for every `X'`,
`f ↦ (f ▷ Y) ≫ μ` is a bijection `(X' ⟶ X) ≃ (X' ⊗ Y ⟶ 𝟙)` (Lurie: a homotopy equivalence
of mapping spaces; in a 1-category, a bijection of hom-sets). This is the 1-categorical case: it
agrees with Remark 5.2.5.6 exactly for `C = N(𝒞)`, whose mapping spaces are discrete. Not claimed:
the ∞-categorical notion (Mathlib has no monoidal ∞-categories).
See more: Lurie, Higher Algebra, Remark 5.2.5.6.
Catalogue: qt-def-dual-object-weak-right-handed-version. -/
def IsWeakRightDual {X Y : 𝒞} (μ : X ⊗ Y ⟶ 𝟙_ 𝒞) : Prop :=
  ∀ X' : 𝒞, Function.Bijective fun f : X' ⟶ X => f ▷ Y ≫ μ

end CategoryTheory

section Manifolds

open Set Topology Manifold
open scoped Manifold ContDiff

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)
local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

/-- A stratification of `X` by a poset `A`: a partition of `X` into subsets `X_α`, `α ∈ A`,
given by the index `index x` of the part containing each point. The index is continuous when the
open sets of `A` are its upper sets. Strata may be empty.
See more: Lurie, Higher Algebra, §A (introduction), unnumbered, prose, and Definition A.5.1.
Catalogue: qt-def-stratification. -/
structure PosetStratification (A : Type u) [PartialOrder A] (X : Type v) [TopologicalSpace X] where
  /-- The index of the stratum containing each point. -/
  index : X → A
  /-- It is continuous for the upper set topology of `A`. -/
  continuous_index : Continuous (Topology.WithUpperSet.toUpperSet ∘ index)

namespace PosetStratification

variable {A : Type u} [PartialOrder A] {X : Type v} [TopologicalSpace X]

/-- The stratum `X_α = {x | index x = α}`.
See more: Lurie, Higher Algebra, §A (introduction), unnumbered, prose.
Catalogue: qt-def-stratification. -/
def stratum (s : PosetStratification A X) (α : A) : Set X := s.index ⁻¹' {α}

end PosetStratification

/-- `S ⊆ M` is diffeomorphic to the open unit ball of `ℝᵏ`: `S` is open and, as an open
submanifold, `C^∞`-diffeomorphic to the ball `{v | ‖v‖ < 1}` (for `k = 0`, a point).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §4.3.2, unnumbered, prose.
Catalogue: qt-def-fine-stratification-of-a-bordism. -/
def Manifold.IsDiffeomorphicToOpenBall {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
    (k : ℕ) (S : Set M) : Prop :=
  ∃ U : TopologicalSpace.Opens M, (U : Set M) = S ∧
    Nonempty (Diffeomorph (𝓡 k) I (⟨Metric.ball (0 : 𝔼 k) 1, Metric.isOpen_ball⟩ :
      TopologicalSpace.Opens (𝔼 k)) U ∞)

/-- A defect (refinement) `(W ⊂ M)` of an `n`-manifold `M`: a properly embedded smooth
`d`-submanifold, i.e. a smooth `d`-manifold `W` with a smooth embedding into `M` whose image is
closed. `W` may be empty; `d = n` gives unions of components. The embedding is then a proper
map, and conversely a smooth embedding that is a proper map has closed image. `M` is smooth and
Hausdorff; that it is paracompact is not asked here, but left to the users. This is the parametrised
datum only: the print's stratified space (strata: the components of `W` and of `M ∖ W`) is not built
here; embeddings with the same image give the same printed defect.
The source's defect is the stratified space (W ⊂ M), strata the components of W and of M ∖ W;
this structure keeps only the pair (W, emb) and builds no stratification. Defects with equal image
have diffeomorphic W.
See more: Ayala–Francis, A factorization homology primer, Example 8.6, unnumbered.
Catalogue: qt-def-defect. -/
structure Manifold.Defect (n d : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (𝔼 n) M] [IsManifold (𝓡 n) ∞ M] where
  /-- The submanifold, abstractly. -/
  W : Type u
  [topologicalSpace : TopologicalSpace W]
  [chartedSpace : ChartedSpace (𝔼 d) W]
  [isManifold : IsManifold (𝓡 d) ∞ W]
  /-- The inclusion `W ⊂ M`. -/
  emb : W → M
  isSmoothEmbedding : IsSmoothEmbedding (𝓡 d) (𝓡 n) ∞ emb
  /-- Properness: the submanifold is closed in `M`. -/
  isClosed_range : IsClosed (range emb)

attribute [instance] Manifold.Defect.topologicalSpace Manifold.Defect.chartedSpace
  Manifold.Defect.isManifold

/-- The equal-time surface `S × {t}` of the spacetime `S × ℝ`.
See more: Alekseev–Grosse–Schomerus, Combinatorial quantization of the Hamiltonian Chern–Simons
theory I, §2.2, prose.
Catalogue: qt-def-horizontal-wilson-line. -/
def ChernSimons.equalTimeSurface (S : Type u) (t : ℝ) : Set (S × ℝ) := {p | p.2 = t}

/-- A Wilson line `W_I(Γ)` is horizontal: its contour `Γ = γ(C)` in `S × ℝ` lies in one
equal-time surface `S × {t}` (so `W_I(Γ)` depends only on the gauge field on that surface).
See more: Alekseev–Grosse–Schomerus, Combinatorial quantization of the Hamiltonian Chern–Simons
theory I, §2.2, prose.
Catalogue: qt-def-horizontal-wilson-line. -/
def ChernSimons.IsHorizontalContour {C : Type u} {S : Type v} (γ : C → S × ℝ) : Prop :=
  ∃ t : ℝ, range γ ⊆ ChernSimons.equalTimeSurface S t

end Manifolds
