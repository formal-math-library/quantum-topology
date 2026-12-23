import Canon.AlgebraicTopology.TQFT.Extended.Duals
import Canon.AlgebraicTopology.HomotopyColimit.Borel
import Canon.AlgebraicTopology.Operad.Augmentation
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Topology.VectorBundle.Constructions
/-!
# Vector bundles and hemispheres for the cobordism hypothesis

Real vector bundles of a given rank, structures on manifolds that map to such a bundle, its sphere
bundle with the hemispheres and the equator, nondegenerate units, and grouplike `E∞`-spaces.
-/

open Bundle CategoryTheory
open scoped Manifold ContDiff

universe w v u

namespace Bundle

/-- A family of real vector spaces `V : X → Type*` has rank `n`: every fibre `V x` is
finite-dimensional of dimension `n`.  This is the part of the definition of a rank-`n` vector
bundle which speaks of the fibres alone; the whole definition is `Bundle.IsRankVectorBundle`.
See more: Lurie, On the classification of topological field theories, Notation 2.4.16.

Catalogue: qt-def-x-structure-on-a-manifold-tangential-structure. -/
class HasRank {X : Type*} (n : ℕ) (V : X → Type*) [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℝ (V x)] : Prop where
  /-- Every fibre is finite-dimensional. -/
  finiteDimensional : ∀ x, FiniteDimensional ℝ (V x)
  /-- Every fibre has dimension `n`. -/
  finrank_eq : ∀ x, Module.finrank ℝ (V x) = n

/-- The trivial bundle `X × ℝⁿ` has rank `n`.
See more: Lurie, On the classification of topological field theories, Notation 2.4.16.

Catalogue: qt-def-x-structure-on-a-manifold-tangential-structure. -/
instance HasRank.trivial (X : Type*) (n : ℕ) :
    HasRank n (Trivial X (EuclideanSpace ℝ (Fin n))) where
  finiteDimensional _ := inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  finrank_eq _ := finrank_euclideanSpace_fin

/-- The family `V` of real vector spaces over `X`, with the given topology on its total space,
is a **real vector bundle of rank `n`**: every fibre has dimension `n`, and every point of `X`
has an open neighbourhood over which the total space is homeomorphic to the product with `ℝⁿ`,
by a homeomorphism which preserves the base point and is linear on each fibre. -/
class IsRankVectorBundle {X : Type*} [TopologicalSpace X] (n : ℕ) (V : X → Type*)
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) V)] : Prop extends HasRank n V where
  /-- Local triviality: every point lies in the base set of a fibrewise linear trivialization. -/
  exists_trivialization : ∀ x : X, ∃ e : Trivialization (EuclideanSpace ℝ (Fin n))
    (TotalSpace.proj : TotalSpace (EuclideanSpace ℝ (Fin n)) V → X),
      x ∈ e.baseSet ∧ e.IsLinear ℝ

/-- The trivial bundle `X × ℝⁿ` is a real vector bundle of rank `n`. -/
instance IsRankVectorBundle.trivial (X : Type*) [TopologicalSpace X] (n : ℕ) :
    IsRankVectorBundle n (Trivial X (EuclideanSpace ℝ (Fin n))) where
  exists_trivialization _ :=
    ⟨Bundle.Trivial.trivialization X (EuclideanSpace ℝ (Fin n)), Set.mem_univ _, inferInstance⟩

end Bundle

namespace Manifold

variable {X : Type*} [TopologicalSpace X] (n : ℕ) (V : X → Type*) [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) V)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

local notation "ℝᵏ" => EuclideanSpace ℝ (Fin (n - Module.finrank ℝ E))

/-- An `(X, ζ)`-structure on a smooth manifold `M` of dimension `m = dim E` (with corners), for
`ζ` a rank-`n` real vector bundle on `X`: a continuous map `f : M → X` with an isomorphism of
vector bundles `TM ⊕ ℝ^{n-m} ≃ f^*ζ`, i.e. fibrewise linear isomorphisms whose total-space
maps are mutually inverse homeomorphisms. For `m > n` and `M ≠ ∅` there is none.
`ζ` is given by its fibres `V` and the topology of its total space, and is required to be a
vector bundle by `Bundle.IsRankVectorBundle n V`: fibres of dimension `n`, local triviality.
See more: Lurie, On the classification of topological field theories, Notation 2.4.16.
See more: Lurie, On the classification of topological field theories, Notation 2.4.16.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, p. 83, prose.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.2.4, unnumbered.
Catalogue: qt-def-x-structure-on-a-manifold-tangential-structure. -/
structure XStructure [Bundle.IsRankVectorBundle n V] where
  /-- The map `f : M → X`. -/
  toFun : C(M, X)
  /-- The fibre `T_m M ⊕ ℝ^{n-m} ≃ ζ_{f(m)}` of the bundle isomorphism. -/
  fiberEquiv : ∀ m : M, (TangentSpace I m × ℝᵏ) ≃ₗ[ℝ] V (toFun m)
  continuous_toFun_total : Continuous fun p : TotalSpace (E × ℝᵏ)
      ((TangentSpace I : M → Type _) ×ᵇ Trivial M ℝᵏ) =>
    (⟨p.proj, fiberEquiv p.proj p.2⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin n)) (⇑toFun *ᵖ V))
  continuous_invFun_total : Continuous fun q : TotalSpace (EuclideanSpace ℝ (Fin n))
      (⇑toFun *ᵖ V) =>
    (⟨q.proj, (fiberEquiv q.proj).symm q.2⟩ :
      TotalSpace (E × ℝᵏ) ((TangentSpace I : M → Type _) ×ᵇ Trivial M ℝᵏ))

end Manifold

namespace Bundle

variable {X : Type*} [TopologicalSpace X] (n : ℕ) (V : X → Type*)
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) V)]

/-- The unit sphere bundle `X₀ = {(x, v) : v ∈ ζₓ, |v| = 1}`, a subspace of the total space.
Regime not carried: ζ a rank-n vector bundle. V is any family of real inner product spaces;
n only labels the total space.
See more: Lurie, On the classification of topological field theories, §3.1, unnumbered.
See more: Lurie, On the classification of topological field theories, §3.1, unnumbered.
Catalogue: qt-con-orthonormal-frame-bundle-and-unit-sphere-bundle-of-an-inner. -/
def unitSphereBundle : Set (TotalSpace (EuclideanSpace ℝ (Fin n)) V) :=
  {p | ‖p.2‖ = 1}

/-- The fibre `ζ₀(x, v) = v^⊥ ⊆ ζₓ` of the induced bundle `ζ₀` on `X₀`;
its rank `n - 1` is proved under `HasRank` (the instance below).
Regime not carried: ζ a rank-n vector bundle, n ≥ 2.
V is any family of real inner product spaces, n : ℕ arbitrary;
n − 1 truncated. Not claimed: local triviality of ζ₀.
See more: Lurie, On the classification of topological field theories, §3.1, unnumbered.
See more: Lurie, On the classification of topological field theories, §3.1, unnumbered.
Catalogue: qt-con-orthonormal-frame-bundle-and-unit-sphere-bundle-of-an-inner. -/
noncomputable def sphereComplement (p : unitSphereBundle n V) : Submodule ℝ (V p.1.proj) :=
  (ℝ ∙ p.1.2)ᗮ

/-- The total space of `ζ₀`, topologised by its projection to `X₀` and its inclusion in `ζ`.
p. 52 defines no topology on ζ₀; the library's choice. The index `n - 1` is truncated.
See more: Lurie, On the classification of topological field theories, §3.1, unnumbered.
See more: Lurie, On the classification of topological field theories, §3.1, unnumbered.
Catalogue: qt-con-orthonormal-frame-bundle-and-unit-sphere-bundle-of-an-inner. -/
noncomputable instance : TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - 1)))
    fun p : unitSphereBundle n V => sphereComplement n V p) :=
  .induced TotalSpace.proj inferInstance ⊓ .induced (fun q => (⟨q.proj.1.proj, (q.2 : V _)⟩ :
    TotalSpace (EuclideanSpace ℝ (Fin n)) V)) inferInstance

/-- For `ζ` of rank `n`, `ζ₀ = v^⊥` has rank `n - 1` (for `n = 0` the sphere bundle is empty).
See more: Lurie, On the classification of topological field theories, §3.1, unnumbered.

Catalogue: qt-def-x-structure-on-a-manifold-tangential-structure. -/
instance HasRank.sphereComplement [HasRank n V] :
    HasRank (n - 1) fun p : unitSphereBundle n V => sphereComplement n V p where
  finiteDimensional p := by
    have := HasRank.finiteDimensional (n := n) (V := V) p.1.proj
    infer_instance
  finrank_eq p := by
    have := HasRank.finiteDimensional (n := n) (V := V) p.1.proj
    have hv : p.1.2 ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [show ‖p.1.2‖ = 1 from p.2]; exact one_ne_zero)
    have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ p.1.2)
    have hn := HasRank.finrank_eq (n := n) (V := V) p.1.proj
    have hc : Module.finrank ℝ (Bundle.sphereComplement n V p) =
        Module.finrank ℝ (ℝ ∙ p.1.2)ᗮ := rfl
    rw [finrank_span_singleton hv] at h
    omega

end Bundle

namespace InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The upper hemisphere `S_{v,+} = {w : |w| = 1, (v, w) ≥ 0}` of the unit sphere of `ζₓ`, the
source of `H₊(x, v)` under `Z₀`.
See more: Lurie, On the classification of topological field theories, §3.1, unnumbered
(between Notation 3.1.3 and Definition 3.1.5).
Catalogue: qt-con-the-functor-and-the-hemisphere-morphisms-h-x-h-x. -/
def upperHemisphere (v : E) : Set E :=
  {w | ‖w‖ = 1 ∧ 0 ≤ inner ℝ v w}

/-- The lower hemisphere `S_{v,-} = {w : |w| = 1, (v, w) ≤ 0}`, the source of `H₋(x, v)`.
See more: Lurie, On the classification of topological field theories, §3.1, unnumbered
(between Notation 3.1.3 and Definition 3.1.5).
Catalogue: qt-con-the-functor-and-the-hemisphere-morphisms-h-x-h-x. -/
def lowerHemisphere (v : E) : Set E :=
  {w | ‖w‖ = 1 ∧ inner ℝ v w ≤ 0}

/-- The equator `S_{v,0} = {w : |w| = 1, (v, w) = 0}`, along which the hemispheres meet.
See more: Lurie, On the classification of topological field theories, §3.1, unnumbered
(between Notation 3.1.3 and Definition 3.1.5).
Catalogue: qt-con-the-functor-and-the-hemisphere-morphisms-h-x-h-x. -/
def equator (v : E) : Set E :=
  {w | ‖w‖ = 1 ∧ inner ℝ v w = 0}

end InnerProductSpace

namespace CategoryTheory

/-- `η : 1 → H₊ ∘ H₋` (here `H₋ ≫ H₊`) in `h₂(Ω^{n-2} C)` is nondegenerate
(`n ≥ 2`): it is the unit of an adjunction in which `H₊` is right adjoint to `H₋`.
See more: Lurie, On the classification of topological field theories, Definition 3.1.5.
Catalogue: qt-def-nondegenerate-morphism-1-x-exhibiting-an-adjunction-cobordis. -/
def Bicategory.IsNondegenerateUnit {B : Type u} [Bicategory.{w, v} B] {a b : B} {hm : a ⟶ b}
    {hp : b ⟶ a} (η : 𝟙 a ⟶ hm ≫ hp) : Prop :=
  ∃ adj : Bicategory.Adjunction hm hp, adj.unit = η

open MonoidalCategory in
/-- For `n = 1`: `η : 1 → H₊ ⊗ H₋` in `hC` is nondegenerate if it is the coevaluation of
a duality between `H₊` and `H₋` (some `ε : H₋ ⊗ H₊ → 1` satisfies both zigzag
identities).
See more: Lurie, On the classification of topological field theories, Definition 3.1.5.
Catalogue: qt-def-nondegenerate-morphism-1-x-exhibiting-an-adjunction-cobordis. -/
def MonoidalCategory.IsNondegenerateCoevaluation {C : Type u} [Category.{v} C]
    [MonoidalCategory C] {hp hm : C} (η : 𝟙_ C ⟶ hp ⊗ hm) : Prop :=
  ∃ e : ExactPairing hp hm, @ExactPairing.coevaluation' C _ _ hp hm e = η

end CategoryTheory

namespace EInfinitySpace

variable {X : Type u} [TopologicalSpace X] (A : EInfinitySpace X)

/-- An `E∞`-space is grouplike if `π₀X` is a group: for every product `c ∈ C(2)` every `x`
has some `y` with `θ(c; x, y)` in the component of the unit `θ₀(∗)`.
See more: Lurie, On the classification of topological field theories, Example 2.4.15.
Catalogue: qt-def-grouplike-e-space. -/
def IsGrouplike : Prop :=
  ∀ (c : A.op.ops 2) (x : X), ∃ y : X,
    Joined (A.alg.act c ![x, y]) (A.alg.act default Fin.elim0)

/-- A symmetric monoidal ∞-groupoid (an `E∞`-space) is Picard if every object `x` is
invertible: some `y` has `x ⊗ y ≃ 1`, a path from `θ(c; x, y)` to `θ₀(∗)` for every
product `c ∈ C(2)`.
See more: Lurie, On the classification of topological field theories, Example 2.3.18.
See more: Lurie, On the classification of topological field theories, Example 2.3.18.
See more: Schommer-Pries, Invertible topological field theories, §1.1, p. 7, prose.
Catalogue: qt-def-picard-groupoid-2. -/
def IsPicard : Prop :=
  ∀ x : X, ∃ y : X, ∀ c : A.op.ops 2,
    Joined (A.alg.act c ![x, y]) (A.alg.act default Fin.elim0)

end EInfinitySpace
