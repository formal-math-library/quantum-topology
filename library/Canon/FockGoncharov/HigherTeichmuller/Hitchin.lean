/-
Hitchin representations, reductive representations and the conjugacy classes of homomorphisms.
-/
import Canon.FockGoncharov.HigherTeichmuller.PrincipalHom
import Canon.Surface.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Category.TopCat.Basic

/-!
# The Hitchin component

Homomorphisms from a group `Γ` to `PGL_m(ℝ)` carry the topology of pointwise convergence, which
is that of `G^n` when `Γ` has `n` generators.  A Fuchsian homomorphism is one that is injective
with discrete image.  For the group of a closed surface the classes of the Fuchsian homomorphisms,
composed with the principal homomorphism, single out the Hitchin component among the classes of the
completely reducible homomorphisms.

## Main definitions

* `FockGoncharov.RealPGL m`: the topological group `PGL_m(ℝ)`.
* `FockGoncharov.IsDiscreteFaithful ρ`: `ρ` is injective with discrete image.
* `FockGoncharov.IsAdReductive ρ`: the adjoint action of `ρ` on `sl_m(ℝ)` is completely reducible.
* `FockGoncharov.ConjClassSpace P`: the homomorphisms with the property `P`, up to conjugation,
  a topological space.
* `FockGoncharov.hitchinComponent x₀ m`: the Hitchin component of a closed surface, a set of classes
  of homomorphisms to `PGL_m(ℝ)`.
* `FockGoncharov.IsHitchinRep ρ`: `ρ` is a Hitchin representation.
-/

open scoped MatrixGroups

namespace FockGoncharov

/-- The topological group **`PGL_m(ℝ)`**: the quotient of `GL_m(ℝ)` by its centre, the non-zero
scalar matrices, with the quotient topology.  As a group it is Mathlib's `PGL(m, ℝ)`:
`FockGoncharov.exists_mulEquiv_projGenLinGroup`.  Its elements are the real points of `PGL_m`, the
points of `PGL_m(ℂ)` that complex conjugation fixes: `FockGoncharov.existsUnique_complexify_eq_iff`.

See more: fock-goncharov-moduli-local-systems p.23
Convention: it is the group of real points of the adjoint group, which for even m has two components, and not only the identity component. -/
abbrev RealPGL (m : ℕ) : Type :=
  GL (Fin m) ℝ ⧸ Subgroup.center (GL (Fin m) ℝ)

/-- A homomorphism to a topological group is **discrete and faithful** when it is injective and
its image is a discrete subgroup. The group of a closed surface of genus `g ≥ 2` has such a
homomorphism to `PSL₂(ℝ)` (`FurtherTheory.exists_isDiscreteFaithful_of_surface`).

See more: fock-goncharov-moduli-local-systems p.20 -/
def IsDiscreteFaithful {Γ G : Type*} [Group Γ] [Group G] [TopologicalSpace G] (ρ : Γ →* G) :
    Prop :=
  Function.Injective ρ ∧ DiscreteTopology ρ.range

variable {Γ : Type*} [Group Γ] {m : ℕ}

/-- The **principal image** of a homomorphism `ρ₀` to `PGL₂(ℝ)`: the homomorphism to `PGL_m(ℝ)`
that is its composite with the principal embedding `PGL₂(ℝ) → PGL_m(ℝ)`.  For the inclusion of a
subgroup `Γ` it is the restriction of the principal embedding to `Γ`; its class up to conjugation
is the image of a point of Teichmüller space when `ρ₀` is Fuchsian.  For a homomorphism to `PSL₂(ℝ)`
it is positive (`GarsideBaxter.HigherTeichmuller.isPositiveRep_fuchsianLift`).  The choice of the
principal embedding does not matter: the composites with another homomorphism `PGL₂(ℝ) → PGL_m(ℝ)`
are the principal images, up to one conjugation, exactly when it takes a unipotent matrix `≠ 1` to a
unipotent matrix with one Jordan block (`FockGoncharov.exists_conj_fuchsianLift_iff`).

See more: fock-goncharov-moduli-local-systems p.23
See more: fock-goncharov-moduli-local-systems p.113
Convention: G is PGL_m(ℝ) with real coefficients, and Γ → PGL₂(ℝ) is any homomorphism, the source's being the inclusion of a discrete subgroup. -/
noncomputable def fuchsianLift (m : ℕ) (ρ₀ : Γ →* RealPGL 2) : Γ →* RealPGL m :=
  (principalPGL m : PGL(2, ℝ) →* PGL(m, ℝ)).comp ρ₀

/-- The **inclusion of `PSL₂(ℝ)` in `PGL₂(ℝ)`**, through which a hyperbolic structure gives a
homomorphism to `PGL₂(ℝ)`. It is injective and continuous
(`GarsideBaxter.HigherTeichmuller.pslToPGL_continuous_injective`), and its image consists of the
classes of the matrices with positive determinant
(`GarsideBaxter.HigherTeichmuller.mem_range_pslToPGL_iff`).

See more: fock-goncharov-moduli-local-systems p.23 -/
noncomputable def pslToPGL : PSL(2, ℝ) →* RealPGL 2 :=
  Matrix.ProjectiveSpecialLinearGroup.toPGL

/-- The trace-zero matrices, the Lie algebra `sl_m(ℝ)` as a real vector space. -/
def traceZero (m : ℕ) : Submodule ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin m) ℝ ℝ)

/-- The subspace `W` of matrices is stable under the adjoint action of the image of `ρ`: for
every lift `A` of an element of the image it contains `A X A⁻¹` with `X`. -/
def IsAdStable (ρ : Γ →* RealPGL m) (W : Submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) : Prop :=
  ∀ (γ : Γ) (A : GL (Fin m) ℝ), (A : RealPGL m) = ρ γ → ∀ X ∈ W,
    (A : Matrix (Fin m) (Fin m) ℝ) * X * (A⁻¹ : GL (Fin m) ℝ) ∈ W

/-- A homomorphism `ρ : Γ → PGL_m(ℝ)` is **reductive** when the representation `Ad ∘ ρ` on
`sl_m(ℝ)` is completely reducible: every subspace of `sl_m(ℝ)` stable under it has a stable
complement in `sl_m(ℝ)`.  Equivalently, `sl_m(ℝ)` is a direct sum of irreducible representations:
`FockGoncharov.isAdReductive_iff_exists_supIndep`.  In Mathlib's terms this representation is
semisimple (`Checks.AdReductive.isAdReductive_iff`).

See more: fock-goncharov-moduli-local-systems p.23
Convention: complete reducibility is taken as stable complements of stable subspaces, which is the same for a finite-dimensional representation; m and Γ are arbitrary. -/
def IsAdReductive (ρ : Γ →* RealPGL m) : Prop :=
  ∀ W ≤ traceZero m, IsAdStable ρ W →
    ∃ W', IsAdStable ρ W' ∧ Disjoint W W' ∧ W ⊔ W' = traceZero m

variable {G : Type*} [Group G]

/-- The homomorphisms `Γ → G` with the property `P`, as functions, topologised as a subspace of
the product `Γ → G`. -/
abbrev RepSubspace (P : (Γ →* G) → Prop) : Type _ :=
  {f : Γ → G // ∃ ρ : Γ →* G, P ρ ∧ ⇑ρ = f}

/-- Two homomorphisms are equivalent when one is carried to the other by conjugation by an element
of the target group. -/
def conjSetoid (P : (Γ →* G) → Prop) : Setoid (RepSubspace P) where
  r f f' := ∃ g : G, ∀ γ, f'.1 γ = g * f.1 γ * g⁻¹
  iseqv := by
    refine ⟨fun f => ⟨1, fun γ => by simp⟩, ?_, ?_⟩
    · rintro f f' ⟨g, hg⟩
      exact ⟨g⁻¹, fun γ => by simp [hg γ, mul_assoc]⟩
    · rintro f f' f'' ⟨g, hg⟩ ⟨g', hg'⟩
      exact ⟨g' * g, fun γ => by simp [hg' γ, hg γ, mul_assoc]⟩

/-- The **space of conjugacy classes** of the homomorphisms `Γ → G` that have the property `P`,
as a topological space: the quotient by conjugation in `G` of the space of these homomorphisms
with pointwise convergence, with the quotient topology.  With `P` the reductive homomorphisms to
`PGL_m(ℝ)` it is the space in which the Hitchin component lies.  For generators `s i` of `Γ` it is
the space of the tuples `(ρ (s i))` up to simultaneous conjugation
(`FockGoncharov.exists_homeomorph_conjugateTuples`).

See more: fock-goncharov-moduli-local-systems p.23
Convention: the topology of homomorphisms is pointwise convergence on Γ, that of G^n for n generators; G is any group with a topology, and P is a parameter. -/
def ConjClassSpace [TopologicalSpace G] (P : (Γ →* G) → Prop) : TopCat :=
  TopCat.of (Quotient (conjSetoid P))

/-- The **topology** of the space of conjugacy classes: the quotient topology of pointwise
convergence of homomorphisms. For generators `s i` of `Γ` it is the only topology for which the map
from the space of the tuples `(ρ (s i))` is a quotient map
(`FockGoncharov.exists_isQuotientMap_iff_eq_instTopologicalSpaceConjClassSpace`).

See more: fock-goncharov-moduli-local-systems p.23
Convention: a set of classes is open exactly when the homomorphisms in it form an open set for pointwise convergence; G is a topological space and a group, with no compatibility asked. -/
instance instTopologicalSpaceConjClassSpace [TopologicalSpace G] (P : (Γ →* G) → Prop) :
    TopologicalSpace (ConjClassSpace P) :=
  (ConjClassSpace P).str

/-- The **conjugacy class** of a homomorphism with the property `P`, as a point of the space of
conjugacy classes.  For generators `s i` of `Γ` it is the class of the tuple `(ρ (s i))` up to
simultaneous conjugation (`FockGoncharov.exists_homeomorph_conjugateTuples`).

See more: fock-goncharov-moduli-local-systems p.23
Convention: conjugation is by all elements of the target group. -/
def conjClass [TopologicalSpace G] {P : (Γ →* G) → Prop} (ρ : Γ →* G) (h : P ρ) : ConjClassSpace P :=
  Quotient.mk (conjSetoid P) ⟨ρ, ρ, h, rfl⟩

section Surface

variable {S : Type*} [TopologicalSpace S]

/-- The **Hitchin component** of a closed connected orientable surface `S` of genus at least two:
in the space of the homomorphisms `π₁(S) → PGL_m(ℝ)` up to conjugation by `PGL_m(ℝ)`, take the
subspace of the classes whose adjoint action on `sl_m(ℝ)` is completely reducible, and there the
connected component of classical Teichmüller space, whose points are the classes of the principal
images of the discrete and faithful homomorphisms to `PSL₂(ℝ)`.  For `m ≥ 2` all these points have
one and the same component, which is also their component among all classes
(`FurtherTheory.hitchinComponent_eq_connectedComponent`).

See more: fock-goncharov-moduli-local-systems p.23
See more: fock-goncharov-moduli-local-systems p.25
Convention: the components of all points of Teichmüller space are united, one for such a surface; empty by default for any other space S. -/
def hitchinComponent (x₀ : S) (m : ℕ) :
    Set (ConjClassSpace fun _ : FundamentalGroup S x₀ →* RealPGL m => True) :=
  {c | (∃ g, 2 ≤ g ∧ Surface.IsOfType S g 0 0) ∧
    ∃ ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ), IsDiscreteFaithful ρ₀ ∧
      c ∈ connectedComponentIn {c | ∃ ρ, IsAdReductive ρ ∧ conjClass ρ trivial = c}
        (conjClass (fuchsianLift m (pslToPGL.comp ρ₀)) trivial)}

/-- A homomorphism `ρ : π₁(S) → PGL_m(ℝ)` is a **Hitchin representation** of the closed surface `S`
when its class up to conjugation by `PGL_m(ℝ)` lies in the Hitchin component.  That is, for any
discrete and faithful homomorphism to `PSL₂(ℝ)`, a conjugate of `ρ` lies in the connected component
of its principal image among all homomorphisms, with pointwise convergence
(`FurtherTheory.isHitchinRep_iff_exists_conj_mem`, for `m ≥ 2`).

See more: fock-goncharov-moduli-local-systems p.24
See more: fock-goncharov-moduli-local-systems p.23
Convention: false by default for a space S that is no closed connected orientable surface of genus at least 2. -/
def IsHitchinRep {x₀ : S} (ρ : FundamentalGroup S x₀ →* RealPGL m) : Prop :=
  conjClass ρ trivial ∈ hitchinComponent x₀ m

end Surface

end FockGoncharov
