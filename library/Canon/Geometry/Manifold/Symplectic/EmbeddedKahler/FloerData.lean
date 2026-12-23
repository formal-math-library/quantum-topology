/-
Lagrangian Floer cohomology in Kähler submanifolds of a Hermitian vector space.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Floer
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Lagrangian Floer cohomology

For two compact graded Lagrangian submanifolds of a closed complex submanifold of a Hermitian vector
space, the second is moved by a Hamiltonian isotopy until it is transverse to the first, and a
regular path of almost complex structures is taken.  The cochain complex is spanned by the
intersection points, in their Maslov degrees, and the differential of `y` is the sum of the `x`
weighted by the number of rigid strips that tend to `x` at `-∞` and to `y` at `+∞`.

## Main definitions

* `EmbeddedKahler.FloerData`: the auxiliary data.
* `EmbeddedKahler.FloerData.differential`, `EmbeddedKahler.FloerData.cohomology`.
-/

open Set HeegaardFloer Manifold
open scoped ContDiff

noncomputable section

namespace EmbeddedKahler

/-- The cohomology in degree `k` of the endomorphism `D` of a module with the pieces `C i`: the
elements of `C k` killed by `D` modulo those that are images from `C (k - 1)`. -/
def gradedCohomology {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
    (D : V →ₗ[R] V) (C : ℤ → Submodule R V) (k : ℤ) : Type _ :=
  ↥(C k ⊓ LinearMap.ker D) ⧸ ((C (k - 1)).map D).comap (C k ⊓ LinearMap.ker D).subtype
deriving AddCommGroup, Module R

/-- Auxiliary data for the Floer cohomology of the closed graded Lagrangian submanifolds `(L₀, θ₀)`,
`(L₁, θ₁)` of the closed complex submanifold `Y` with the nowhere vanishing volume forms `η`: a
manifold structure on `Y`, which makes it a Stein manifold with exact Kähler form; a compactly
supported Hamiltonian isotopy carrying `L₁` to a submanifold transverse to `L₀`, with the grading
`θ` continued along it; and a regular path of almost complex structures. In the fibres of the
adjoint quotient two Lagrangian submanifolds of the source's kind have such data, and all data give
the same cohomology up to a shift of the degrees
(`EmbeddedKahler.FloerData.exists_of_finite_homology`).

See more: seidel-smith-link-invariant-symplectic p.30 ; seidel-smith-link-invariant-symplectic p.46
Convention: wider: exactness and gradings stand in for `H¹(L) = 0`, `η` for `c₁ = 0`, mod two no spin structures needed; the Lagrangians need not be connected; independence of the data is not built in. -/
structure FloerData {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
    (Y : Set E) (η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ) (L₀ : Set E) (θ₀ : E → ℝ) (L₁ : Set E)
    (θ₁ : E → ℝ) where
  /-- The manifold. -/
  M : Type
  [topology : TopologicalSpace M]
  [chartedSpace : ChartedSpace (Fin d → ℂ) M]
  [isManifold : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
  [finiteDimensional : FiniteDimensional ℂ E]
  /-- Its inclusion. -/
  ι : M → E
  isKahlerEmbedding : IsKahlerEmbedding (d := d) ι
  range_eq : range ι = Y
  isVolumeFormOn : IsVolumeFormOn Y η
  isGradedLagrangian_fst : IsGradedLagrangian Y η L₀ θ₀
  isGradedLagrangian_snd : IsGradedLagrangian Y η L₁ θ₁
  isCompact_fst : IsCompact L₀
  isCompact_snd : IsCompact L₁
  /-- The Hamiltonian of the perturbation. -/
  hamiltonian : ℝ → E → ℝ
  /-- Its flow. -/
  flow : ℝ → E → E
  isHamiltonianFlow : IsHamiltonianFlow Y hamiltonian flow
  /-- The grading carried along the isotopy. -/
  grading : E → ℝ → ℝ
  continuousOn_grading : ContinuousOn (Function.uncurry grading) (L₁ ×ˢ Icc 0 1)
  grading_zero : ∀ y ∈ L₁, grading y 0 = θ₁ y
  hasSquaredPhase : ∀ y ∈ L₁, ∀ s ∈ Icc (0 : ℝ) 1,
    HasSquaredPhase (η (flow s y)) (tangent (flow s '' L₁) (flow s y))
      (Circle.exp (2 * Real.pi * grading y s))
  /-- The path of almost complex structures. -/
  J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M
  isRegularPath : IsRegularPath ι J L₀ (flow 1 '' L₁)

namespace FloerData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
  {Y : Set E} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {L₀ L₁ : Set E} {θ₀ θ₁ : E → ℝ}
  (D : FloerData Y η L₀ θ₀ L₁ θ₁)

instance instTopologicalSpace : TopologicalSpace D.M := D.topology

instance instChartedSpace : ChartedSpace (Fin d → ℂ) D.M := D.chartedSpace

instance instIsManifold : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ D.M := D.isManifold

/-- The first Lagrangian submanifold, as a set of points of the manifold. -/
abbrev firstSet : Set D.M := D.ι ⁻¹' L₀

/-- The second Lagrangian submanifold after the isotopy, as a set of points of the manifold. -/
abbrev secondSet : Set D.M := D.ι ⁻¹' (D.flow 1 '' L₁)

/-- The generators of the Floer complex: the intersection points of the first submanifold with
the second moved by the isotopy. They are finite in number:
`FurtherNotions.KahlerFloer.finite_generator`.

See more: seidel-smith-link-invariant-symplectic p.30 -/
abbrev Generator : Type := ↥(D.firstSet ∩ D.secondSet)

/-- A generator has the Maslov degree `k` of the two graded tangent spaces at it. Each generator has
exactly one degree, and the differences of the degrees are the indices of the strips:
`FurtherNotions.KahlerFloer.exists_degree`. Adding an integer to the grading of the second submanifold
adds it to the degrees (`SeidelSmith.hasDegree_shiftSecond`).

See more: seidel-smith-link-invariant-symplectic p.46 -/
def HasDegree (x : D.Generator) (k : ℤ) : Prop :=
  ∃ y ∈ L₁, D.flow 1 y = D.ι x ∧
    HasMaslovDegree Y (D.ι x) (tangent L₀ (D.ι x)) (θ₀ (D.ι x))
      (tangent (D.flow 1 '' L₁) (D.ι x)) (D.grading y 1) k

/-- The Floer differential modulo two: a generator `y` goes to the sum of the generators `x`
weighted by the number of rigid strips from `x` at `-∞` to `y` at `+∞`.  There are finitely many of
both (`FurtherNotions.KahlerFloer.finite_generator`, `FurtherNotions.KahlerFloer.finite_rigidStrips`), the
degree goes up by one (`FurtherNotions.KahlerFloer.map_differential_le`), and the square is zero
(`FurtherNotions.KahlerFloer.differential_comp_self`).  The differential with signs, which has
coefficients in any commutative ring, is this one over the integers modulo two, for every coherent
system of orientations (`FurtherNotions.KahlerFloer.differentialOver_zmod_two`).

See more: seidel-smith-link-invariant-symplectic p.30
Convention: the coefficients are the integers mod two, so there are no signs; the sums and counts are finite, as the submanifolds are compact. -/
def differential : (D.Generator →₀ ZMod 2) →ₗ[ZMod 2] (D.Generator →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun y => ∑ᶠ x : D.Generator,
    Finsupp.single x ((rigidStrips D.J D.firstSet D.secondSet x.1 y.1).ncard : ZMod 2)

/-- The Floer cohomology in degree `k` with coefficients in the field with two elements. The
differential squares to zero: `FurtherNotions.KahlerFloer.differential_comp_self`. In the members of a
tame family of fibres it is the same for all data of pairs that are joined through graded Lagrangian
submanifolds: `FurtherTheory.SymplecticKhovanov.nonempty_cohomology_equiv_of_areJoined`. Two closed
connected Lagrangian submanifolds of a fibre with finite first homology have such data, and all of
these give one cohomology, up to a shift of the degrees:
`EmbeddedKahler.FloerData.exists_of_finite_homology`.

See more: seidel-smith-link-invariant-symplectic p.30
Convention: the coefficients are the field with two elements, `cohomologyOver` gives the other rings; the quotient is by the boundaries that are cocycles: all of them, as the differential squares to zero. -/
def cohomology (k : ℤ) : Type :=
  gradedCohomology D.differential (fun i => Finsupp.supported _ _ {x | D.HasDegree x i}) k
deriving AddCommGroup, Module (ZMod 2)

end FloerData

end EmbeddedKahler
