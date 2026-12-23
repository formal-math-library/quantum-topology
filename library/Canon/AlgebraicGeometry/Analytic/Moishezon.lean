import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Canon.AlgebraicGeometry.Analytic.Comparison
import Canon.AlgebraicGeometry.AlgebraicSpace.Basic

open Set

namespace Manifold

section Etale

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
  (I : ModelWithCorners 𝕜 E H) (J : ModelWithCorners 𝕜 F H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- A map `φ : N → M` of manifolds is *étale at* `n ∈ N` if it is differentiable at `n` and its
differential `dφ : Tgt_n(N) → Tgt_{φ(n)}(M)` is an isomorphism (a continuous linear
equivalence whose underlying map is `mfderiv I J φ n`).
Original citation: Milne, Lectures on Étale Cohomology, §1.
See more: Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, Theorem 1.1.6.
Catalogue: nt-def-tale-map-of-differentiable-manifolds-at-a-point. -/
def IsEtaleAt (φ : N → M) (n : N) : Prop :=
  MDifferentiableAt I J φ n ∧
    ∃ e : TangentSpace I n ≃L[𝕜] TangentSpace J (φ n),
      (e : TangentSpace I n →L[𝕜] TangentSpace J (φ n)) = mfderiv I J φ n

end Etale

section Moishezon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

variable (E) in
/-- A function `f : M → ℂ` on a complex manifold modelled on `E` is *meromorphic*: every point
has an open neighbourhood `V` and functions `g`, `h` holomorphic on `V`, with `h` vanishing
identically on no nonempty open subset of `V`, such that `f = g / h` at the points of `V`
where `h ≠ 0`. The values of `f` elsewhere (a nowhere dense set) are not constrained.
Original citation: Milne, Lectures on Étale Cohomology, p. 57.
See more: Lebl, Tasty Bits of Several Complex Variables.
Catalogue: nt-def-moishezon-space. -/
def IsMeromorphic (f : M → ℂ) : Prop :=
  ∀ p : M, ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ ∃ g h : M → ℂ,
    MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) g V ∧ MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) h V ∧
      V ⊆ closure {x | x ∈ V ∧ h x ≠ 0} ∧ ∀ x ∈ V, h x ≠ 0 → f x = g x / h x

/-- A family `f : ι → M → ℂ` is *generically algebraically dependent* over `ℂ`: some nonzero
polynomial `P ∈ ℂ[X_i : i ∈ ι]` satisfies `P(f_i(x)) = 0` for all `x` in a dense open set. For
meromorphic functions this says `P(f) = 0` as a meromorphic function, whatever the junk values.
Original citation: Milne, Lectures on Étale Cohomology, p. 57.
See more: Lebl, Tasty Bits of Several Complex Variables.
Catalogue: nt-def-moishezon-space. -/
def IsGenericallyAlgDependent {ι : Type*} (f : ι → M → ℂ) : Prop :=
  ∃ P : MvPolynomial ι ℂ, P ≠ 0 ∧ ∃ U : Set M, IsOpen U ∧ Dense U ∧
    ∀ x ∈ U, MvPolynomial.eval (fun i ↦ f i x) P = 0

variable (E M) in
/-- A compact (Hausdorff) complex manifold `M` modelled on a finite-dimensional `E` is a
*Moishezon space* if it is connected (so that its meromorphic functions form a field) and that
field has transcendence degree `dim_ℂ M = finrank ℂ E` over `ℂ`: there are `dim M`
algebraically independent meromorphic functions, and any `dim M + 1` meromorphic functions
are algebraically dependent.
Original citation: Milne, Lectures on Étale Cohomology, p. 57.
See more: Lebl, Tasty Bits of Several Complex Variables.
Catalogue: nt-def-moishezon-space. -/
structure IsMoishezon [IsManifold 𝓘(ℂ, E) 1 M] [T2Space M] [FiniteDimensional ℂ E] : Prop where
  /-- `M` is compact. -/
  compactSpace : CompactSpace M
  /-- `M` is connected (irreducible), so its meromorphic functions form a field. -/
  connectedSpace : ConnectedSpace M
  /-- There are `dim M` algebraically independent meromorphic functions. -/
  exists_independent : ∃ f : Fin (Module.finrank ℂ E) → M → ℂ,
    (∀ i, IsMeromorphic E (f i)) ∧ ¬ IsGenericallyAlgDependent f
  /-- Any `dim M + 1` meromorphic functions are algebraically dependent. -/
  dependent : ∀ g : Fin (Module.finrank ℂ E + 1) → M → ℂ,
    (∀ i, IsMeromorphic E (g i)) → IsGenericallyAlgDependent g

end Moishezon

end Manifold
