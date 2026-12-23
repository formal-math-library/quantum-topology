/-
The Chern–Simons line of a connection on a closed oriented surface and its functoriality.
-/
import Canon.ChernSimons.Classical.SurfaceBundle
import Canon.FurtherNotions.ClassicalLine
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The Chern–Simons line: statements
-/

open FiniteGauge FurtherNotions.ClassicalLine
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)

/-- Let `A` be a connection on a principal bundle `Q` over a closed oriented surface, and `y` a
fundamental cycle of the surface. The classifying maps of `A` are nonempty and joined by paths, and
loops of them have phase one. The Chern–Simons line of `A` has dimension one; evaluation at `y` is a
bijection from it onto the functions `σ` of the classifying maps with `σ(F₁) = τ_K σ(F₀)` for every
path `K` from `F₀` to `F₁`; and the product `σ(F) conj (ρ(F))`, the same for all classifying maps
`F`, makes it a Hermitian line.

Catalogue: qt-thm-w-chernsimons-hermitian-line-attached-to-a-connect
First proved or stated (we believe): Ramadas–Singer–Weitsman (1989), Some comments on Chern–Simons gauge theory [irreducible flat SU(2) connections]; Freed (1995), Classical Chern–Simons theory, Part 1 [connected simply connected groups]; Gomi (2001), The formulation of the Chern–Simons action for general compact Lie groups using Deligne cohomology [compact groups, over maps to BG]. -/
theorem chernSimons_line (Q : SurfaceBundle I G) (A : Q.Connection)
    (y : Manifold.SmoothFundamentalCycle Q.surface.orientation 2) :
    let C := PrincipalBundle.connectionMaps D.connection A.1
    let L := D.line Q.surface.orientation A.1
    (C.Nonempty ∧ ∀ F₀ F₁ : C,
      ∃ (K : ℝ × Q.bundle.E → D.bundle.E) (k : ℝ × Q.surface.carrier → D.B),
        PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection A.1 K ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k ∧
        (∀ q, K (0, q) = F₀.1 q) ∧ (∀ q, K (1, q) = F₁.1 q) ∧
        ∀ t q, k (t, Q.bundle.proj q) = D.bundle.proj (K (t, q))) ∧
    (∀ K : Circle × Q.bundle.E → D.bundle.E,
      PrincipalBundle.IsConnectionFamily (𝓡 1) D.connection A.1 K →
      ∀ (k : Circle × Q.surface.carrier → D.B) (hk : ContMDiff ((𝓡 1).prod (𝓡 2)) D.IB ∞ k),
        (∀ t q, k (t, Q.bundle.proj q) = D.bundle.proj (K (t, q))) →
        ∀ (o : Manifold.Orientation (𝓡 1) Circle) (s : Manifold.SmoothFundamentalCycle o 1),
          D.productPhase hk s.chain y.chain = 1) ∧
    Module.finrank ℂ L = 1 ∧
    Set.BijOn (fun (σ : C → _ → ℂ) F => σ F y) L
      {σ | ∀ (F₀ F₁ : C) (K : ℝ × Q.bundle.E → D.bundle.E),
        PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection A.1 K →
        (∀ q, K (0, q) = F₀.1 q) → (∀ q, K (1, q) = F₁.1 q) →
        ∀ (k : ℝ × Q.surface.carrier → D.B) (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k),
          (∀ t q, k (t, Q.bundle.proj q) = D.bundle.proj (K (t, q))) →
            σ F₁ = D.cylinderPhase hk y.chain * σ F₀} ∧
    ∃ (V : HermitianSpace.{0}) (e : V ≃ₗ[ℂ] L), ∀ (ρ σ : V) (F : C),
      inner ℂ ρ σ = (e σ).1 F y * conj ((e ρ).1 F y) :=
  sorry

/-- Functoriality of the Hermitian lines: a bundle map over an orientation-preserving diffeomorphism
that pulls the connection back induces an isometry of lines, the identity induces the identity, and
a composite induces the composite.

Catalogue: qt-thm-w-functoriality-of-chernsimons-lines-under-bundle
First proved or stated (we believe): Freed, Quinn (1993), Chern–Simons theory with finite gauge group (finite groups); Freed (1995), Classical Chern–Simons theory, Part 1 (connected simply connected groups). -/
theorem chernSimons_line_functorial (Q : SurfaceBundle I G) (A : Q.Connection) :
    Module.finrank ℂ (hermitianLine D (Q.field A)) = 1 ∧
    (∀ Ψ : hermitianLine D (Q.field A) →ₗ[ℂ] hermitianLine D (Q.field A),
      D.IsPushforward id (Diffeomorph.refl (𝓡 2) Q.surface.carrier ∞) Ψ ↔ Ψ = LinearMap.id) ∧
    ∀ (Q' : SurfaceBundle I G) (A' : Q'.Connection) (ψ : (Q'.field A').Iso (Q.field A)),
      Set.BijOn (fun F => F ∘ ψ.map) (PrincipalBundle.connectionMaps D.connection A.1)
        (PrincipalBundle.connectionMaps D.connection A'.1) ∧
      ∃ Ψ : hermitianLine D (Q'.field A') ≃ₗᵢ[ℂ] hermitianLine D (Q.field A),
        (∀ Φ : hermitianLine D (Q'.field A') →ₗ[ℂ] hermitianLine D (Q.field A),
          IsPushforwardOf D ψ Φ ↔ Φ = Ψ.toLinearEquiv) ∧
        ∀ (Q'' : SurfaceBundle I G) (A'' : Q''.Connection) (φ : (Q''.field A'').Iso (Q'.field A'))
          (Φ : hermitianLine D (Q''.field A'') →ₗ[ℂ] hermitianLine D (Q'.field A'))
          (Ξ : hermitianLine D (Q''.field A'') →ₗ[ℂ] hermitianLine D (Q.field A)),
          IsPushforwardOf D φ Φ →
            (D.IsPushforward (ψ.map ∘ φ.map) (φ.base.trans ψ.base) Ξ ↔
              Ξ = Ψ.toLinearEquiv ∘ₗ Φ) :=
  sorry

end ChernSimons
