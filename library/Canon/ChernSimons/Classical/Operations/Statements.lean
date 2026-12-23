/-
Naturality and gluing of the exponentiated Chern–Simons action.
-/
import Canon.ChernSimons.Classical.Operations
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Naturality and gluing of the action: statements
-/

open Bundle MulOpposite
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}

/-- Let `λ` be a class in the fourth integral cohomology of the classifying space `BG`, the base
of a universal bundle `ξ : EG → BG`. Universal data refining it exist, and for any of them, `D`:
The Hermitian lines of connections on closed oriented surfaces, one-dimensional, each with a
vector of unit norm, with their maps, reversals and products,
and the actions of connections on three-manifolds: the action is natural, glues by the trace,
multiplies on disjoint unions (so a glued manifold has the contraction of the product of the
vectors of its pieces), and on a closed manifold is the holonomy of the differential
character, which a section computes by the Chern–Simons form.

Convention: the boundary field of a three-manifold field is its manifold boundary, embedded by `incl` with range `∂X` and the boundary orientation (field `isBoundary`), so nothing but `∂X` can be a boundary field.
Catalogue: qt-thm-w-naturality-and-gluing-law-for-the-exponentiated
First proved or stated (we believe): Freed–Quinn (1993), Chern–Simons theory with finite gauge group [finite groups]; Freed (1995), Classical Chern–Simons theory, Part 1 [connected simply connected groups]; Gomi (2001), The formulation of the Chern–Simons action for general compact Lie groups using Deligne cohomology [compact groups, over maps to BG]. -/
theorem chernSimons_action_natural_gluing (hξ : IsUniversalPrincipalBundle G ξ)
    (lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4) :
    Nonempty (UniversalData I G ξ lam) ∧ ∀ D : UniversalData I G ξ lam,
    let L := fun S : SurfaceField I G => D.line S.surface.orientation S.connection
    (∀ S : SurfaceField I G, Module.finrank ℂ (L S) = 1 ∧ ∃ u : L S, IsUnitVector D u) ∧
    (∀ (S' S : SurfaceField I G) (h : S'.Iso S),
      ∃ Ψ : L S' →ₗ[ℂ] L S, IsPushforwardOf D h Ψ ∧ IsIsometry D Ψ) ∧
    (∀ S : SurfaceField I G,
      (∃ Φ : L S.reverse →ₛₗ[starRingEnd ℂ] L S, IsReversal D S Φ ∧ IsIsometry D Φ) ∧
      ∀ (S' : SurfaceField I G) (h : S'.Iso S) (Ψ : L S' →ₗ[ℂ] L S)
          (Ψr : L S'.reverse →ₗ[ℂ] L S.reverse) (Φ : L S.reverse →ₛₗ[starRingEnd ℂ] L S)
          (Φ' : L S'.reverse →ₛₗ[starRingEnd ℂ] L S'),
        IsPushforwardOf D h Ψ → IsPushforwardOf D h.reverse Ψr →
        IsReversal D S Φ → IsReversal D S' Φ' → ∀ s : L S'.reverse, Φ (Ψr s) = Ψ (Φ' s)) ∧
    (∀ (S₁ S₂ S : SurfaceField I G) (h₁ : S₁.Hom S) (h₂ : S₂.Hom S),
      SurfaceField.IsUnion h₁ h₂ →
      (∃ μ : L S₁ →ₗ[ℂ] L S₂ →ₗ[ℂ] L S, IsUnionProduct D h₁ h₂ μ ∧ Function.Bijective (TensorProduct.lift μ) ∧
        ∀ (s₁ : L S₁) (s₂ : L S₂), IsUnitVector D s₁ → IsUnitVector D s₂ → IsUnitVector D (μ s₁ s₂)) ∧
      ∀ (S₁' S₂' S' : SurfaceField I G) (h₁' : S₁'.Hom S') (h₂' : S₂'.Hom S'),
        SurfaceField.IsUnion h₁' h₂' →
        ∀ (g : S'.Iso S) (g₁ : S₁'.Iso S₁) (g₂ : S₂'.Iso S₂),
          g.map ∘ h₁'.map = h₁.map ∘ g₁.map → g.map ∘ h₂'.map = h₂.map ∘ g₂.map →
          ∀ (μ : L S₁ →ₗ[ℂ] L S₂ →ₗ[ℂ] L S) (μ' : L S₁' →ₗ[ℂ] L S₂' →ₗ[ℂ] L S')
            (Ψ : L S' →ₗ[ℂ] L S) (Ψ₁ : L S₁' →ₗ[ℂ] L S₁) (Ψ₂ : L S₂' →ₗ[ℂ] L S₂), IsUnionProduct D h₁ h₂ μ → IsUnionProduct D h₁' h₂' μ' →
            IsPushforwardOf D g Ψ → IsPushforwardOf D g₁ Ψ₁ → IsPushforwardOf D g₂ Ψ₂ →
            ∀ (s₁ : L S₁') (s₂ : L S₂'), μ (Ψ₁ s₁) (Ψ₂ s₂) = Ψ (μ' s₁ s₂)) ∧
    (∀ S : SurfaceField I G, IsEmpty S.surface.carrier →
      ∃ e : L S ≃ₗ[ℂ] ℂ, ∀ (s : L S) F y, s.1 F y = e s) ∧
    (∀ W : ThreeManifoldField I G,
      ∃ s : L W.boundary, IsActionOf D W s ∧ (∀ s' : L W.boundary, IsActionOf D W s' → s' = s) ∧ IsUnitVector D s ∧
        (IsEmpty W.boundary.surface.carrier → ∃ z : Circle, (∀ F y, s.1 F y = z) ∧
          IsHolonomy D W z ∧
            ((∃ σ : W.carrier → W.bundle.E, ContMDiff (𝓡∂ 3) W.IP ∞ σ ∧
              ∀ p, W.bundle.proj (σ p) = p) → IsSectionAction D W z))) ∧
    (∀ (W' W : ThreeManifoldField I G) (φ : W'.Iso W) (Ψ : L W'.boundary →ₗ[ℂ] L W.boundary)
        (s' : L W'.boundary) (s : L W.boundary),
      IsPushforwardOf D φ.boundary Ψ → IsActionOf D W' s' → IsActionOf D W s → Ψ s' = s) ∧
    (∀ (W : ThreeManifoldField I G) (S : SurfaceField I G) (C : W.Cut S),
      (∃! Tr : L C.cut.boundary →ₗ[ℂ] L W.boundary, IsGluingTrace D C Tr) ∧
      ∀ (Tr : L C.cut.boundary →ₗ[ℂ] L W.boundary) (s : L W.boundary) (sc : L C.cut.boundary), IsGluingTrace D C Tr → IsActionOf D W s → IsActionOf D C.cut sc →
        Tr sc = s) ∧
    (∀ (W₁ W₂ W : ThreeManifoldField I G) (h₁ : W₁.Hom W) (h₂ : W₂.Hom W),
      ThreeManifoldField.IsUnion h₁ h₂ → ∀ (μ : L W₁.boundary →ₗ[ℂ] L W₂.boundary →ₗ[ℂ] L W.boundary)
        (s₁ : L W₁.boundary) (s₂ : L W₂.boundary) (s : L W.boundary),
        IsUnionProduct D h₁.boundary h₂.boundary μ → IsActionOf D W₁ s₁ → IsActionOf D W₂ s₂ →
        IsActionOf D W s → μ s₁ s₂ = s) :=
  sorry

end ChernSimons
