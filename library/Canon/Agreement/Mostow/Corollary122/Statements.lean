import Canon.Agreement.Mostow.ManifoldLinks
import Canon.Agreement.Mostow.StructureMetric
import Canon.Agreement.Mostow.QuasiConformal
import Canon.AlgebraicTopology.FundamentalGroupoid.Realized

/-!
# Mostow's rigidity corollary
-/

namespace RefAgreement.Mostow

/-- Mostow's corollary: for connected hyperbolic manifolds of dimension above two, complete and
of finite volume, a homeomorphism that is quasi-conformal for their path distances gives a
surjective isometry, one inducing the same isomorphism of fundamental groups as it, and only one
such isometry. The dimension is written `n + 1`, and a manifold has a countable basis.

Convention: hyperbolic manifolds are the library's structures on a space, charts into the half-space model; they are Hausdorff and, as manifolds, have a countable basis, which connected ones have anyway.

Catalogue: qt-thm-w-ref-add-corollary122 -/
theorem corollary122 (n : ℕ) (hn : 2 < n + 1) {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] [ConnectedSpace M] [ConnectedSpace N]
    (S : Hyperbolic.ManifoldStructure (n + 1) M) (T : Hyperbolic.ManifoldStructure (n + 1) N)
    (hS : IsCompleteOfFiniteTotalVolume S) (hT : IsCompleteOfFiniteTotalVolume T)
    (f : M ≃ₜ N)
    (hf : letI := structureMetricSpace S; letI := structureMetricSpace T; IsQuasiConformal f) :
    letI := structureMetricSpace S
    letI := structureMetricSpace T
    (∃ g : M → N, Function.Surjective g ∧ Isometry g) ∧
      (∃ g : C(M, N), Function.Surjective g ∧ Isometry g ∧
        ∃ (x : M) (y : N) (φ : FundamentalGroup M x ≃* FundamentalGroup N y),
          FundamentalGroup.IsRealizedBy φ.toMonoidHom (f : C(M, N)) ∧
            FundamentalGroup.IsRealizedBy φ.toMonoidHom g) ∧
      ∀ g₁ g₂ : C(M, N),
        (Function.Surjective g₁ ∧ Isometry g₁ ∧
          ∃ (x : M) (y : N) (φ : FundamentalGroup M x ≃* FundamentalGroup N y),
            FundamentalGroup.IsRealizedBy φ.toMonoidHom (f : C(M, N)) ∧
              FundamentalGroup.IsRealizedBy φ.toMonoidHom g₁) →
        (Function.Surjective g₂ ∧ Isometry g₂ ∧
          ∃ (x : M) (y : N) (φ : FundamentalGroup M x ≃* FundamentalGroup N y),
            FundamentalGroup.IsRealizedBy φ.toMonoidHom (f : C(M, N)) ∧
              FundamentalGroup.IsRealizedBy φ.toMonoidHom g₂) →
        g₁ = g₂ := sorry

end RefAgreement.Mostow
