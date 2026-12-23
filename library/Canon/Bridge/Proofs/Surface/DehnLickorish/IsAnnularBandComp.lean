import Canon.DGGPR.Proofs.Spanning.Compression.Level.FramedBand
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Diffeomorphisms carry bands to bands

* `Surface.isAnnularBand_comp`: a diffeomorphism carries bands to bands.
-/

open Set Function Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Surface

/-- A diffeomorphism carries bands to bands. -/
theorem isAnnularBand_comp {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] {N : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] [IsManifold (𝓡 2) ∞ N]
    (Ψ : M ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N) {e : ℝ × ℝ → M} (he : Canon.IsAnnularBand (𝓡 2) e) :
    Canon.IsAnnularBand (𝓡 2) (Ψ ∘ e) where
  contMDiff := Ψ.contMDiff.comp he.contMDiff
  periodic x s := congrArg Ψ (he.periodic x s)
  injective_mod p q h := he.injective_mod p q (Ψ.injective h)
  bijective_mfderiv q := by
    rw [mfderiv_comp q (Ψ.mdifferentiable (by simp) _) (he.contMDiff.mdifferentiableAt (by simp))]
    exact ((Ψ.mfderivToContinuousLinearEquiv (by simp) _).bijective).comp (he.bijective_mfderiv q)

end Surface
