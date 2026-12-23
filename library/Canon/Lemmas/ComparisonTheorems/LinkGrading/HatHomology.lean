/-
The hat complex of the gradings normalised by the Alexander polynomial is the one of the link Floer
complex.
-/
import Canon.FurtherNotions.LinkGrading

/-!
# The two forms of the hat complex

The hat complex `ComparisonTheorems.LinkGrading.hatDifferential` is that of `HeegaardFloer.IsGrading`, for
all curves, basepoints and paths of almost complex structures.
-/

open FloerAnalysis HeegaardFloer

open scoped Manifold

namespace ComparisonTheorems.LinkGrading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d k : ℕ} (a b : Fin d → Set S) (w z : Fin k → S)
  (J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- The hat differential is the one of the link Floer complex. -/
theorem hatDifferential_eq_hatFloerDifferential :
    hatDifferential a b w z J = hatFloerDifferential SymmetricProductSpace.mk a b w z J := by
  unfold hatDifferential hatFloerDifferential diskCount
  congr 1
  funext x
  refine finsum_congr fun y => congrArg _ ?_
  rw [finsum_mem_def]
  refine finsum_congr fun φ => ?_
  have h : ((∀ μ, IsMaslovIndex a b φ μ ↔ μ = 1) ∧ IsWFree a b w φ ∧ IsWFree a b z φ) ↔
      HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 ∧
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ → μ = 1) ∧ ∀ i,
          (∀ n, HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ n ↔ n = 0) ∧
            ∀ n, HasClassMultiplicity SymmetricProductSpace.mk a b (z i) φ n ↔ n = 0 := by
    rw [forall_and]
    exact ⟨fun h => ⟨(h.1 1).2 rfl, fun μ => (h.1 μ).1, h.2⟩,
      fun h => ⟨fun μ => ⟨h.2.1 μ, fun e => e ▸ h.1⟩, h.2.2⟩⟩
  rw [Set.indicator]
  split_ifs with h₁ h₂ h₂
  exacts [rfl, absurd (h.1 h₁) h₂, absurd (h.2 h₂) h₁, rfl]

variable {a b w z} in
/-- The hat homology is the one of the link Floer complex. -/
theorem hatHomology_eq_model {r : ℕ} {comp : Fin k → Fin r} {M : ↥(torus a ∩ torus b) → ℤ}
    {A : ↥(torus a ∩ torus b) → Fin r → ℚ} (h : IsRelativeGrading a b w z comp M A) (e : ℤ)
    (s : Fin r → ℚ) :
    hatHomology J h e s = hatLinkHomology.model SymmetricProductSpace.mk a b w z J M A e s := by
  unfold hatHomology
  rw [hatDifferential_eq_hatFloerDifferential]
  rfl

end ComparisonTheorems.LinkGrading
