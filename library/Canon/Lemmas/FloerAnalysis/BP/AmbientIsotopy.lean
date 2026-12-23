/-
Isotopies of circles and isotopies of the surface.
-/
import Canon.Lemmas.FurtherTheory.CircleFamilies
import Canon.Lemmas.FloerAnalysis.BP.CircleIsotopyExtension

/-!
# Isotopies of circles as isotopies of the surface

On a closed surface disjoint circles are isotopic off a closed set exactly when an isotopy of the
surface that fixes the set carries the ones to the others.

## Main results

* `FloerAnalysis.isSmoothCircleIsotopy_iff_exists_diffeotopy`
-/

open Set Function
open scoped Manifold ContDiff

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]

/-- **Isotopies of circles are isotopies of the surface.** Disjoint circles on a closed surface can
be moved to the circles of another family through disjoint circles off a closed set exactly when an
isotopy of the surface that fixes the set carries them there. -/
theorem isSmoothCircleIsotopy_iff_exists_diffeotopy {avoid : Set S} (hA : IsClosed avoid) {n m : ℕ}
    {γ : Fin n → Circle → S} {γ' : Fin m → Circle → S}
    (hγ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i))
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hγA : ∀ i, Disjoint (range (γ i)) avoid) :
    IsSmoothCircleIsotopy avoid γ γ' ↔ ∃ D : ℝ → S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × S => D p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × S => (D p.1).symm p.2) ∧
      (∀ x, D 0 x = x) ∧ (∀ t, ∀ x ∈ avoid, D t x = x) ∧
      range (fun i => D 1 '' range (γ i)) = range (range ∘ γ') := by
  refine ⟨BP.exists_diffeotopy_of_isSmoothCircleIsotopy hA isCompact_univ (subset_univ _), ?_⟩
  rintro ⟨D, hD, -, h0, hfix, h1⟩
  obtain ⟨F, hF, hF0, hF1, hall⟩ :=
    FurtherTheory.isSmoothCircleIsotopy_of_diffeotopy hγ hd hγA D hD h0 hfix
  refine ⟨F, hF, hF0, hF1.trans (Eq.trans ?_ h1), hall⟩
  exact congrArg range (funext fun i => range_comp _ _)

end FloerAnalysis
