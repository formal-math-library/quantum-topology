/-
The admissibility of the triples of isotopies and handleslides, for given pairings.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.Lemmas.FloerAnalysis.Naturality.PairedAdmissible
import Canon.Lemmas.FloerAnalysis.TripleDiagram.ThirdFamily

/-!
# Admissible steps

## Main results

* `FloerAnalysis.UpperTriangleStep.isAdmissibleForPairings`,
  `FloerAnalysis.LowerTriangleStep.isAdmissibleForPairings`: the triple of a step is admissible for
  the pairings of its `Spin^c` structure.
-/

open scoped Manifold ContDiff

open HeegaardFloer

namespace FloerAnalysis

variable {X : BasedThreeManifold} {f : Flavour}
  {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {D : AnalyticDiagram X.orientation}
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
    TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x}
  {D' : AnalyticDiagram X.orientation}
  {J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface (D'.genus + 1 - 1),
    TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x}

/-- The triple of a change of the upper circles is admissible for the pairings of its structure with
the domains of the pairs with the lower circles and for the value zero on the other pair. -/
theorem UpperTriangleStep.isAdmissibleForPairings (σ : UpperTriangleStep f s D J D' J') :
    IsAdmissibleForPairings (D.lowerBody ∩ D.upperBody)
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
      (fun i => D.inclusion ∘ σ.third i) (D.inclusion D.basepoint)
      (fun P k => HasChernPairing X.orientation D.lowerBody D.upperBody
        (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i) P s k)
      (fun _ k => k = 0)
      (fun P k => HasChernPairing X.orientation D.lowerBody D.upperBody
        (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ σ.third i) P s k) f := by
  obtain ⟨K, h₁, h₃, h₂, h⟩ := σ.isAdmissible
  obtain ⟨⟨ha, hb, hc⟩, hab, hac, hbc⟩ := σ.isCurveFamily
  exact h.isAdmissibleForPairings ha hb hc hab hac hbc h₁
    (fun P k hP hk => (h₂ _ (isDoublyPeriodicDomain_comp_inclusion hP)).trans hk.symm) h₃

/-- The triple of a change of the lower circles is admissible for the pairings of its structure with
the domains of the pairs with the upper circles and for the value zero on the other pair. -/
theorem LowerTriangleStep.isAdmissibleForPairings (σ : LowerTriangleStep f s D J D' J') :
    IsAdmissibleForPairings (D.lowerBody ∩ D.upperBody)
      (fun i => D.inclusion ∘ σ.third i) (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint)
      (fun _ k => k = 0)
      (fun P k => HasChernPairing X.orientation D.lowerBody D.upperBody
        (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i) P s k)
      (fun P k => HasChernPairing X.orientation D.lowerBody D.upperBody
        (fun i => D.inclusion ∘ σ.third i) (fun i => D.inclusion ∘ D.upper i) P s k) f := by
  obtain ⟨K, h₁, h₃, h₂, h⟩ := σ.isAdmissible
  obtain ⟨⟨ha, hb, hc⟩, hab, hac, hbc⟩ := σ.isCurveFamily
  exact isAdmissibleForPairings_reverse (h.isAdmissibleForPairings hb ha hc
    (MOV.crosses_symm hab) hbc hac (fun P k hP => h₁ P k (isPeriodicDomain_swap hP))
    (c₂ := fun _ k => k = 0)
    (fun P k hP hk => (h₂ _ (isDoublyPeriodicDomain_comp_inclusion hP)).trans hk.symm)
    fun P k hP => h₃ P k (isPeriodicDomain_swap hP)) rfl (fun _ _ hk => hk) (fun _ _ hk => hk)
      fun _ _ hk => hk

end FloerAnalysis
