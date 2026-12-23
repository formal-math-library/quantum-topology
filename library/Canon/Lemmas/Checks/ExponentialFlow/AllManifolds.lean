/-
The renormalisation group flow on a manifold that need not be compact.
-/
import Canon.Lemmas.Checks.ExponentialFlow.Characterisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.Glue
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Cutoff

/-!
# The formula for the renormalisation group flow on any manifold

The exponential of an interaction `A` makes sense as a series of observables if `A` has compact
supports.  An interaction on a manifold that is not compact agrees over every compact set with such
interactions, and a coefficient of the flow only depends on the interaction over a compact set.

## Main results

* `Checks.ExponentialFlow.isRGFlow_iff_forall_cutoff`: the flow takes the interaction `A` to the
  interaction `B` exactly if every coefficient of `B` is that of `ħ log (exp (ħ ∂_P) exp (A' / ħ))`
  for all interactions `A'` with compact supports that agree with `A` over a large compact set.
-/

open BVTheory Finset PowerSeries Filter
open scoped Manifold ContDiff Nat

noncomputable section

universe u

namespace Checks.ExponentialFlow

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {E : FieldBundle n M} {P : Kernel E 2}

/-- **The renormalisation group flow is `ħ log (exp (ħ ∂_P) exp (A / ħ))` modulo constants on every
manifold**, where the exponentials are taken for interactions with compact supports: the flow takes
the interaction `A` to the interaction `B` exactly if each value of `B` on a test kernel is that of
the formula for every interaction `A'` with compact supports that agrees with `A` over a large
enough compact set `K`, that is, on the test kernels on whose support at least one of the points
lies in `K`. -/
theorem isRGFlow_iff_forall_cutoff (hP : IsContractionKernel P) {A B : Series E}
    (hA : IsInteraction A) (hB : IsInteraction B) :
    IsRGFlow P A B ↔ ∀ i m (w : Kernel E m), IsTestKernel w → ∃ K : Set M, IsCompact K ∧
      ∀ (A' B' : Series E) (hA' : IsInteraction A') (hB' : IsInteraction B')
        (hAc : ∀ j l, HasCompactSupportIn (A' j l) Set.univ)
        (hBc : ∀ j l, HasCompactSupportIn (B' j l) Set.univ),
        (∀ j l (v : Kernel E l), IsTestKernel v → tsupport v ⊆ {x | ∃ a, x a ∈ K} →
          A' j l v = A j l v) →
        (∃ C : ℝ⟦X⟧, constantCoeff C = 0 ∧ ∀ r, ∀ᶠ N in atTop,
          ∑ k ∈ range N, (k ! : ℝ)⁻¹ • (contraction hP ^ k)
            (coeff r (expSeries (rescaled (coefficients hA' hAc)))) =
          coeff r (expSeries (rescaled (coefficients hB' hBc) +
            PowerSeries.map (algebraMap ℝ (Observables E)) C))) →
        B i m w = B' i m w := by
  refine ⟨fun h i m w hw => ?_, fun h => ?_⟩
  · obtain ⟨K, hK, hKw⟩ := exists_isCompact_forall_isRGFlow hP h i hw
    exact ⟨K, hK, fun A' B' hA' hB' hAc hBc hAA' hf =>
      (hKw A' B' ((isRGFlow_iff_expSeries hP hA' hAc hB' hBc).2 hf) hAA').symm⟩
  · obtain ⟨B₀, hB₀, -⟩ := existsUnique_isRGFlow_of_isInteraction hP hA
    have hI {A B : Series E} (h : IsRGFlow P A B) : IsInteraction B := by
      obtain ⟨γ, -, rfl, hγ, -⟩ := h
      exact hγ 1
    suffices B₀ = B by rwa [← this]
    refine funext fun i => funext fun m => (hI hB₀).ext_of_testKernel hB fun _ w hw => ?_
    obtain ⟨K₁, hK₁, h₁⟩ := h i m w hw
    obtain ⟨K₂, hK₂, h₂⟩ := exists_isCompact_forall_isRGFlow hP hB₀ i hw
    obtain ⟨A', hA', hAc, -, hAA'⟩ := hA.exists_hasCompactSupportIn (hK₁.union hK₂)
    obtain ⟨B', hB', hBc⟩ := exists_isRGFlow hP hA' hAc
    rw [← h₂ A' B' hB' fun j l v hv hs => hAA' j l v hv.1
      (hs.trans fun x ⟨a, ha⟩ => ⟨a, .inr ha⟩)]
    exact (h₁ A' B' hA' (hI hB') hAc hBc (fun j l v hv hs => hAA' j l v hv.1
      (hs.trans fun x ⟨a, ha⟩ => ⟨a, .inl ha⟩))
      ((isRGFlow_iff_expSeries hP hA' hAc (hI hB') hBc).1 hB')).symm

end Checks.ExponentialFlow
