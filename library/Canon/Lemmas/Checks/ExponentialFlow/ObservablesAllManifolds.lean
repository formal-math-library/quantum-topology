/-
The flow of observables on a manifold that need not be compact.
-/
import Canon.Lemmas.Checks.ExponentialFlow.Linearised
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.Glue
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.LocalObservable
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Cutoff

/-!
# The formula for the flow of observables on any manifold

The exponential of an interaction `A` makes sense as a series of observables if `A` has compact
supports.  An interaction on a manifold that is not compact agrees over every compact set with such
interactions, and a coefficient of the flow of an observable along `A` only depends on `A` over a
compact set.

## Main results

* `Checks.ExponentialFlow.existsUnique_isObservableFlow`: along an interaction the flow takes each
  observable to exactly one series.
* `Checks.ExponentialFlow.isObservableFlow_iff_forall_cutoff`: the flow along `A` takes `O` to `R`
  exactly if every coefficient of `R` is that of
  `B' + ε R' = ħ log (exp (ħ ∂_P) exp ((A' + ε O) / ħ))`, where `ε² = 0`, for all interactions `A'`
  with compact supports that agree with `A` over a large compact set.
-/

open BVTheory Finset PowerSeries Filter
open scoped Manifold ContDiff Nat

noncomputable section

universe u

namespace Checks.ExponentialFlow

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {E : FieldBundle n M} {P : Kernel E 2} {d : ℤ}

/-- **The flow of observables exists and is unique** along every interaction, on every manifold. -/
theorem existsUnique_isObservableFlow (hP : IsContractionKernel P) {A O : Series E}
    (hA : IsInteraction A) (hO : ∀ i m, O i m ∈ observableTerms E m Set.univ d) :
    ∃! R : Series E, IsObservableFlow P A O R := by
  obtain ⟨B, hB, -⟩ := existsUnique_isRGFlow_of_isInteraction hP hA
  obtain ⟨R, hR, -⟩ := exists_isObservableFlow hP hB hO
  refine ⟨R, hR, fun R' hR' => funext fun i => funext fun m => ?_⟩
  obtain ⟨K, -, hK⟩ := exists_isCompact_forall_isObservableFlow hP hR i m
  exact hK A R' hR' fun _ _ _ _ _ => rfl

/-- **The flow of observables is `B + ε R = ħ log (exp (ħ ∂_P) exp ((A + ε O) / ħ))` modulo
constants on every manifold**, with `ε² = 0`, where the exponentials are taken for interactions with
compact supports: the flow along the interaction `A` takes the observable `O` to the observable `R`
exactly if each coefficient of `R` is that of the formula for every interaction `A'` with compact
supports that agrees with `A` over a large enough compact set `K`, that is, on the test kernels on
whose support at least one of the points lies in `K`. -/
theorem isObservableFlow_iff_forall_cutoff (hP : IsContractionKernel P) {A O R : Series E}
    (hA : IsInteraction A) (hO : ∀ i m, O i m ∈ observableTerms E m Set.univ d) :
    IsObservableFlow P A O R ↔ ∀ i m, ∃ K : Set M, IsCompact K ∧
      ∀ (A' R' : Series E) (hA' : IsInteraction A')
        (hAc : ∀ j l, HasCompactSupportIn (A' j l) Set.univ)
        (hR' : ∀ j l, R' j l ∈ observableTerms E l Set.univ d),
        (∀ j l (v : Kernel E l), IsTestKernel v → tsupport v ⊆ {x | ∃ a, x a ∈ K} →
          A' j l v = A j l v) →
        (∃ (B : Series E) (hB : IsInteraction B) (hBc : ∀ j l, HasCompactSupportIn (B j l) Set.univ)
          (C : ℝ⟦X⟧), constantCoeff C = 0 ∧
          (∀ r, ∀ᶠ N in atTop, ∑ k ∈ range N, (k ! : ℝ)⁻¹ • (contraction hP ^ k)
              (coeff r (expSeries (rescaled (coefficients hA' hAc)))) =
            coeff r (expSeries (rescaled (coefficients hB hBc) +
              PowerSeries.map (algebraMap ℝ (Observables E)) C))) ∧
          ∀ r, ∀ᶠ N in atTop, ∑ k ∈ range N, (k ! : ℝ)⁻¹ • (gradedContraction hP ^ k)
              (∑ p ∈ antidiagonal r, coeff p.1 (expSeries (rescaled (coefficients hA' hAc))) •
                rescaledObservable (seriesObservables hO) p.2) =
            ∑ p ∈ antidiagonal r, coeff p.1 (expSeries (rescaled (coefficients hB hBc) +
              PowerSeries.map (algebraMap ℝ (Observables E)) C)) •
                rescaledObservable (seriesObservables hR') p.2) →
        R i m = R' i m := by
  refine ⟨fun h i m => ?_, fun h => ?_⟩
  · obtain ⟨K, hK, hKR⟩ := exists_isCompact_forall_isObservableFlow hP h i m
    exact ⟨K, hK, fun A' R' hA' hAc hR' hAA' hf =>
      (hKR A' R' ((isObservableFlow_iff_expSeries hP hA' hAc hO hR').2 hf) hAA').symm⟩
  · obtain ⟨R₀, hR₀, -⟩ := existsUnique_isObservableFlow hP hA hO
    suffices R₀ = R by rwa [← this]
    refine funext fun i => funext fun m => ?_
    obtain ⟨K₁, hK₁, h₁⟩ := h i m
    obtain ⟨K₂, hK₂, h₂⟩ := exists_isCompact_forall_isObservableFlow hP hR₀ i m
    obtain ⟨A', hA', hAc, -, hAA'⟩ := hA.exists_hasCompactSupportIn (hK₁.union hK₂)
    obtain ⟨B', hB', -⟩ := exists_isRGFlow hP hA' hAc
    obtain ⟨R', hR', hR'm⟩ := exists_isObservableFlow hP hB' hO
    rw [← h₂ A' R' hR' fun j l v hv hs => hAA' j l v hv.1
      (hs.trans fun x ⟨a, ha⟩ => ⟨a, .inr ha⟩)]
    exact (h₁ A' R' hA' hAc hR'm (fun j l v hv hs => hAA' j l v hv.1
      (hs.trans fun x ⟨a, ha⟩ => ⟨a, .inl ha⟩))
      ((isObservableFlow_iff_expSeries hP hA' hAc hO hR'm).1 hR')).symm

end Checks.ExponentialFlow
