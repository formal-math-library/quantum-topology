/-
Isotopies keep the minus complex of balanced numbered diagrams, given the models of short steps.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.IsotopyStep
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.StepValidity

/-!
# Isotopies of balanced diagrams

An admissible balanced diagram with distinct further points is valid and filtered by components,
and both an isotopy and the interchange of the families keep such diagrams.  So, given the
models of short steps, isotopic such diagrams have equivalent minus complexes for all good paths.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsBalanced.isComponentFiltered`: filtering by components.
* `FloerAnalysis.Link.LinkPointed.IsBalanced.areEquivalentForGoodPaths_of_isIsotopic`: isotopies.
-/

open Set Function Filter Topology Manifold3 HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

open Isotopy

variable {k r : ℕ} {comp : Fin k → Fin r} {P Q : LinkPointed k}

/-- The further points of each component of a balanced diagram filter, when they are distinct. -/
theorem IsBalanced.isComponentFiltered (h : P.IsBalanced comp) (hz : Injective P.z) :
    P.IsComponentFiltered comp := by
  refine ⟨hz, fun j φ hφ => ?_⟩
  have : LocallyConnectedSpace P.D.Surface := ChartedSpace.locallyConnectedSpace ℂ P.D.Surface
  have hs := h.sum_eq_zero φ (isSplit_of_isPeriodicDomain
    (isClosed_iUnion_of_finite fun i => (P.D.isClosed_circles i).1)
    (isClosed_iUnion_of_finite fun i => (P.D.isClosed_circles i).2)
    (fun _ hp => P.D.exists_isCrossingChart hp) hφ) j
  rw [sum_componentPoints hz]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hs
  obtain ⟨m, hm⟩ : P.w i ∈ range P.D.w := P.range_w ▸ mem_range_self i
  rw [hφ.2.1 _ ⟨m, hm⟩, sub_zero]

/-- **Isotopies keep the minus complex of balanced diagrams**, given the theorems on the hat
complex, the computations in bands and the triangles that count into the minus complexes, for a
property of diagrams that isotopies to admissible diagrams and the interchange of the families
keep and under which the squares vanish at good paths: an admissible diagram isotopic to an
admissible balanced one with distinct further points and the property has equivalent complexes of
good paths up to shifts. -/
theorem IsBalanced.areEquivalentForGoodPaths_of_isIsotopic (hb : P.IsBalanced comp)
    (hz : Injective P.z) (hP : P.D.IsAdmissible) (hQ : Q.D.IsAdmissible) (h : P.IsIsotopic Q)
    {W : LinkPointed k → Prop} (hW : W P)
    (hWiso : ∀ R S, R.IsBalanced comp → R.D.IsAdmissible → W R → R.IsIsotopic S →
      S.D.IsAdmissible → W S)
    (hWdual : ∀ R, R.IsBalanced comp → R.D.IsAdmissible → W R → W R.dual)
    (hsq : ∀ R : LinkPointed k, R.IsBalanced comp → R.D.IsAdmissible → W R →
      ∀ (B : AnalyticData R.D) (K : R.Path),
        IsGood R B K → R.differential K ∘ₗ R.differential K = 0)
    (I : StepInputs)
    (H : ∀ (D : PointedDiagram) (z : Finset D.Surface) (Q : Set D.Surface)
      (G : Fin D.d → ℝ × ℝ → D.Surface) (r φ η₀ : ℝ), 0 < r → r < 1 → 0 < η₀ →
      Real.sin φ ≠ 0 → (∀ p ∈ z, p ∉ circleSet D.lower) →
      ∀ h : ∀ η ∈ Ioo 0 η₀, IsBandModel D (z : Set D.Surface) Q G
          ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))],
        ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ hη : η ∈ Ioo 0 η₀, BandComputations (h η hη))
    (hends : TriangleEndsInputs) :
    AreEquivalentForGoodPaths comp IsGood P Q := by
  have hI := isotopyInputs_of_models (comp := comp)
    (fun R => R.IsBalanced comp ∧ Injective R.z ∧ R.D.IsAdmissible ∧ W R)
    (fun R hR => hR.1.isValid hR.2.2.1)
    (fun R S hR hRS hS => ⟨hR.1.of_isMove (.inr (.inl hRS)), ?_, hS,
      hWiso R S hR.1 hR.2.2.1 hR.2.2.2 hRS hS⟩)
    (fun R hR => ⟨hR.1.dual, hR.2.1, Duality.isAdmissible_dual _ hR.2.2.1,
      hWdual R hR.1 hR.2.2.1 hR.2.2.2⟩)
    (fun R hR => hR.1.isComponentFiltered hR.2.1)
    (fun R hR => hsq R hR.1 hR.2.2.1 hR.2.2.2) I H hends
  · exact (LinkPointed.areEquivalentForGoodPaths_of_isIsotopic hI ⟨hb, hz, hP, hW⟩ h hQ).2
  obtain ⟨e, hm, -, -⟩ := hRS
  exact fun a b hab => hR.2.1 (e.injective ((hm a).2.trans (hab.trans (hm b).2.symm)))

end FloerAnalysis.Link.LinkPointed

end
