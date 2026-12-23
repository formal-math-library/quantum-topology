/-
The hat complex of an admissible diagram for a generic path, from finiteness in index one and the
ends in index two.
-/
import Canon.FloerAnalysis.Juxtaposition
import Canon.Lemmas.FloerAnalysis.HAT.PathConclusion
import Canon.Lemmas.FloerAnalysis.HAT.Proofs.DiagramBounded
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming

/-!
# The hat complex for a generic path

In an admissible diagram the paths for which the index one moduli spaces are finite and the broken
pairs over every class of index two bound compact one-manifolds give filtered complexes; so if
both properties hold for generic paths, a generic path gives a filtered complex.

## Main results

* `FloerAnalysis.hatComplex_holdsForGenericPath`: the reduction.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis

/-- **The hat complex for a generic path.**  In an admissible diagram, finiteness in index one and
the compactification in index two for generic paths give a filtered complex for a generic
path. -/
theorem hatComplex_holdsForGenericPath (D : PointedDiagram) (hD : D.IsAdmissible)
    (A : AnalyticData D)
    (horb : A.HoldsForGenericPath fun J => ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).Finite)
    (hends : A.HoldsForGenericPath fun J => ∀ (x z : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 2 →
        ∃ (W : Type) (_ : TopologicalSpace W) (_ : CompactSpace W) (_ : T2Space W)
          (_ : ChartedSpace (EuclideanHalfSpace 1) W),
          Nonempty (↥((𝓡∂ 1).boundary W) ≃
            Σ (y : D.Generator)
              (φ₁ : {φ₁ : WhitneyClass (torus (range ∘ D.lower))
                  (torus (range ∘ D.upper)) x.1 y.1 //
                IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ₁ ∧
                IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ₁ 1})
              (φ₂ : {φ₂ : WhitneyClass (torus (range ∘ D.lower))
                  (torus (range ∘ D.upper)) y.1 z.1 //
                IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ₂ ∧
                IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ₂ 1 ∧
                juxtapose φ₁.1 φ₂ = φ}),
              ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
                  (torus (range ∘ D.upper)) x.1 y.1 φ₁.1) ×
                ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
                  (torus (range ∘ D.upper)) y.1 z.1 φ₂.1))) :
    A.HoldsForGenericPath fun J =>
      (∀ x : D.Generator,
          {p : Σ y : D.Generator, WhitneyClass
              (torus (range ∘ D.lower))
              (torus (range ∘ D.upper)) x.1 y.1 |
            IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w p.2 ∧
            IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) p.2 1 ∧
            (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J
              (torus (range ∘ D.lower))
              (torus (range ∘ D.upper)) x.1 p.1.1 p.2).Nonempty}.Finite) ∧
      (∀ (x y : D.Generator) (φ : WhitneyClass
            (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1 y.1),
          IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
          (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J
            (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1 y.1 φ).Finite) ∧
      D.hatDifferential J ∘ₗ D.hatDifferential J = 0 ∧
      ∀ z : Finset D.Surface, D.VanishesOnPeriodic z →
        (∃ L : D.Generator → ℤ, D.IsLevel z L) ∧
        ∀ L : D.Generator → ℤ, D.IsLevel z L → ∀ x,
          ∀ y ∈ (D.hatDifferential J (Finsupp.single x 1)).support, L y ≤ L x := by
  have := A.baireSpace_nearlySymmetricPaths
  obtain ⟨U, hUδ, hU, hP⟩ := horb
  obtain ⟨U', hUδ', hU', hP'⟩ := hends
  refine ⟨U ∩ U', hUδ.inter hUδ', hU.inter_of_Gδ hUδ hUδ' hU', fun J hJ => ?_⟩
  obtain ⟨hfin, hsq, hlev⟩ := hatComplex_of_path A.toNearlySymmetricData J.2.1 hD
    (fun x y M => finite_bounded_classes A J.2.1 x y 1 M) (hP J hJ.1) (hP' J hJ.2)
  exact ⟨hfin, hP J hJ.1, hsq, hlev⟩

end FloerAnalysis
