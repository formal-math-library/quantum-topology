/-
Statement: the hat complex of an admissible pointed Heegaard diagram is a filtered complex.
-/
import Canon.FloerAnalysis.Diagram
import Canon.FloerAnalysis.Domain
import Canon.FloerAnalysis.HatComplex
import Canon.Geometry.Manifold.SymmetricProduct.HolomorphicStructure

/-!
# The hat complex of an admissible pointed diagram
-/

open scoped Manifold ContDiff

namespace FloerAnalysis

/-- For an admissible diagram and a generic path of nearly symmetric almost complex structures,
only finitely many classes and unparametrised discs enter the hat differential, its square is
zero, and for every finite
set `z` of points off the circles whose total multiplicity vanishes on the periodic domains that
vanish at the basepoints there are levels, and the differential does not raise them.  (That
`VanishesOnPeriodic` holds already puts `z` off the circles.)

Catalogue: qt-thm-w-step-floer-hat-complex-squares-to-zero -/
theorem hatDifferential_finite_comp_self_eq_zero_and_filtered (D : PointedDiagram)
    (hD : D.IsAdmissible) (A : AnalyticData D) :
    letI := SymmetricProductSpace.holomorphicStructure D.Surface D.d
    A.HoldsForGenericPath fun (J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p) =>
      (∀ x : D.Generator,
          {p : Σ y : D.Generator, HeegaardFloer.WhitneyClass
              (HeegaardFloer.torus (Set.range ∘ D.lower))
              (HeegaardFloer.torus (Set.range ∘ D.upper)) x.1 y.1 |
            IsWFree (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w p.2 ∧
            HeegaardFloer.IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) p.2 1 ∧
            (HeegaardFloer.unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J
              (HeegaardFloer.torus (Set.range ∘ D.lower))
              (HeegaardFloer.torus (Set.range ∘ D.upper)) x.1 p.1.1 p.2).Nonempty}.Finite) ∧
      (∀ (x y : D.Generator) (φ : HeegaardFloer.WhitneyClass
            (HeegaardFloer.torus (Set.range ∘ D.lower))
            (HeegaardFloer.torus (Set.range ∘ D.upper)) x.1 y.1),
          IsWFree (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w φ →
          HeegaardFloer.IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ 1 →
          (HeegaardFloer.unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J
            (HeegaardFloer.torus (Set.range ∘ D.lower))
            (HeegaardFloer.torus (Set.range ∘ D.upper)) x.1 y.1 φ).Finite) ∧
      D.hatDifferential J ∘ₗ D.hatDifferential J = 0 ∧
      ∀ z : Finset D.Surface, D.VanishesOnPeriodic z →
        (∃ L : D.Generator → ℤ, D.IsLevel z L) ∧
        ∀ L : D.Generator → ℤ, D.IsLevel z L → ∀ x,
          ∀ y ∈ (D.hatDifferential J (Finsupp.single x 1)).support, L y ≤ L x := sorry

end FloerAnalysis
