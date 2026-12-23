/-
Proof that the hat complex of an admissible pointed diagram is a filtered complex.
-/
import Canon.FloerAnalysis.CompactnessIndexOne.Proofs
import Canon.FloerAnalysis.EndsIndexTwo.Proofs
import Canon.FloerAnalysis.HatSquaresToZero.Statements
import Canon.Lemmas.FloerAnalysis.HAT.Proofs.Reduction

/-!
# The hat complex squares to zero

For a path that is generic for both inputs, admissibility leaves finitely many classes with discs
of index one, and every coefficient of the square counts, modulo two, the boundary points of
compact one-manifolds.

## Main results

* `FloerAnalysis.hatDifferential_finite_comp_self_eq_zero_and_filtered_proved`: the theorem.
-/

open scoped Manifold ContDiff

namespace FloerAnalysis

-- The statement's imports find the norm of `ℂ` through `NormedField`; elaborate to the same term.
attribute [local instance 2000] NormedField.toNormedCommRing

/-- For an admissible diagram and a generic path of nearly symmetric almost complex structures the
hat differential has finite sums and square zero, and does not raise the levels of points that
filter it.

Route: Ozsváth and Szabó, Holomorphic disks, Lemma 4.13 and Theorem 4.1 with p.40: admissibility
and positivity leave finitely many domains, the energy bound and compactness finitely many
classes on them; a coefficient of the square is the number modulo two of broken pairs, which is
the boundary of a compact one-manifold for each class of index two (`hatComplex_of_path`).  Over
F2, so no orientations; the two generic sets meet by the Baire property of the space of paths. -/
theorem hatDifferential_finite_comp_self_eq_zero_and_filtered_proved (D : PointedDiagram)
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
          ∀ y ∈ (D.hatDifferential J (Finsupp.single x 1)).support, L y ≤ L x := by
  refine hatComplex_holdsForGenericPath D hD A
    (finite_unparametrizedModuli_of_index_one_proved D A) ?_
  obtain ⟨G, h1, h2, hG⟩ := exists_compactification_of_index_two_proved D A
  refine ⟨G, h1, h2, fun J hJ x z φ hf hμ => ?_⟩
  obtain ⟨W, i₁, i₂, i₃, i₄, -, hW⟩ := hG J hJ x z φ hf hμ
  exact ⟨W, i₁, i₂, i₃, i₄, hW⟩

end FloerAnalysis
