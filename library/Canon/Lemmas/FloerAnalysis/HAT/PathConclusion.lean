/-
All conclusions about the hat complex of an admissible diagram for one path, from its inputs.
-/
import Canon.Lemmas.FloerAnalysis.HAT.Conclusion
import Canon.Lemmas.FloerAnalysis.HAT.DiagramLevels
import Canon.Lemmas.FloerAnalysis.HAT.FiniteClasses

/-!
# The hat complex for one path

For an admissible diagram and a nearly symmetric path for which the index one moduli spaces are
finite, finitely many classes of bounded domain carry discs of index one, and the index two broken
pairs bound compact one-manifolds, the hat complex is a filtered complex with finite sums
(Ozsváth and Szabó, Theorem 4.1 and p.40).

## Main results

* `FloerAnalysis.hatComplex_of_path`: finiteness, square zero and filtration for one path.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer

namespace FloerAnalysis

variable {D : PointedDiagram}
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}

/-- **The hat complex for one path.**  The sums defining the differential are finite, its square
is zero, levels exist for points that filter, and no level is raised. -/
theorem hatComplex_of_path (A : NearlySymmetricData D) (hJ : A.IsPath J) (hadm : D.IsAdmissible)
    (hbdd : ∀ (x y : D.Generator) (M : ℕ), {φ : WhitneyClass
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 |
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty ∧
        ∀ z ∈ A.marked, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) z φ n → n ≤ (M : ℤ)}.Finite)
    (horb : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).Finite)
    (hends : ∀ (x z : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 2 →
        ∃ (W : Type) (_ : TopologicalSpace W) (_ : CompactSpace W) (_ : T2Space W)
          (_ : ChartedSpace (EuclideanHalfSpace 1) W),
          Nonempty (↥((𝓡∂ 1).boundary W) ≃
            Σ (y : D.Generator)
              (φ₁ : {φ₁ : WhitneyClass
                  (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 //
                IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ₁ ∧
                  IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ₁ 1})
              (φ₂ : {φ₂ : WhitneyClass
                  (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 z.1 //
                IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ₂ ∧
                  IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ₂ 1 ∧
                  juxtapose φ₁.1 φ₂ = φ}),
              ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
                  (torus (range ∘ D.upper)) x.1 y.1 φ₁.1) ×
                ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
                  (torus (range ∘ D.upper)) y.1 z.1 φ₂.1))) :
    (∀ x : D.Generator,
      {p : Σ y : D.Generator,
          WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 |
        IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w p.2 ∧
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) p.2 1 ∧
          (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 p.1.1 p.2).Nonempty}.Finite) ∧
      D.hatDifferential J ∘ₗ D.hatDifferential J = 0 ∧
      ∀ z : Finset D.Surface, D.VanishesOnPeriodic z →
        (∃ L : D.Generator → ℤ, D.IsLevel z L) ∧
        ∀ L : D.Generator → ℤ, D.IsLevel z L → ∀ x,
          ∀ y ∈ (D.hatDifferential J (Finsupp.single x 1)).support, L y ≤ L x := by
  have hcls : ∀ x y : D.Generator, _ := fun x y =>
    finite_classes_with_disc A hJ hadm (x := x.1) (y := y.1) 1 (hbdd x y)
  refine ⟨fun x => ?_, hatDifferential_comp_self_eq_zero hcls horb hends, fun z hz =>
    ⟨PointedDiagram.exists_isLevel hz, fun L hL x y hy =>
      PointedDiagram.level_le_of_mem_support A hJ hz hL hy⟩⟩
  have := D.finite_generator
  refine (finite_iUnion fun y : D.Generator => (hcls x y).image (Sigma.mk y)).subset fun p hp =>
    mem_iUnion.2 ⟨p.1, p.2, hp, rfl⟩

end FloerAnalysis
