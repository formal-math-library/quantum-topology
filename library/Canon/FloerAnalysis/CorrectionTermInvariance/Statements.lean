/-
Statement: correction terms of rational homology spheres are invariant under rational homology
cobordisms with a `Spin^c` structure.
-/
import Canon.FloerAnalysis.SpinCFour
import Canon.Geometry.Manifold.SymmetricProduct.HolomorphicStructure
import Canon.HeegaardFloer.CorrectionTerm
import Canon.HeegaardFloer.Invariance
import Canon.Manifold.OrientedCobordism
import Canon.Manifold3.RationalHomologySphere
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.AlgebraicTopology.SingularHomology.Basic

/-!
# Invariance of correction terms under rational homology cobordism

Two rational homology spheres joined by a rational homology cobordism over which their `Spin^c`
structures extend have the same correction term.
-/

open scoped Manifold ContDiff Polynomial LaurentPolynomial
open CategoryTheory AlgebraicTopology HeegaardFloer

namespace FloerAnalysis

/-- Let `(Y₁, o₁)` and `(Y₂, o₂)` be oriented rational homology spheres with `Spin^c` structures
`t₁` and `t₂`, and let `(W, oW)` be a compact connected oriented cobordism from the first to the
second such that both inclusions induce isomorphisms of rational homology in every degree, with a
`Spin^c` structure `s` restricting to `t₁` and to `t₂`, each end taken with its own orientation.
Then, over the integers:

* for `i = 1, 2`, every diagram of `Yᵢ` of positive genus admissible for `tᵢ` in every flavour,
  every system of orientations and a generic path, `HF^∞(Yᵢ, tᵢ)` is isomorphic to `ℤ[U, U⁻¹]`
  as a module over `ℤ[U]`;
* each `(Yᵢ, tᵢ)` has exactly one correction term `d`;
* the two correction terms are equal.

Catalogue: qt-thm-w-heegaard-floer-correction-terms-are-invariant-un
Convention: the clause on `HF^∞` takes diagrams of positive genus, as stabilisation allows and as the correction term does; the absolute grading and its normalisation are those of the correction term.
First proved or stated (we believe): Ozsváth, Szabó (2003), Absolutely graded Floer homologies and intersection forms for four-manifolds with boundary. -/
theorem correctionTerm_eq_of_rationalHomologyCobordism
    (Y₁ : Type) [TopologicalSpace Y₁] [T2Space Y₁] [CompactSpace Y₁] [ConnectedSpace Y₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₁] [IsManifold (𝓡 3) ∞ Y₁]
    (Y₂ : Type) [TopologicalSpace Y₂] [T2Space Y₂] [CompactSpace Y₂] [ConnectedSpace Y₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₂] [IsManifold (𝓡 3) ∞ Y₂]
    (hY₁ : Manifold3.IsRationalHomologySphere (𝓡 3) Y₁)
    (hY₂ : Manifold3.IsRationalHomologySphere (𝓡 3) Y₂)
    (o₁ : Manifold.Orientation (𝓡 3) Y₁) (o₂ : Manifold.Orientation (𝓡 3) Y₂)
    (t₁ : Manifold.VectorFieldClass (𝓡 3) Y₁) (t₂ : Manifold.VectorFieldClass (𝓡 3) Y₂)
    (W : Type) [TopologicalSpace W] [T2Space W] [CompactSpace W] [ConnectedSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    (oW : Manifold.Orientation (𝓡∂ 4) W) (j : C(Y₁ ⊕ Y₂, W))
    (hW : Manifold.IsOrientedCobordism o₁ o₂ oW j)
    (h₁ : ∀ n, IsIso (((singularHomologyFunctor (ModuleCat ℚ) n).obj (ModuleCat.of ℚ ℚ)).map
      (TopCat.ofHom (j.comp ⟨Sum.inl, continuous_inl⟩))))
    (h₂ : ∀ n, IsIso (((singularHomologyFunctor (ModuleCat ℚ) n).obj (ModuleCat.of ℚ ℚ)).map
      (TopCat.ofHom (j.comp ⟨Sum.inr, continuous_inr⟩))))
    (s : SpinCStructure oW) (hs₁ : RestrictsTo o₁ (j ∘ Sum.inl) s t₁)
    (hs₂ : RestrictsTo o₂ (j ∘ Sum.inr) s t₂) :
    (∀ D : AnalyticDiagram o₁, 0 < D.genus → (∀ f, D.IsAdmissibleFor f t₁) →
      letI := SymmetricProductSpace.holomorphicStructure D.Surface (D.genus + 1 - 1)
      let G : Set ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)) :=
        D.spinGenerators t₁
      ∀ or : D.Orientations, D.HoldsForGenericPath fun
        (J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
          TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
            TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) =>
        Nonempty (infinityHomology or J G ≃ₗ[ℤ[X]] ℤ[T;T⁻¹])) ∧
    (∀ D : AnalyticDiagram o₂, 0 < D.genus → (∀ f, D.IsAdmissibleFor f t₂) →
      letI := SymmetricProductSpace.holomorphicStructure D.Surface (D.genus + 1 - 1)
      let G : Set ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)) :=
        D.spinGenerators t₂
      ∀ or : D.Orientations, D.HoldsForGenericPath fun
        (J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
          TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
            TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) =>
        Nonempty (infinityHomology or J G ≃ₗ[ℤ[X]] ℤ[T;T⁻¹])) ∧
    (∃! d₁, IsCorrectionTerm o₁ t₁ d₁) ∧ (∃! d₂, IsCorrectionTerm o₂ t₂ d₂) ∧
      ∀ d₁ d₂, IsCorrectionTerm o₁ t₁ d₁ → IsCorrectionTerm o₂ t₂ d₂ → d₁ = d₂ :=
  sorry

end FloerAnalysis
