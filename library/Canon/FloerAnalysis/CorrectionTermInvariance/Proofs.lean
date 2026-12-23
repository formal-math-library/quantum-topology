/-
Invariance of correction terms under rational homology cobordism: the proof.
-/
import Canon.FloerAnalysis.CorrectionTermInvariance.Statements
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityLarge.Field.Proofs.Towers
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityPrime.Proofs.FrameLaws
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Proofs.SingleKnots
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.NonzeroPlus
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.CorrectionTermInvariance.Proofs.OfInputs

/-!
# Invariance under rational homology cobordism: proof

`FurtherProofs.DInvariant.FloerTheory.CorrectionTermInvariance.correctionTerm_eq_of_rationalHomologyCobordism_of_inputs`
at the single knots of an absolute grading and the towers of `HF^∞` over the integers. -/

open FurtherProofs.DInvariant

open scoped Manifold ContDiff Polynomial LaurentPolynomial

open CategoryTheory AlgebraicTopology HeegaardFloer

namespace FloerAnalysis

attribute [local instance 2100] Real.normedCommRing

attribute [local instance 2000] Complex.instNormedField NormedField.toNormedCommRing

/-- **Rational homology cobordant rational homology spheres have equal correction terms**
(Ozsváth–Szabó 2003).

Route: as in the source, the correction term does not decrease along the cobordism, nor along the
same manifold with the reversed orientation read from `Y₂` to `Y₁`, to which the structure is
carried over by
`FurtherProofs.DInvariant.FloerTheory.CorrectionTermInvariance.exists_spinC_neg_restrictsTo`. The
source reads the first from an inequality between the terms at the two ends of any cobordism with
`b₂⁺ = 0`, and that inequality from the isomorphism which such a cobordism induces on `HF^∞`, as in
its proof of the bound for negative definite fillings. Here no map on `HF^∞` of the cobordism is
used, and the inequality is not proved for all such cobordisms: the cobordism is split by the
indices of its handles
(`FurtherProofs.DInvariant.FloerTheory.CorrectionTermInvariance.isMonotone_of_knots`), and the
inequality is proved for negative definite pieces of one- and two-handles
(`FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.raises_oneTwo`) from what is known of single
knots (`FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.knotInputs_of_grading`), at the
absolute grading of
`FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.exists_isAbsoluteGrading`. That the number
changes its sign with the orientation
(`FurtherProofs.DInvariant.FloerTheory.MirrorSigns.isCorrectionTerm_neg_of_towers`), from which the
source has the second inequality, serves here to read pieces of the cobordism upside down. The
tower over the integers is
`FurtherProofs.DInvariant.FloerTheory.InfinityLarge.hasInfinityTowers_of_signedTriangles`, with the
signed inequalities of frames at odd primes from
`FurtherProofs.DInvariant.FloerTheory.InfinityPrime.hasSignedTriangles`. -/
theorem correctionTerm_eq_of_rationalHomologyCobordism_proved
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
  FloerTheory.CorrectionTermInvariance.correctionTerm_eq_of_rationalHomologyCobordism_of_inputs
    (ord := fun M => Manifold3.firstHomologyOrder M.carrier) (fun _ => rfl)
    (FloerTheory.NegativeDefinite.knotInputs_of_grading
      FloerTheory.TorsionNonvanishing.exists_isAbsoluteGrading).1
    (fun M t hM D hg _ or =>
      have : ConnectedSpace M.carrier := hM.2.2.2.2.1
      FloerTheory.InfinityLarge.hasInfinityTowers_of_signedTriangles
        (fun _ hq _ {_} _ _ _ _ _ {_} F => FloerTheory.InfinityPrime.hasSignedTriangles F hq)
        hM t D hg or)
    Y₁ Y₂ hY₁ hY₂ o₁ o₂ t₁ t₂ W oW j hW h₁ h₂ s hs₁ hs₂

end FloerAnalysis
