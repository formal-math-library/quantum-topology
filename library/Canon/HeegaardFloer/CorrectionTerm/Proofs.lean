/-
Proof that the correction term is well defined.
-/
import Canon.HeegaardFloer.CorrectionTerm.Statements
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityLarge.Field.Proofs.Towers
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityPrime.Proofs.FrameLaws
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.CorrectionTerm.Proofs.OfInputs

/-!
# The correction term is well defined, proved

An absolute grading exists and any two agree on rational homology spheres, `HF^∞` of such a sphere
is one tower over the integers, and the homologies are invariant; the bottom of the tower is then
a number of the oriented manifold and its structure.

## Main result

* `FloerAnalysis.correctionTerm_wellDefined_proved`: the theorem.
-/

open FurtherProofs.DInvariant

open scoped Manifold ContDiff Polynomial LaurentPolynomial

noncomputable section

namespace FloerAnalysis

open HeegaardFloer

attribute [local instance 2100] Real.normedCommRing

attribute [local instance 2000] Complex.instNormedField NormedField.toNormedCommRing

/-- **The correction term is well defined**, proved.

Route: the number rests, in the published account, on an absolute grading
(`FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.exists_isAbsoluteGrading`), on its
uniqueness (`FurtherProofs.DInvariant.FloerTheory.GradingAgreement.agree_of_isAbsoluteGrading`), on
the computation of `HF^∞` over `ℤ`
(`FurtherProofs.DInvariant.FloerTheory.InfinityLarge.hasInfinityTowers_of_signedTriangles`, fed by
`FurtherProofs.DInvariant.FloerTheory.InfinityPrime.hasSignedTriangles`) and on the invariance of
the homologies (`FurtherProofs.DInvariant.FloerTheory.haveMatchedHomologies_of_step`). So there is
one bottom (`FurtherProofs.DInvariant.FloerTheory.existsUnique_isCorrectionTerm`,
`FurtherProofs.DInvariant.FloerTheory.CorrectionTerm.haveEqualBottoms_of_stageSteps`), kept by
diffeomorphisms
(`FurtherProofs.DInvariant.FloerTheory.CorrectionTerm.isCorrectionTerm_iff_of_diffeomorph`) and zero
on the sphere (`FurtherProofs.DInvariant.FloerTheory.sphere_normalisation`);
`FurtherProofs.DInvariant.FloerTheory.correctionTerm_wellDefined_of_inputs` joins these.
Departures: `HF^∞` is found from its ranks modulo each prime, which signed inequalities of surgery
triangles and large surgeries on Seifert framed tubes bound by the order of the first homology, in
place of twisted coefficients; bottoms of different diagrams are compared one step between stages at
a time; and uniqueness of the grading spreads the vanishing of the difference of two gradings from
diagram to diagram. -/
theorem correctionTerm_wellDefined_proved
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y) (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) :
    (∀ s : Manifold.VectorFieldClass (𝓡 3) Y, HasTorsionChernClass o s) ∧
    (∃ deg : DegreeFamily, IsAbsoluteGrading deg) ∧
    (∀ deg deg' : DegreeFamily, IsAbsoluteGrading deg → IsAbsoluteGrading deg' →
      ∀ (D : AnalyticDiagram o) (t : Manifold.VectorFieldClass (𝓡 3) Y), 0 < D.genus →
        let G : Set ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)) :=
          D.spinGenerators t
        ∀ x ∈ G, deg D x = deg' D x) ∧
    (∀ t : Manifold.VectorFieldClass (𝓡 3) Y,
      (∃ D : AnalyticDiagram o, 0 < D.genus ∧ (∀ f, D.IsAdmissibleFor f t)) ∧
      ∃ d : ℚ, (∀ d', IsCorrectionTerm o t d' ↔ d' = d) ∧
        ∀ deg : DegreeFamily, IsAbsoluteGrading deg → ∀ D : AnalyticDiagram o, 0 < D.genus →
          (∀ f, D.IsAdmissibleFor f t) → Nonempty D.Orientations ∧
          letI := SymmetricProductSpace.holomorphicStructure D.Surface (D.genus + 1 - 1)
          let G : Set ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)) :=
            D.spinGenerators t
          ∀ or : D.Orientations, D.HoldsForGenericPath fun
            (J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
            TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
              TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) =>
            Nonempty (infinityHomology or J G ≃ₗ[ℤ[X]] ℤ[T;T⁻¹]) ∧
            ∃ (M : ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)) → ℤ)
              (hM : D.IsRelativeGrading G M ∧ D.gradingIndeterminacy G = 0) (a : ℚ),
              IsLiftedGrading deg D t M a ∧
              let piece := plusPiece or J G ⟨M, hM⟩
              let pieceInfinity := infinityPiece or J G ⟨M, hM⟩
              DirectSum.IsInternal piece ∧
              (∀ k g, g ∈ piece k → (Polynomial.X : ℤ[X]) • g ∈ piece (k - 2)) ∧
              (∃ k₀, ∀ k < k₀, piece k = ⊥) ∧
              (∃ k₁, ∀ k ≥ k₁, (∀ g ∈ piece k, ∃ h ∈ pieceInfinity k, MapsToPlus or J G h g) ∧
                ∀ h ∈ pieceInfinity k, MapsToPlus or J G h 0 → h = 0) ∧
              IsTowerBottom or J t d) ∧
    (∀ (Y' : Type) [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y'] [ConnectedSpace Y']
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
      (o' : Manifold.Orientation (𝓡 3) Y') (f : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y')
      (t : Manifold.VectorFieldClass (𝓡 3) Y) (t' : Manifold.VectorFieldClass (𝓡 3) Y') (d : ℚ),
      o.Preserves o' f → IsCarriedBy f t t' →
        (IsCorrectionTerm o t d ↔ IsCorrectionTerm o' t' d)) ∧
    ∀ (deg : DegreeFamily)
      (o₀ : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (D : AnalyticDiagram o₀) (t₀), IsAbsoluteGrading deg → 0 < D.genus →
      (∀ f, D.IsAdmissibleFor f t₀) → Nonempty D.Orientations ∧
      letI := SymmetricProductSpace.holomorphicStructure D.Surface (D.genus + 1 - 1)
      let G : Set ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)) :=
        D.spinGenerators t₀
      ∀ or : D.Orientations, D.HoldsForGenericPath fun
        (J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
            TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
              TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) =>
        Nonempty (plusHomology or J G ≃ₗ[ℤ[X]]
          ℤ[T;T⁻¹] ⧸ Submodule.span ℤ[X] {(LaurentPolynomial.T 1 : ℤ[T;T⁻¹])}) ∧
        ∃ (M : ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)) → ℤ)
          (hM : D.IsRelativeGrading G M ∧ D.gradingIndeterminacy G = 0) (a : ℚ),
          IsLiftedGrading deg D t₀ M a ∧
          IsLeast {q : ℚ | ∃ (k : ℤ) (g : plusHomology or J G),
            g ∈ plusPiece or J G ⟨M, hM⟩ k ∧ g ≠ 0 ∧ q = k + a} 0 :=
  FloerTheory.correctionTerm_wellDefined_of_inputs
    (fun {Z} _ _ _ _ _ oZ hZ t =>
      have : ConnectedSpace Z := hZ.2.2.2.2.1
      FloerTheory.InfinityLarge.hasInfinityTowers_of_signedTriangles
        (fun _ hq _ {_} _ _ _ _ _ {_} F => FloerTheory.InfinityPrime.hasSignedTriangles F hq)
        (M := { carrier := Z, orientation := oZ }) hZ t)
    Y o hY

end FloerAnalysis

end
