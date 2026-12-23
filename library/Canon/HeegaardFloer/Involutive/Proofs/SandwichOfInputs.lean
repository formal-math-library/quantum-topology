/-
The sandwich of involutive correction terms from its inputs.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.VertexExists
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.NonzeroPlus
import Canon.Lemmas.FurtherProofs.FloerNaturality.Involutive.Proofs.Degrees
import Canon.Lemmas.FurtherProofs.FloerNaturality.Involutive.Proofs.Sandwich

/-!
# The involutive sandwich from its inputs

Hendricks and Manolescu's inequalities `d̲ ≤ d ≤ d̄` follow from one fact: naturality maps exist and
are unique up to homotopy.  The absolute grading, the vertices, their gradings, the towers of
`HF^∞`, a conjugation involution of degree zero and the algebra of the inequalities are proved.

## Main results

* `FloerTheory.Involutive.lower_le_correctionTerm_le_upper_of_inputs`: the theorem from this fact.
-/

open scoped Manifold ContDiff Polynomial LaurentPolynomial
open HeegaardFloer FloerAnalysis StatementNotions FurtherProofs.FloerNaturality
open FurtherProofs.DInvariant.FloerTheory

noncomputable section

namespace FloerTheory.Involutive

/-- **The sandwich of involutive correction terms**, granted naturality maps.

Route: Hendricks and Manolescu, Proposition 5.1; naturality enters by the hypothesis. -/
theorem lower_le_correctionTerm_le_upper_of_inputs
    (hsys : ∀ (X : BasedThreeManifold), Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier →
      ∀ s : X.SpinClass, SmoothEulerStructure.conj s = s → HasNaturalityMaps Flavour.minus s)
    (f : Flavour) (hf : f.levels = Set.Iio 0) :
      (∃ deg : DegreeFamily, IsAbsoluteGrading deg ∧
        ∀ (X : BasedThreeManifold) (s : X.SpinClass),
          Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier → SmoothEulerStructure.conj s = s →
          ∀ n : FloerVertex X f s,
            let T := Set.Elem (α := ↥(torus (Set.range ∘ n.diagram.lower) ∩
              torus (Set.range ∘ n.diagram.upper)))
              (n.diagram.spinGenerators s) × f.levels
            ∃ (gr : T → ℤ) (c : ℚ), n.IsMinusGrading deg gr c) ∧
      ∀ (X : BasedThreeManifold), Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier →
        ∀ s : X.SpinClass, SmoothEulerStructure.conj s = s →
        (Nonempty (FloerVertex X f s) ∧
          ∀ D : AnalyticDiagram X.orientation, D.inclusion D.basepoint = X.basepoint →
            D.IsAdmissibleFor f s →
              ∃ n : FloerVertex X f s, n.diagram = D) ∧
        ∀ (deg : DegreeFamily), IsAbsoluteGrading deg →
          ∀ (n : FloerVertex X f s),
            let T := Set.Elem (α := ↥(torus (Set.range ∘ n.diagram.lower) ∩
              torus (Set.range ∘ n.diagram.upper)))
              (n.diagram.spinGenerators s) × f.levels
            let U : Module.End (ZMod 2) (T →₀ ZMod 2) := n.chainU
            let δ : Module.End (ZMod 2) (T →₀ ZMod 2) := n.chainDifferential
            ∀ (gr : T → ℤ) (c : ℚ), n.IsMinusGrading deg gr c →
              δ * δ = 0 ∧ U * δ = δ * U ∧ n.HasDegree deg n (-1) δ ∧
              (∃ ι, IsConjugationInvolution n n ι ∧ n.HasDegree deg n 0 ι) ∧
              ∀ ι : Module.End (ZMod 2) (T →₀ ZMod 2),
                IsConjugationInvolution n n ι → n.HasDegree deg n 0 ι →
                n.AreHomotopic n (ι ∘ₗ ι) LinearMap.id ∧
                (Module.Free (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X])))
                    (Involutive.Localized U δ ι) ∧
                  Module.finrank (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X])))
                    (Involutive.Localized U δ ι) = 2 ∧
                  Module.Free (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X])))
                    ↥(Involutive.qLocalized U δ ι) ∧
                  Module.finrank (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X])))
                    ↥(Involutive.qLocalized U δ ι) = 1 ∧
                  Module.Free (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X])))
                    (Involutive.Localized U δ ι ⧸ Involutive.qLocalized U δ ι) ∧
                  Module.finrank (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X])))
                    (Involutive.Localized U δ ι ⧸ Involutive.qLocalized U δ ι) = 1) ∧
                ∃ dl d du : ℚ,
                  Involutive.IsLowerCorrectionTerm U δ gr ι (c + 2) dl ∧
                  HeegaardFloer.IsCorrectionTerm U δ gr (c + 2) d ∧
                  Involutive.IsUpperCorrectionTerm U δ gr ι (c + 2) du ∧
                  dl ≤ d ∧ d ≤ du := by
  obtain rfl : f = Flavour.minus := by
    cases f
    subst hf
    rfl
  obtain ⟨deg₀, hdeg₀⟩ := TorsionNonvanishing.exists_isAbsoluteGrading
  refine ⟨⟨InvolutiveCobordism.normalised deg₀,
    InvolutiveCobordism.isAbsoluteGrading_normalised hdeg₀,
    fun X s hY _ n => InvolutiveCobordism.exists_isMinusGrading_normalised hdeg₀
      (hasTorsionChernClass_of_isRationalHomologySphere X.orientation hY s) n⟩,
    fun X hY s hs => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · exact nonempty_floerVertex X _ s fun D => GenericPaths.nonempty_genericPaths D
  · intro D hw hD
    obtain ⟨J, hJ⟩ := GenericPaths.nonempty_genericPaths D
    exact ⟨⟨D, J, hw, hD, hJ⟩, rfl⟩
  · intro deg hdeg n T U δ gr c hgr
    have S := hsys X hY s hs
    refine ⟨FloerTheory.GenericPaths.chainDifferential_mul_self n,
      FloerTheory.GenericPaths.chainU_mul_chainDifferential n,
      TorsionGrading.hasDegree_chainDifferential_of_isMinusGrading n hgr,
      exists_isConjugationInvolution_hasDegree_zero hdeg S hs hgr, fun ι hι hι0 => ?_⟩
    have hh := areHomotopic_id_of_isConjugationInvolution hs S hι hι
    exact ⟨hh, exists_correctionTerms hY hgr hι0 hh
      (areHomotopic_of_isConjugationInvolution hs S hι hι).1⟩

end FloerTheory.Involutive

end
