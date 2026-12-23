/-
The inequalities between the involutive correction terms and the correction term: the proof.
-/
import Canon.HeegaardFloer.Involutive.Proofs.SandwichOfInputs
import Canon.HeegaardFloer.Involutive.Statements
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ModelLoops

/-!
# The involutive correction terms sandwich the correction term

For a rational homology sphere with a self-conjugate `Spin^c` structure the localised involutive
homology has two towers, and `d̲ ≤ d ≤ d̄`.

## Main results

* `HeegaardFloer.lower_le_correctionTerm_le_upper_proved`.
-/

open scoped Manifold ContDiff Polynomial

open FloerAnalysis StatementNotions

namespace HeegaardFloer

/-- **The involutive correction terms sandwich the correction term** (Hendricks and Manolescu).

Route: Hendricks and Manolescu, Proposition 5.1.  They read the inequalities off the exact triangle
that links `HFI` and `HF`, which is `InvolutiveCone.exists_sequence`.  That `HF^∞` of a rational
homology sphere is one tower (Ozsváth and Szabó) is `MirrorDegree.haveInfinityTowers`, carried to
every generic path by `InvolutiveCobordism.hasInfinityTower_of_mem`; that the conjugation involution
squares to the identity up to homotopy is `areHomotopic_id_of_isConjugationInvolution` at the
naturality maps of `hasNaturalityMaps`.  The inequalities are read in the minus flavour, by
localisation at `U` instead of images of high powers of `U` (`exists_correctionTerms`). -/
theorem lower_le_correctionTerm_le_upper_proved (f : Flavour) (hf : f.levels = Set.Iio 0) :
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
                  dl ≤ d ∧ d ≤ du :=
  FloerTheory.Involutive.lower_le_correctionTerm_le_upper_of_inputs
    (fun _ _ s _ => FurtherProofs.FloerNaturality.hasNaturalityMaps s) f hf

end HeegaardFloer
