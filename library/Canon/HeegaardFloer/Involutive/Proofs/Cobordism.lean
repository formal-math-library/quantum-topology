/-
Homology cobordism invariance of the involutive correction terms: the proof.
-/
import Canon.HeegaardFloer.Involutive.Proofs.CobordismOfInputs
import Canon.HeegaardFloer.Involutive.Statements
import Canon.Lemmas.FurtherProofs.FloerNaturality.Involutive.Proofs.CobordantIntertwiners

/-!
# The involutive correction terms and homology cobordism

The involutive correction terms `d̲` and `d̄` of homology cobordant integral homology spheres agree.

## Main results

* `HeegaardFloer.involutiveCorrectionTerms_homologyCobordism_invariant_proved`.
-/

open scoped Manifold ContDiff Polynomial

open FloerAnalysis StatementNotions

namespace HeegaardFloer

/-- **The involutive correction terms are invariants of integral homology cobordism** (Hendricks and
Manolescu).

Route: Hendricks and Manolescu, Proposition 5.4.  There a homology cobordism acts on the involutive
homology, and the degree of its map gives the inequalities.  Here surgeries lead from both ends of
the cobordism to one rational homology sphere; their maps are exchanges of handlebodies over one
surface, which commute with the conjugation involutions; and the composite has degree zero, as each
surgery shifts the degrees there and back by the same number
(`FurtherProofs.FloerNaturality.hasIntertwiner_of_areHomologyCobordant`).  It is not zero on the
tower, whose top is a line (`FurtherProofs.FloerNaturality.finrank_towerTop`), in place of Ozsváth
and Szabó's isomorphism on `HF^∞`.  Naturality (Juhász, Thurston and Zemke) is
`FurtherProofs.FloerNaturality.hasNaturalityMaps`. -/
theorem involutiveCorrectionTerms_homologyCobordism_invariant_proved (f : Flavour)
    (hf : f.levels = Set.Iio 0) :
      (∃ deg : DegreeFamily, IsAbsoluteGrading deg ∧
        ∀ (X : BasedThreeManifold) (s : X.SpinClass),
          Manifold3.IsIntegralHomologySphere (𝓡 3) X.carrier →
          ∀ n : FloerVertex X f s,
            let T := Set.Elem (α := ↥(torus (Set.range ∘ n.diagram.lower) ∩
              torus (Set.range ∘ n.diagram.upper)))
              (n.diagram.spinGenerators s) × f.levels
            ∃ (gr : T → ℤ) (c : ℚ), n.IsMinusGrading deg gr c) ∧
      (∀ X : BasedThreeManifold, Manifold3.IsIntegralHomologySphere (𝓡 3) X.carrier →
        Nonempty (Unique X.SpinClass) ∧
        ∀ s : X.SpinClass, SmoothEulerStructure.conj s = s ∧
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
              Set.Finite (α := ↥(torus (Set.range ∘ n.diagram.lower) ∩
                torus (Set.range ∘ n.diagram.upper))) (n.diagram.spinGenerators s) ∧
              (∃ k : ℤ, c = k) ∧
              δ * δ = 0 ∧ U * δ = δ * U ∧ n.HasDegree deg n (-1) δ ∧
              (∃ ι, IsConjugationInvolution n n ι ∧ n.HasDegree deg n 0 ι) ∧
              ∀ ι : Module.End (ZMod 2) (T →₀ ZMod 2),
                IsConjugationInvolution n n ι → n.HasDegree deg n 0 ι →
                n.AreHomotopic n (ι ∘ₗ ι) LinearMap.id ∧
                (∀ ι', IsConjugationInvolution n n ι' →
                  n.AreHomotopic n ι ι') ∧
                Module.Finite (ZMod 2)[X] (Involutive.homology U δ ι) ∧
                ∃ dl d du : ℚ,
                  Involutive.IsLowerCorrectionTerm U δ gr ι (c + 2) dl ∧
                  HeegaardFloer.IsCorrectionTerm U δ gr (c + 2) d ∧
                  Involutive.IsUpperCorrectionTerm U δ gr ι (c + 2) du ∧
                  (Nonempty (X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
                      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
                    dl = 0 ∧ d = 0 ∧ du = 0)) ∧
      ∀ (X₀ X₁ : BasedThreeManifold) (s₀ : X₀.SpinClass) (s₁ : X₁.SpinClass),
        Manifold3.IsIntegralHomologySphere (𝓡 3) X₀.carrier →
        Manifold3.IsIntegralHomologySphere (𝓡 3) X₁.carrier →
        Manifold.AreHomologyCobordant ℤ X₀.orientation X₁.orientation →
        ∀ (deg : DegreeFamily), IsAbsoluteGrading deg →
          ∀ (n₀ : FloerVertex X₀ f s₀) (n₁ : FloerVertex X₁ f s₁),
            let T₀ := Set.Elem (α := ↥(torus (Set.range ∘ n₀.diagram.lower) ∩
              torus (Set.range ∘ n₀.diagram.upper)))
              (n₀.diagram.spinGenerators s₀) × f.levels
            let T₁ := Set.Elem (α := ↥(torus (Set.range ∘ n₁.diagram.lower) ∩
              torus (Set.range ∘ n₁.diagram.upper)))
              (n₁.diagram.spinGenerators s₁) × f.levels
            let U₀ : Module.End (ZMod 2) (T₀ →₀ ZMod 2) := n₀.chainU
            let U₁ : Module.End (ZMod 2) (T₁ →₀ ZMod 2) := n₁.chainU
            let δ₀ : Module.End (ZMod 2) (T₀ →₀ ZMod 2) := n₀.chainDifferential
            let δ₁ : Module.End (ZMod 2) (T₁ →₀ ZMod 2) := n₁.chainDifferential
            ∀ (gr₀ : T₀ → ℤ) (c₀ : ℚ) (ι₀ : Module.End (ZMod 2) (T₀ →₀ ZMod 2))
              (gr₁ : T₁ → ℤ) (c₁ : ℚ) (ι₁ : Module.End (ZMod 2) (T₁ →₀ ZMod 2)),
            n₀.IsMinusGrading deg gr₀ c₀ → IsConjugationInvolution n₀ n₀ ι₀ →
            n₀.HasDegree deg n₀ 0 ι₀ →
            n₁.IsMinusGrading deg gr₁ c₁ → IsConjugationInvolution n₁ n₁ ι₁ →
            n₁.HasDegree deg n₁ 0 ι₁ →
              (∀ d₀ d₁,
                Involutive.IsLowerCorrectionTerm U₀ δ₀ gr₀ ι₀ (c₀ + 2) d₀ →
                Involutive.IsLowerCorrectionTerm U₁ δ₁ gr₁ ι₁ (c₁ + 2) d₁ →
                  d₀ = d₁) ∧
              ∀ d₀ d₁,
                Involutive.IsUpperCorrectionTerm U₀ δ₀ gr₀ ι₀ (c₀ + 2) d₀ →
                Involutive.IsUpperCorrectionTerm U₁ δ₁ gr₁ ι₁ (c₁ + 2) d₁ →
                  d₀ = d₁ :=
  FurtherProofs.FloerNaturality.involutiveCorrectionTerms_of_inputs
    (fun _ s _ => FurtherProofs.FloerNaturality.hasNaturalityMaps s)
    FurtherProofs.FloerNaturality.hasIntertwiner_of_areHomologyCobordant f hf

end HeegaardFloer
