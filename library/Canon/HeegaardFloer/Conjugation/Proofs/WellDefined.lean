/-
The conjugation involution on the minus complex is well defined up to homotopy.
-/
import Canon.HeegaardFloer.Conjugation.Statements
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ModelLoops
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.HeegaardFloer.Conjugation.OfInputs

/-!
# The conjugation involution on `CF⁻`

The conjugation maps at the vertices of the system of minus complexes are well defined, commute with
the maps of moves and are involutions, all up to homotopy.

## Main results

* `FloerAnalysis.conjugationMap_wellDefined_proved`.
-/

open scoped Manifold ContDiff

open HeegaardFloer StatementNotions

namespace FloerAnalysis

/-- **The conjugation involution on `CF⁻` is well defined up to homotopy and squares to the
identity.**

Route: Hendricks and Manolescu, Section 2.2. They cite three results. Naturality (Juhász, Thurston
and Zemke) is `hasNaturalityMaps`, with another proof: loops of moves are trivial since the
complexes are read in a theory of handles on one surface of each genus. That `η` is an isomorphism
of complexes (Ozsváth and Szabó) is `IsConjugate.isEquivariantChainMap_conjugationIso`. That `η`
carries the maps of moves to those of the conjugate moves is `isNaturalityMap_conjugate`. Weak
admissibility is enough by `isStronglyAdmissible_of_conj_eq'`. -/
theorem conjugationMap_wellDefined_proved (f : Flavour) (hf : f.levels = Set.Iio 0) :
    ∀ (X : BasedThreeManifold) (s : X.SpinClass), SmoothEulerStructure.conj s = s →
        (Nonempty (FloerVertex X f s) ∧
          ∀ D : AnalyticDiagram X.orientation, D.inclusion D.basepoint = X.basepoint →
            IsWeaklyAdmissible X.orientation D.lowerBody D.upperBody
              (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
              (D.inclusion D.basepoint) s →
              ∃ n : FloerVertex X f s, n.diagram = D) ∧
        (∀ n : FloerVertex X f s,
          n.chainDifferential * n.chainDifferential = 0 ∧
          n.chainU * n.chainDifferential = n.chainDifferential * n.chainU ∧
          (∃ (n' : FloerVertex X f s)
            (h : n.diagram.Surface ≃ₜ n'.diagram.Surface), n.IsConjugate n' h) ∧
          ∀ (n' : FloerVertex X f s)
            (h : n.diagram.Surface ≃ₜ n'.diagram.Surface), n.IsConjugate n' h →
              IsEquivariantChainMap n.chainU n.chainDifferential n'.chainU n'.chainDifferential
                (n.conjugationIso n' h) ∧
              Function.Bijective (n.conjugationIso n' h)) ∧
        (∀ n n' : FloerVertex X f s,
          (∃ Φ, IsNaturalityMap n n' Φ ∧ ∃ Ψ, n.IsHomotopyInverse n' Φ Ψ) ∧
          ∀ Φ Φ', IsNaturalityMap n n' Φ →
            IsNaturalityMap n n' Φ' → n.AreHomotopic n' Φ Φ') ∧
        (∀ n : FloerVertex X f s,
          (∃ ι, IsConjugationInvolution n n ι) ∧
          ∀ ι ι', IsConjugationInvolution n n ι → IsConjugationInvolution n n ι' →
            n.AreHomotopic n ι ι') ∧
        (∀ (n n' : FloerVertex X f s) (ι : n.Chains →ₗ[ZMod 2] n.Chains)
          (ι' : n'.Chains →ₗ[ZMod 2] n'.Chains) (Φ : n.Chains →ₗ[ZMod 2] n'.Chains),
          IsConjugationInvolution n n ι → IsConjugationInvolution n' n' ι' →
            IsNaturalityMap n n' Φ → n.AreHomotopic n' (Φ ∘ₗ ι) (ι' ∘ₗ Φ)) ∧
        ∀ (n : FloerVertex X f s) (ι : n.Chains →ₗ[ZMod 2] n.Chains),
          IsConjugationInvolution n n ι → n.AreHomotopic n (ι ∘ₗ ι) LinearMap.id :=
  FloerTheory.Conjugation.conjugationMap_wellDefined_of_inputs'
    (fun _ s _ => FurtherProofs.FloerNaturality.hasNaturalityMaps s) f hf

end FloerAnalysis
