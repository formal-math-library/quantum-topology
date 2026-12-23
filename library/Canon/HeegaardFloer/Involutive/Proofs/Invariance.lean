/-
The invariance of involutive Heegaard Floer homology: the proof.
-/
import Canon.HeegaardFloer.Involutive.Proofs.InvarianceOfInputs
import Canon.HeegaardFloer.Involutive.Statements
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ModelLoops

/-!
# Involutive Heegaard Floer homology is an invariant

The graded module over `F[U, Q] / (Q²)` depends on the oriented manifold and the self-conjugate
`Spin^c` structure alone.

## Main results

* `HeegaardFloer.involutiveHomology_invariant_proved`.
-/

open scoped Manifold ContDiff Polynomial

open FloerAnalysis StatementNotions

namespace HeegaardFloer

/-- **Involutive Heegaard Floer homology is an invariant** (Hendricks and Manolescu).

Route: Hendricks and Manolescu, Proposition 2.8.  They use that moves of diagrams induce homotopy
equivalences that are unique up to homotopy (Proposition 2.3; Juhász, Thurston and Zemke), which is
`hasNaturalityMaps`, and that conjugation of disks is an isomorphism of complexes (Ozsváth and
Szabó), `FloerVertex.IsConjugate.isEquivariantChainMap_conjugationIso`.  The rest is
`involutiveHomology_invariant_of_inputs`: the maps of the moves commute with conjugation up to
homotopy, `areHomotopic_comp_isConjugationInvolution`, which gives the isomorphism of mapping cones,
`areGradedIsomorphic_of_equivariant`; a diffeomorphism is first made to respect the basepoints,
`Manifold.exists_diffeomorph_apply_eq_of_isPreconnected`.  Added: the absolute grading, which they
take from Ozsváth and Szabó, is `TorsionNonvanishing.exists_isAbsoluteGrading`. -/
theorem involutiveHomology_invariant_proved (f : Flavour) (hf : f.levels = Set.Iio 0) :
      (∃ deg : DegreeFamily, IsAbsoluteGrading deg ∧
        ∀ (X : BasedThreeManifold) (s : X.SpinClass), SmoothEulerStructure.conj s = s →
          ∀ n : FloerVertex X f s,
            let T := Set.Elem (α := ↥(torus (Set.range ∘ n.diagram.lower) ∩
              torus (Set.range ∘ n.diagram.upper)))
              (n.diagram.spinGenerators s) × f.levels
            ∃ (gr : T → ℤ) (c : ℚ), n.IsMinusGrading deg gr c) ∧
      (∀ (X : BasedThreeManifold) (s : X.SpinClass), SmoothEulerStructure.conj s = s →
        HasTorsionChernClass X.orientation s ∧
        (Nonempty (FloerVertex X f s) ∧
          ∀ D : AnalyticDiagram X.orientation, D.inclusion D.basepoint = X.basepoint →
            D.IsAdmissibleFor f s →
              ∃ n : FloerVertex X f s, n.diagram = D) ∧
        (∀ n : FloerVertex X f s,
          n.chainDifferential * n.chainDifferential = 0 ∧
          n.chainU * n.chainDifferential = n.chainDifferential * n.chainU ∧
          ∃ (n' : FloerVertex X f s)
            (h : n.diagram.Surface ≃ₜ n'.diagram.Surface), n.IsConjugate n' h) ∧
        ∀ (deg : DegreeFamily), IsAbsoluteGrading deg →
          ∀ (n : FloerVertex X f s),
            let T := Set.Elem (α := ↥(torus (Set.range ∘ n.diagram.lower) ∩
              torus (Set.range ∘ n.diagram.upper)))
              (n.diagram.spinGenerators s) × f.levels
            ∀ (gr : T → ℤ) (c : ℚ), n.IsMinusGrading deg gr c →
              n.HasDegree deg n (-1) n.chainDifferential ∧
              (∀ (n' : FloerVertex X f s)
                (h : n.diagram.Surface ≃ₜ n'.diagram.Surface), n.IsConjugate n' h →
                  IsEquivariantChainMap n.chainU n.chainDifferential n'.chainU
                    n'.chainDifferential (n.conjugationIso n' h) ∧
                  Function.Bijective (n.conjugationIso n' h) ∧
                  let T' := Set.Elem (α := ↥(torus (Set.range ∘ n'.diagram.lower) ∩
                    torus (Set.range ∘ n'.diagram.upper)))
                    (n'.diagram.spinGenerators s) × f.levels
                  ∀ (gr' : T' → ℤ) (c' : ℚ), n'.IsMinusGrading deg gr' c' →
                    n.HasDegree deg n' 0 (n.conjugationIso n' h)) ∧
              (∃ ι, IsConjugationInvolution n n ι ∧ n.HasDegree deg n 0 ι) ∧
              ∀ ι', IsConjugationInvolution n n ι' →
                ∃ ι, IsConjugationInvolution n n ι ∧ n.HasDegree deg n 0 ι ∧
                  n.AreHomotopic n ι' ι) ∧
      ∀ (X X' : BasedThreeManifold) (s : X.SpinClass) (s' : X'.SpinClass),
        SmoothEulerStructure.conj s = s →
        ∀ Φ : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X'.carrier,
          X.orientation.Preserves X'.orientation Φ → IsCarriedBy Φ s s' →
          ∀ (deg : DegreeFamily), IsAbsoluteGrading deg →
            ∀ (n : FloerVertex X f s) (n' : FloerVertex X' f s'),
              let T := Set.Elem (α := ↥(torus (Set.range ∘ n.diagram.lower) ∩
                torus (Set.range ∘ n.diagram.upper)))
                (n.diagram.spinGenerators s) × f.levels
              let T' := Set.Elem (α := ↥(torus (Set.range ∘ n'.diagram.lower) ∩
                torus (Set.range ∘ n'.diagram.upper)))
                (n'.diagram.spinGenerators s') × f.levels
              let U : Module.End (ZMod 2) (T →₀ ZMod 2) := n.chainU
              let U' : Module.End (ZMod 2) (T' →₀ ZMod 2) := n'.chainU
              ∀ (gr : T → ℤ) (c : ℚ) (ι : Module.End (ZMod 2) (T →₀ ZMod 2))
                (gr' : T' → ℤ) (c' : ℚ) (ι' : Module.End (ZMod 2) (T' →₀ ZMod 2)),
                n.IsMinusGrading deg gr c → IsConjugationInvolution n n ι →
                n.HasDegree deg n 0 ι →
                n'.IsMinusGrading deg gr' c' → IsConjugationInvolution n' n' ι' →
                n'.HasDegree deg n' 0 ι' →
                  Involutive.AreGradedIsomorphic U n.chainDifferential gr c ι
                    U' n'.chainDifferential gr' c' ι' :=
  FloerTheory.Involutive.involutiveHomology_invariant_of_inputs
    (fun _ s _ => FurtherProofs.FloerNaturality.hasNaturalityMaps s) f hf

end HeegaardFloer
