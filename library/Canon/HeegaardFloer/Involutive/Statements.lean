/-
Statements on involutive Heegaard Floer homology: its invariance, the inequalities between its
correction terms, and their invariance under homology cobordism.
-/
import Canon.StatementNotions.ChainNaturality
import Canon.HeegaardFloer.InvolutiveGraded
import Canon.HeegaardFloer.MinusGrading
import Canon.Manifold.HomologyCobordant
import Canon.Manifold3.HomologySphere
import Canon.Manifold3.RationalHomologySphere
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Involutive Heegaard Floer homology

The complex at a vertex of the system of Floer complexes of a based three-manifold, with its
absolute grading and the conjugation map `ι`, gives the involutive homology as the homology of the
cone of `Q (1 + ι)`.  The correction terms are read in that grading raised by two, in which
`HF⁻(S³)` is topped in degree zero.

## Main statements

* `HeegaardFloer.involutiveHomology_invariant`: the graded module over `F[U, Q] / (Q²)` depends on
  the oriented manifold and the self-conjugate `Spin^c` structure alone.
* `HeegaardFloer.lower_le_correctionTerm_le_upper`: for a rational homology sphere the
  localisation has two towers and `d̲ ≤ d ≤ d̄`.
* `HeegaardFloer.involutiveCorrectionTerms_homologyCobordism_invariant`: `d̲` and `d̄` are
  invariants of integral homology cobordism.
-/

open scoped Manifold ContDiff Polynomial

open FloerAnalysis StatementNotions

namespace HeegaardFloer

/-- **Involutive Heegaard Floer homology is an invariant.**  For every based three-manifold and every `Spin^c` structure `s` equal to
its conjugate: `c₁(s)` is torsion, every admissible diagram at the basepoint carries a pair
(diagram, generic path), each pair has a complex and a conjugate pair, and the absolute grading
grades all the complexes.
In that grading the differential has degree `-1`, `η` is an isomorphism of graded complexes
between conjugate pairs so graded, a conjugation map `ι = Φ ∘ η` of degree zero exists, and each
conjugation map, from whatever moves, is homotopic to one of degree zero.
Finally, for an orientation preserving diffeomorphism carrying `s` to `s'`, for any pairs of the
two manifolds and any such maps `ι`, `ι'` there, the homologies of the two cones of `Q (1 + ι)`
are isomorphic as rationally graded modules over `F[U, Q] / (Q²)`.

Catalogue: qt-thm-w-invariance-of-involutive-heegaard-floer-homology
First proved or stated (we believe): Hendricks, Manolescu (2015), Involutive Heegaard Floer homology.
See more: hendricks-manolescu-involutive-heegaard-floer p.4
Convention: the absolute grading is asserted to exist; of the class of `ι` the representatives of degree zero are taken; dependence on `(Y, s)` alone is stated along diffeomorphisms with any basepoints; minus flavour by its levels. -/
theorem involutiveHomology_invariant (f : Flavour) (hf : f.levels = Set.Iio 0) :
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
                ∃ ι, IsConjugationInvolution n n ι ∧ n.HasDegree deg n 0 ι ∧ n.AreHomotopic n ι' ι) ∧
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
  sorry

/-- **The involutive correction terms sandwich the correction term.**  For every rational homology sphere `Y` with a basepoint and
every `Spin^c` structure `s` equal to its conjugate: the admissible diagrams give the complexes
`C = CF⁻(Y, s)`, absolutely graded with `U` of degree `-2`, differential of degree `-1` and
`HF⁻(S³)` topped in degree zero; conjugation maps `ι` of degree zero exist; each squares to the
identity up to homotopy; and for each, with `L` the localisation at `U` of the homology of the cone
of `Q (1 + ι)`: (a) `L` is free of rank two over `F[U, U⁻¹]`, `Q L` and `L / Q L` free of rank
one; (b) the maxima that define `d̲` and `d̄` are attained; (c) `d̲ ≤ d ≤ d̄`.

Catalogue: qt-thm-w-involutive-correction-terms-sandwich-the-ozsvath
First proved or stated (we believe): Hendricks, Manolescu (2015), Involutive Heegaard Floer homology.
See more: hendricks-manolescu-involutive-heegaard-floer p.29
Convention: the minus flavour is given by its levels; the absolute grading is asserted to exist, raised by two as `c + 2` for the normalisation above; of the homotopy class of `ι` the representatives of degree zero are taken. -/
theorem lower_le_correctionTerm_le_upper (f : Flavour) (hf : f.levels = Set.Iio 0) :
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
  sorry

/-- **The involutive correction terms are invariant under homology cobordism.**  An integral homology sphere `Y` has one `Spin^c`
structure, which equals its conjugate; its diagrams give complexes with finitely many generators,
graded by integers in the normalisation with `HF⁻(S³)` topped in degree zero; conjugation maps
`ι` of degree zero exist, square to the identity up to homotopy and are unique up to homotopy;
`HFI⁻(Y)`, the homology of the mapping cone of `Q (1 + ι)`, is finitely generated over `F[U]`;
the numbers `d̲`, `d`, `d̄` exist, and all three are zero for `Y = S³`; and homology cobordant
`Y₀`, `Y₁` have the same `d̲` and the same `d̄`, whatever the diagrams and maps.

Catalogue: qt-thm-w-homology-cobordism-invariance-of-the-involutive
First proved or stated (we believe): Hendricks, Manolescu (2015), Involutive Heegaard Floer homology.
See more: hendricks-manolescu-involutive-heegaard-floer p.5
Convention: the absolute grading is asserted to exist, raised by two as `c + 2` for the normalisation above; of the homotopy class of `ι` the representatives of degree zero are taken; `d̲`, `d̄` are read in the localisation at `U`; minus flavour by its levels. -/
theorem involutiveCorrectionTerms_homologyCobordism_invariant (f : Flavour)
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
  sorry

end HeegaardFloer
