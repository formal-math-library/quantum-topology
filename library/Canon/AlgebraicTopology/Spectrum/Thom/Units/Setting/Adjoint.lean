import Canon.AlgebraicTopology.Spectrum.Thom.Units.Setting
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived

universe u v w w'

open CategoryTheory Limits HomotopicalAlgebra Module

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

namespace Spectrum

variable (A : IndexingSet U)

/-- `(−1)`-connected spectra: `πₙX = 0` for `n < 0`, at every level where `πₙ` is computed.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, equation (1.7), p. 5
(auxiliary; the printed notion is the adjunction (1.7)).
Catalogue: ht-def-thom-spectrum-e-case. -/
def connective : ObjectProperty (Spectrum.{u, v} A) := fun X =>
  ∀ (n : ℤ) (V : A) (h : 0 ≤ n + finrank ℝ V.1), n < 0 → Subsingleton (X.homotopyGroup n V h)

/-- The weak equivalences of `(−1)`-connected spectra: those of the underlying spectra.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, equation (1.7), p. 5
(auxiliary; the printed notion is the adjunction (1.7)).
Catalogue: ht-def-thom-spectrum-e-case. -/
def connectiveWeakEquivalences : MorphismProperty (connective.{u, v} A).FullSubcategory :=
  fun _ _ f => IsWeakEquivalence f.hom

end Spectrum

/-- ABGHR's setting of `E∞` Thom spectra with the adjunction (1.7) and its counit tied: a
`UnitsSetting` whose `gl₁` lands in `(−1)`-connected spectra and inverts weak equivalences, with a
functor `Σ^∞_+Ω^∞ : ho((−1)-connected spectra) → ho(𝒜)` that is a left derived functor of the
setting's `sigmaInfty` (restricted to `(−1)`-connected spectra) along the comparison
`toSigmaInfty`, left adjoint to the functor `ho(𝒜) → ho((−1)-connected spectra)` induced by `gl₁`,
such that `toSigmaInfty` followed by the class of `counit` is that adjunction's counit at
`R = ⊥_ 𝒜`. Here `ho` is the localization at the weak equivalences.
Not claimed: that the adjunction preserves derived mapping spaces; `GL₁R ≃ Ω^∞gl₁R`; that
`sigmaInfty` is `R ∧ Σ^∞_+Ω^∞` or `𝒜` a category of `E∞` `R`-algebras: these stay free (with
`sigmaInfty` constant at `⊥_ 𝒜` and `gl₁` constant at a trivial spectrum the tie holds (not proved
here)).
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, equation (1.7), p. 5.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, equation (1.9), p. 6.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, Definition 4.7 (p. 23).
Catalogue: ht-def-thom-spectrum-e-case, ht-def-thom-spectrum-2. -/
structure AdjointUnitsSetting (A : IndexingSet U) (𝒜 : Type w) [Category.{w'} 𝒜]
    [ModelCategory 𝒜] extends UnitsSetting.{u, v} A 𝒜 where
  /-- `gl₁X` is `(−1)`-connected. -/
  gl1_connective : ∀ X : 𝒜, Spectrum.connective A (gl1.obj X)
  /-- `gl₁` sends weak equivalences to isomorphisms of `ho((−1)-connected spectra)`. -/
  gl1_inverts : (weakEquivalences 𝒜).IsInvertedBy
    (ObjectProperty.lift _ gl1 gl1_connective ⋙ (Spectrum.connectiveWeakEquivalences A).Q)
  /-- `Σ^∞_+Ω^∞ : ho((−1)-connected spectra) → ho(𝒜)`. -/
  hoSigmaInfty : (Spectrum.connectiveWeakEquivalences A).Localization ⥤
    (weakEquivalences 𝒜).Localization
  /-- The comparison of the derived functor with the point-set `sigmaInfty`. -/
  toSigmaInfty : (Spectrum.connectiveWeakEquivalences A).Q ⋙ hoSigmaInfty ⟶
    (Spectrum.connective A).ι ⋙ (Prespectrum.IsSpectrum (A := A)).ι ⋙ sigmaInfty ⋙
      (weakEquivalences 𝒜).Q
  isLeftDerivedFunctor :
    hoSigmaInfty.IsLeftDerivedFunctor toSigmaInfty (Spectrum.connectiveWeakEquivalences A)
  /-- The adjunction (1.7), `Σ^∞_+Ω^∞ ⊣ gl₁` on homotopy categories. -/
  adj : hoSigmaInfty ⊣ Localization.Construction.lift _ gl1_inverts
  /-- `toSigmaInfty` at `gl₁R`, then the class of `counit`, is the counit of `adj` at `R = ⊥_ 𝒜`;
  `toSigmaInfty` is not asked to be invertible there. -/
  counit_eq : toSigmaInfty.app ⟨gl1.obj (⊥_ 𝒜), gl1_connective _⟩ ≫
      (weakEquivalences 𝒜).Q.map counit =
    adj.counit.app ((weakEquivalences 𝒜).Q.obj (⊥_ 𝒜))

end CoordinateFree
