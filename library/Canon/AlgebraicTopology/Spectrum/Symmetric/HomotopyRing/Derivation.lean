import Canon.AlgebraicTopology.Spectrum.Symmetric.ExteriorProduct
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Shift.Basic

open CategoryTheory MonoidalCategory MonObj Limits

universe w v v' u u'

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]

/-- A *derivation* of a homotopy ring spectrum `R` (a monoid `A`, `R = A.X`, with multiplication
`μ : R ∧^L R → R`) with coefficients in a homotopy `R`-bimodule `M` is a morphism `d : R → M`
of `SHC` satisfying the Leibniz rule `dμ = d ∧^L R + R ∧^L d` as morphisms `R ∧^L R → M`, the
two terms followed by the right and the left action of `R` on `M`; `∧^L` is biadditive
(`MonoidalPreadditive`), as in `SHC`. The zero map is always a derivation; the identity of `R`
is one (for the regular bimodule) only if `R = 0`.
See more: Schwede, Symmetric spectra, Remark 8.7.
Catalogue: ht-def-derivation-of-a-ring-spectrum. -/
def IsDerivation [MonoidalPreadditive C] {A : Mon C} (M : Bimod A A) (d : A.X ⟶ M.X) : Prop :=
  μ[A.X] ≫ d = (d ▷ A.X) ≫ M.actRight + (A.X ◁ d) ≫ M.actLeft

end Bimod

namespace CategoryTheory.MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasShift C ℤ]

/-- A ring spectrum `K` is a *field* if every `K`-module `M` splits, as a `K`-module, into a wedge
of shifted copies of `K`: there are integers `nᵢ` (`i ∈ ι`) and classes `gᵢ : S^{nᵢ} → M` such that
the `K`-linear maps `K ∧ S^{nᵢ} → K ∧ M → M` which extend them exhibit `M` as the coproduct
`⋁ᵢ K ∧ S^{nᵢ}`. Here `K ∧ S^{nᵢ} = Σ^{nᵢ}K` is the free `K`-module on one class of degree `nᵢ`. The
empty wedge is allowed, so the zero module splits and the zero ring spectrum is a field; a
`K`-module is a homotopy module, `ModObj K M`.
See more: Barthel et al., Chromatic structures in stable categories, §2.3, unnumbered, prose.
Catalogue: ht-def-field-spectrum. -/
def IsFieldSpectrum (K : C) [MonObj K] : Prop :=
  ∀ (M : C) [ModObj K M], ∃ (ι : Type v) (n : ι → ℤ) (g : ∀ i, (𝟙_ C)⟦n i⟧ ⟶ M),
    Nonempty (IsColimit (Cofan.mk M fun i => K ◁ g i ≫ γ[K, M]))

end CategoryTheory.MonObj

namespace SymmetricSpectrum.SymmetricSpherePairingData

open HomotopySetting SpherePairingData

variable {C : Type u} [Category.{v} C] {S : HomotopySetting.{w} C} {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D] {L : C ⥤ D} [L.IsLocalization S.stableEquivalence] [SymmetricCategory D]
  (P : SymmetricSpherePairingData S L) (E X : D) [MonObj E] [MonObj X]

/-- The product of the graded ring `E_*(X)` of homotopy ring spectra `E` and `X`:
`E_k(X) ⊗ E_l(X) → E_{k+l}(X ∧^L X) → E_{k+l}(X)`, the exterior product (6.7) (which uses
`μ_E` and the twist `E ∧ τ̄_{X,E} ∧ X`) followed by `E_{k+l}(μ_X) = (E ∧^L μ_X)_*`.
See more: Schwede, Symmetric spectra, Exercise E.II.17.
Catalogue: ht-con-ring-structure-on-the-e-homology-of-a-ring-spectrum. -/
noncomputable def homologyMul {k l : ℤ} (x : (S.trueHomotopyLift L k).obj (E ⊗ X))
    (y : (S.trueHomotopyLift L l).obj (E ⊗ X)) : (S.trueHomotopyLift L (k + l)).obj (E ⊗ X) :=
  (S.trueHomotopyLift L (k + l)).map (E ◁ μ[X]) (P.homologyCross E x y)

/-- The unit `1 ∈ E_0(X)` of `E_*(X)`: the class of `S⁰ = γ𝕊 ≅ 𝟙 ≅ 𝟙 ∧^L 𝟙 → E ∧^L X`,
`ι_E ∧ ι_X`.
See more: Schwede, Symmetric spectra, Exercise E.II.17.
Catalogue: ht-con-ring-structure-on-the-e-homology-of-a-ring-spectrum. -/
noncomputable def homologyOne : (S.trueHomotopyLift L 0).obj (E ⊗ X) :=
  S.evalSHC L 0 (P.unitIso.hom ≫ (λ_ (𝟙_ D)).inv ≫ (η[E] ⊗ₘ η[X]))

end SymmetricSpectrum.SymmetricSpherePairingData

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasShift C ℤ]

/-- A *periodic self-map* of a spectrum `X`, relative to a homology theory `E` (for the source
`E = KU`, complex K-theory): a map `v : Σ^q X → X` of positive degree `q > 0` inducing an
isomorphism `E_n(Σ^q X) → E_n(X)` on `E`-homology `E_n(Y) = [𝕊⟦n⟧, E ∧ Y]` in every degree,
where `E_*(X) ≠ 0`, so that `v` is in particular nonzero (stably essential).
See more: Schwede, Symmetric spectra, p. 283, prose.
Catalogue: ht-def-periodic-self-map. -/
def IsPeriodicSelfMap (E : C) {X : C} {q : ℤ} (v : X⟦q⟧ ⟶ X) : Prop :=
  0 < q ∧ (∃ n : ℤ, Nontrivial ((𝟙_ C)⟦n⟧ ⟶ E ⊗ X)) ∧
    ∀ n : ℤ, Function.Bijective fun a : (𝟙_ C)⟦n⟧ ⟶ E ⊗ X⟦q⟧ => a ≫ E ◁ v

end CategoryTheory
