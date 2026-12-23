import Canon.AlgebraicTopology.Chromatic.BousfieldClass
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.ObjectProperty.Orthogonal

open CategoryTheory Limits MonoidalCategory

universe u

namespace SSet.SymmetricSpectrum.DerivedSmashData

variable {D : Type*} [Category* D] [HasZeroMorphisms D] {L : SSet.SymmetricSpectrum.{u} ⥤ D}
  [L.IsLocalization stableEquivalences] (T : DerivedSmashData L)

/-- An object `Y` of the stable homotopy category is *E-local* if it receives no nonzero map from an
E-acyclic spectrum: every morphism `γA ⟶ Y` with `A` E-acyclic (`E ∧^L A` trivial) is zero. It is
the right orthogonal of the essential image in `SHC` of the E-acyclic spectra `⟨E⟩`. A symmetric
spectrum `X` is E-local iff `γX` is.
See more: Barthel–Beaudry, Chromatic structures in stable categories, §2.3, unnumbered, prose.
See more: Schwede, Symmetric spectra, Definition 9.17.
Catalogue: ht-def-e-local-spectrum. -/
def isLocal (E : SSet.SymmetricSpectrum.{u}) : ObjectProperty D :=
  ((T.isAcyclic E).map L).rightOrthogonal

/-- A morphism `g : A ⟶ B` of the stable homotopy category is an *E-equivalence* if
`E ∧^L g : E ∧^L A ⟶ E ∧^L B` is an isomorphism, i.e. `g` induces isomorphisms
`E_k(A) ≅ E_k(B)` on E-homology `E_k = π_k(E ∧^L −)` for all integers `k`. A morphism `f` of
symmetric spectra is an E-equivalence iff `γf` is.
See more: Schwede, Symmetric spectra, Definition 9.17.
Catalogue: ht-def-e-equivalence. -/
def equivalences (E : SSet.SymmetricSpectrum.{u}) : MorphismProperty D :=
  fun _ _ g => IsIso ((T.smash.obj (L.obj E)).map g)

/-- The *E-localization* (Bousfield localization at `E`) of an object `X` of `SHC`: a morphism
`a : X ⟶ Y` to an E-local object `Y = L_E X` which is initial among morphisms from `X` to E-local
objects: every `g : X ⟶ Z` with `Z` E-local factors uniquely as `a ≫ h`. Existence is Bousfield's
theorem; this is a property of a morphism, not a construction.
See more: Barthel–Beaudry, Chromatic structures in stable categories, §2.3, unnumbered, prose.
See more: Behrens, tmf, p. 28, unnumbered.
See more: Schwede, Symmetric spectra, Definition 9.17.
Catalogue: ht-def-bousfield-localization. -/
structure IsBousfieldLocalization (E : SSet.SymmetricSpectrum.{u}) {X Y : D} (a : X ⟶ Y) :
    Prop where
  /-- The target `L_E X` is E-local. -/
  isLocal_target : T.isLocal E Y
  /-- Every map from `X` to an E-local object factors uniquely through `a`. -/
  existsUnique_fac : ∀ ⦃Z : D⦄, T.isLocal E Z → ∀ g : X ⟶ Z, ∃! h : Y ⟶ Z, a ≫ h = g

/-- The category `Sp_E` of *E-local spectra*: the objects of `SHC` that are E-local, with all
morphisms between them (equivalently, the Verdier quotient of `SHC` by `⟨E⟩`).
See more: Barthel–Beaudry, Chromatic structures in stable categories, §2.3, unnumbered, prose.
Catalogue: ht-def-category-of-e-local-spectra-sp-e. -/
abbrev LocalSpectra (E : SSet.SymmetricSpectrum.{u}) : Type _ :=
  (T.isLocal E).FullSubcategory

/-- The Bousfield localization at `E` is *smashing* if it is given by smashing with the localized
sphere spectrum `L_E𝕊`: some E-localization `η : 𝕊 ⟶ L_E𝕊` has `X ≅ 𝕊 ∧^L X ⟶ L_E𝕊 ∧^L X` an
E-localization for every `X`. Then `L_E𝕊` is smash idempotent (`isIso_smash_of_isSmashing` in the
tests). Example 9.22 takes this last property as the definition; it is weaker: `L_{Hℤ}𝕊 = 𝕊` is
smash idempotent, but the localization at `Hℤ`, a standard example of one that is not smashing, is
not the identity.
See more: Schwede, Symmetric spectra, Example 9.22, unnumbered.
Catalogue: ht-def-smashing-localization-3. -/
def IsSmashing (E : SSet.SymmetricSpectrum.{u}) : Prop :=
  ∃ (Y : D) (η : L.obj sphereSpectrum.{u} ⟶ Y), T.IsBousfieldLocalization E η ∧
    ∀ X : D, T.IsBousfieldLocalization E (T.leftUnitor.inv.app X ≫ (T.smash.map η).app X)

end SSet.SymmetricSpectrum.DerivedSmashData

namespace CategoryTheory.MonObj

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- A homotopy ring spectrum `R` (a monoid object for the smash product) is *smash idempotent*
(homotopy idempotent) if its multiplication `μ : R ∧^L R ⟶ R` is an isomorphism (a stable
equivalence). Stated for a monoid object in any monoidal category.
See more: Schwede, Symmetric spectra, Example 9.22, unnumbered.
Catalogue: ht-def-smashing-idempotent-ring-spectrum. -/
class IsSmashIdempotent (R : C) [MonObj R] : Prop where
  /-- The multiplication `μ : R ⊗ R ⟶ R` is an isomorphism. -/
  isIso_mul : IsIso (MonObj.mul : R ⊗ R ⟶ R)

end CategoryTheory.MonObj
