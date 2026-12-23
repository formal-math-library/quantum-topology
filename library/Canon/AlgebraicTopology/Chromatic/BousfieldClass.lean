import Canon.AlgebraicTopology.Spectrum.Symmetric.Triangulated
import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Derived
import Mathlib.CategoryTheory.ObjectProperty.Basic

open CategoryTheory ComplementaryLemmas.SymmetricSmash

universe u

namespace SSet.SymmetricSpectrum

variable {D : Type*} [Category* D] (L : SSet.SymmetricSpectrum.{u} ⥤ D)

/-- The derived smash product `∧^L` on the stable homotopy category `SHC`, with
localization functor `L = γ : Sp_sS ⥤ D`: the total left derived functor of the smash product
`A ∧ B` of symmetric spectra (`smashFunctor`), with its comparison `γ(A) ∧^L γ(B) → γ(A ∧ B)`
(`counit`), which is an isomorphism when `A` or `B` is flat. Any two are isomorphic, by the
universal property of derived functors. The unit, the symmetry and the zero law are `leftUnitor`,
`braiding` and `trivialSmash` below.
See more: Schwede, Symmetric spectra, Theorem 3.1 (derived smash product), Remark 9.25.
Catalogue: ht-def-bousfield-class. -/
structure DerivedSmashData [L.IsLocalization stableEquivalences] extends
    HomotopicalAlgebra.DerivedSmashProduct L stableEquivalences smashFunctor.{u} where
  /-- The comparison `γ(A) ∧^L γ(B) → γ(A ∧ B)` is an isomorphism when `A` or `B` is flat. -/
  isIso_counit (A B : SSet.SymmetricSpectrum.{u}) (h : IsFlat A ∨ IsFlat B) :
    IsIso (counit.app (A, B))

namespace DerivedSmashData

variable {L} [L.IsLocalization stableEquivalences] (T : DerivedSmashData L)

/-- The derived smash product `(E, X) ↦ E ∧^L X` on `SHC`, as a functor of each entry.
See more: Schwede, Symmetric spectra, Theorem 3.1 (derived smash product).
Catalogue: ht-def-bousfield-class. -/
def smash : D ⥤ D ⥤ D :=
  Functor.curry.obj T.functor

/-- The sphere spectrum is a left unit: `S ∧^L X ≅ X`, naturally in `X`.
See more: Schwede, Symmetric spectra, Theorem 3.1 (derived smash product).
Catalogue: ht-def-bousfield-class. -/
noncomputable def leftUnitor : T.smash.obj (L.obj sphereSpectrum.{u}) ≅ 𝟭 D :=
  have : Localization.Lifting L stableEquivalences (𝟭 _ ⋙ L) (𝟭 D) := ⟨Iso.refl _⟩
  derivedObjIso T.toDerivedSmashProduct sphereSpectrum.{u}
    (fun B => T.isIso_counit _ B (Or.inl isFlat_sphereSpectrum)) (𝟭 _) (𝟭 D) unitor

/-- The symmetry isomorphism `E ∧^L X ≅ X ∧^L E`, natural in `E` and `X`.
See more: Schwede, Symmetric spectra, Theorem 3.1 (derived smash product).
Catalogue: ht-def-bousfield-class. -/
noncomputable def braiding : T.smash ≅ T.smash.flip :=
  derivedBraiding T.toDerivedSmashProduct symmetry symmetryHom_comp

/-- Smashing with the trivial spectrum is trivial: `∗ ∧^L X ≅ ∗`.
See more: Schwede, Symmetric spectra, Remark 9.25.
Catalogue: ht-def-bousfield-class. -/
noncomputable def trivialSmash (X : D) :
    (T.smash.obj (L.obj trivial.{u})).obj X ≅ L.obj trivial.{u} :=
  have := Localization.essSurj L stableEquivalences
  have h := T.isIso_counit trivial.{u} (L.objPreimage X) (Or.inl isFlat_trivial)
  (T.smash.obj (L.obj trivial.{u})).mapIso (L.objObjPreimageIso X).symm ≪≫
    @asIso _ _ _ _ (T.counit.app (trivial.{u}, L.objPreimage X)) h ≪≫ L.mapIso (zeroIso _)

/-- The class of *E-acyclic* symmetric spectra, those `X` for which the derived smash
product `E ∧^L X` is trivial in `SHC`, i.e. isomorphic there to the image `γ(∗)` of the trivial
spectrum (equivalently, all E-homology groups `E_k(X)` vanish). The class `⟨E⟩` of Remark 9.25
(Definition 9.16 of the source). `E` and `X` are arbitrary: no flatness or cofibrancy is asked.
See more: Schwede, Symmetric spectra, Remark 9.25.
Catalogue: ht-def-bousfield-class. -/
def isAcyclic (E : SSet.SymmetricSpectrum.{u}) : ObjectProperty SSet.SymmetricSpectrum.{u} :=
  fun X => Nonempty ((T.smash.obj (L.obj E)).obj (L.obj X) ≅ L.obj trivial.{u})

/-- The *Bousfield class* `⟨E⟩` of a symmetric spectrum `E`: the class of all E-acyclic spectra,
ordered by reverse inclusion. So `⟨E⟩ ≤ ⟨F⟩` iff every F-acyclic spectrum is E-acyclic, and
`⟨E⟩ = ⟨F⟩` (E and F have the same Bousfield class) iff E and F have the same acyclics.
The least class is `⟨∗⟩` (every spectrum is `∗`-acyclic) and the greatest is `⟨S⟩`.
See more: Schwede, Symmetric spectra, Remark 9.25.
Catalogue: ht-def-bousfield-class. -/
def bousfieldClass (E : SSet.SymmetricSpectrum.{u}) :
    (ObjectProperty SSet.SymmetricSpectrum.{u})ᵒᵈ :=
  OrderDual.toDual (T.isAcyclic E)

end DerivedSmashData

end SSet.SymmetricSpectrum
