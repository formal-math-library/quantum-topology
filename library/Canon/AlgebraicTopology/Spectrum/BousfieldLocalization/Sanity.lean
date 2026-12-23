import Canon.AlgebraicTopology.Spectrum.BousfieldLocalization
import Canon.AlgebraicTopology.Spectrum.Symmetric.RationalLocalization
import Canon.Lemmas.ComplementaryLemmas.StableCocycle.Nontrivial
import Mathlib.CategoryTheory.Localization.Bousfield
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing

open CategoryTheory Limits MonoidalCategory

universe u

namespace SSet.SymmetricSpectrum.DerivedSmashData

variable {D : Type*} [Category* D] {L : SSet.SymmetricSpectrum.{u} ⥤ D}
  [L.IsLocalization stableEquivalences] (T : DerivedSmashData L)

/-- The trivial spectrum `∗` is E-acyclic for every `E`. -/
theorem isAcyclic_trivial_right (E : SSet.SymmetricSpectrum.{u}) : T.isAcyclic E trivial.{u} :=
  ⟨(T.braiding.app (L.obj E)).app (L.obj trivial.{u}) ≪≫ T.trivialSmash (L.obj E)⟩

/-- E-acyclicity is invariant under stable equivalence. -/
theorem isAcyclic_iff_of_isIso (E : SSet.SymmetricSpectrum.{u}) {X Y : SSet.SymmetricSpectrum.{u}}
    (f : X ⟶ Y) [IsIso (L.map f)] : T.isAcyclic E X ↔ T.isAcyclic E Y :=
  ⟨fun ⟨e⟩ => ⟨(T.smash.obj (L.obj E)).mapIso (asIso (L.map f)).symm ≪≫ e⟩,
    fun ⟨e⟩ => ⟨(T.smash.obj (L.obj E)).mapIso (asIso (L.map f)) ≪≫ e⟩⟩

/-- The `𝕊`-equivalences are exactly the isomorphisms of `SHC`. -/
theorem equivalences_sphere_iff {A B : D} (g : A ⟶ B) :
    T.equivalences sphereSpectrum.{u} g ↔ IsIso g :=
  NatIso.isIso_map_iff T.leftUnitor g

variable (L) in
/-- `γ(∗)` is a zero object of `SHC`. -/
theorem isZero_trivial : IsZero (L.obj trivial.{u}) :=
  ComplementaryLemmas.SymmetricSmash.isZero_localization L stableEquivalences
    ComplementaryLemmas.SymmetricSmash.isZero_trivialSpectrum

/-- Every morphism is a `∗`-equivalence. -/
theorem equivalences_trivial {A B : D} (g : A ⟶ B) : T.equivalences trivial.{u} g :=
  IsZero.isIso ((isZero_trivial L).of_iso (T.trivialSmash A))
    ((isZero_trivial L).of_iso (T.trivialSmash B)) _

variable [HasZeroMorphisms D]

/-- The `∗`-local objects are exactly the zero objects of `SHC`. -/
theorem isLocal_trivial_iff (Y : D) : T.isLocal trivial.{u} Y ↔ IsZero Y := by
  constructor
  · intro h
    have := Localization.essSurj L stableEquivalences
    have he : (L.objObjPreimageIso Y).hom = 0 :=
      h _ ⟨L.objPreimage Y, ⟨T.trivialSmash _⟩, ⟨Iso.refl _⟩⟩
    refine (IsZero.iff_id_eq_zero Y).2 ?_
    rw [← (L.objObjPreimageIso Y).inv_hom_id, he, comp_zero]
  · intro hY X f _
    exact hY.eq_of_tgt _ _

/-- The sphere spectrum is not `∗`-local. -/
theorem not_isLocal_trivial_sphere : ¬T.isLocal trivial.{u} (L.obj sphereSpectrum.{u}) := fun h =>
  ComplementaryLemmas.StableCocycle.not_isZero_sphereSpectrum L ((T.isLocal_trivial_iff _).1 h)

/-- Every object of `SHC` is `𝕊`-local. -/
theorem isLocal_sphere (Y : D) : T.isLocal sphereSpectrum.{u} Y := by
  rintro X f ⟨A, ⟨e⟩, ⟨e'⟩⟩
  exact ((isZero_trivial L).of_iso
    (e'.symm ≪≫ (T.leftUnitor.app (L.obj A)).symm ≪≫ e)).eq_of_src _ _

/-- A product of E-local objects is E-local. -/
theorem isLocal_pi (E : SSet.SymmetricSpectrum.{u}) {J : Type*} (Y : J → D) [HasProduct Y]
    (h : ∀ j, T.isLocal E (Y j)) : T.isLocal E (∏ᶜ Y) := by
  intro X f hX
  refine Pi.hom_ext _ _ fun j => ?_
  rw [zero_comp]
  exact h j (f ≫ Pi.π Y j) hX

/-- The factorisation clause of `IsBousfieldLocalization` is Mathlib's
`ObjectProperty.isLocal` of the E-local objects: `a : X ⟶ Y` is an E-localization iff `Y` is
E-local and precomposition with `a` is bijective on maps into every E-local object. -/
theorem isBousfieldLocalization_iff (E : SSet.SymmetricSpectrum.{u}) {X Y : D} (a : X ⟶ Y) :
    T.IsBousfieldLocalization E a ↔ T.isLocal E Y ∧ (T.isLocal E).isLocal a := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun Z hZ => ⟨fun g g' hgg' => ?_, fun g => ?_⟩⟩
    · obtain ⟨_, _, hu⟩ := h2 hZ (a ≫ g)
      exact (hu g rfl).trans (hu g' hgg'.symm).symm
    · obtain ⟨h, hh, _⟩ := h2 hZ g
      exact ⟨h, hh⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun Z hZ g => ?_⟩
    obtain ⟨h, hh⟩ := (h2 Z hZ).2 g
    exact ⟨h, hh, fun h' hh' => (h2 Z hZ).1 (hh'.trans hh.symm)⟩

/-- The identity of an E-local object is its E-localization. -/
theorem isBousfieldLocalization_id (E : SSet.SymmetricSpectrum.{u}) {X : D}
    (hX : T.isLocal E X) : T.IsBousfieldLocalization E (𝟙 X) :=
  ⟨hX, fun _ _ g => ⟨g, Category.id_comp g, fun h hh => (Category.id_comp h).symm.trans hh⟩⟩

/-- Any map to a zero object is the `∗`-localization. -/
theorem isBousfieldLocalization_trivial {X Y : D} (hY : IsZero Y) (a : X ⟶ Y) :
    T.IsBousfieldLocalization trivial.{u} a :=
  ⟨(T.isLocal_trivial_iff Y).2 hY, fun Z hZ _ =>
    ⟨0, ((T.isLocal_trivial_iff Z).1 hZ).eq_of_tgt _ _, fun _ _ => hY.eq_of_src _ _⟩⟩

/-- An E-localization of an E-local object is an isomorphism. -/
theorem isIso_of_isBousfieldLocalization (E : SSet.SymmetricSpectrum.{u}) {X Y : D} (a : X ⟶ Y)
    (ha : T.IsBousfieldLocalization E a) (hX : T.isLocal E X) : IsIso a := by
  obtain ⟨r, hr, -⟩ := ha.existsUnique_fac hX (𝟙 X)
  exact ⟨r, hr, (ha.existsUnique_fac ha.isLocal_target a).unique
    (show a ≫ r ≫ a = a by rw [← Category.assoc, hr, Category.id_comp]) (Category.comp_id a)⟩

/-- Every `𝕊`-localization is an isomorphism. -/
theorem isIso_of_isBousfieldLocalization_sphere {X Y : D} (a : X ⟶ Y)
    (ha : T.IsBousfieldLocalization sphereSpectrum.{u} a) : IsIso a :=
  T.isIso_of_isBousfieldLocalization _ a ha (T.isLocal_sphere X)

/-- Every object of `Sp_∗` is a zero object of `SHC`. -/
theorem isZero_of_localSpectra_trivial (X : T.LocalSpectra trivial.{u}) : IsZero X.obj :=
  (T.isLocal_trivial_iff _).1 X.property

/-- The inclusion `Sp_𝕊 ⥤ SHC` is an equivalence. -/
theorem isEquivalence_localSpectra_sphere :
    (ObjectProperty.ι _ : T.LocalSpectra sphereSpectrum.{u} ⥤ D).IsEquivalence := by
  have : (ObjectProperty.ι _ : T.LocalSpectra sphereSpectrum.{u} ⥤ D).EssSurj :=
    ⟨fun Y => ⟨⟨Y, T.isLocal_sphere Y⟩, ⟨Iso.refl _⟩⟩⟩
  exact { }

/-- An isomorphism to an E-local object is an E-localization. -/
theorem isBousfieldLocalization_of_isIso (E : SSet.SymmetricSpectrum.{u}) {X Y : D} (a : X ⟶ Y)
    [IsIso a] (hY : T.isLocal E Y) : T.IsBousfieldLocalization E a :=
  ⟨hY, fun _ _ g => ⟨inv a ≫ g, IsIso.hom_inv_id_assoc a g, fun _ hh =>
    (IsIso.eq_inv_comp a).2 hh⟩⟩

/-- An object isomorphic to an E-local one is E-local. -/
theorem isLocal_of_iso (E : SSet.SymmetricSpectrum.{u}) {Y Y' : D} (φ : Y ≅ Y')
    (hY : T.isLocal E Y) : T.isLocal E Y' := fun X f hX => by
  rw [← cancel_mono φ.inv, zero_comp]
  exact hY (f ≫ φ.inv) hX

/-- An E-localization followed by an isomorphism is an E-localization. -/
theorem isBousfieldLocalization_comp_isIso (E : SSet.SymmetricSpectrum.{u}) {X Y Y' : D} (a : X ⟶ Y)
    (ha : T.IsBousfieldLocalization E a) (φ : Y ⟶ Y') [IsIso φ] :
    T.IsBousfieldLocalization E (a ≫ φ) := by
  refine ⟨T.isLocal_of_iso E (asIso φ) ha.isLocal_target, fun Z hZ g => ?_⟩
  obtain ⟨h, hh, hu⟩ := ha.existsUnique_fac hZ g
  exact ⟨inv φ ≫ h, by simpa using hh, fun h' hh' =>
    (IsIso.eq_inv_comp φ).2 (hu _ ((Category.assoc a φ h').symm.trans hh'))⟩

/-- The localization at `𝕊` is smashing. -/
theorem isSmashing_sphere : T.IsSmashing sphereSpectrum.{u} := by
  refine ⟨_, 𝟙 (L.obj sphereSpectrum.{u}),
    T.isBousfieldLocalization_id _ (T.isLocal_sphere _), fun X => ?_⟩
  have : IsIso ((T.smash.map (𝟙 (L.obj sphereSpectrum.{u}))).app X) :=
    NatIso.isIso_app_of_isIso _ X
  exact T.isBousfieldLocalization_of_isIso _ _ (T.isLocal_sphere _)

/-- The localization at `∗` (`L_∗𝕊 = ∗`) is smashing. -/
theorem isSmashing_trivial : T.IsSmashing trivial.{u} :=
  ⟨_, (isZero_trivial L).from_ _, T.isBousfieldLocalization_trivial (isZero_trivial L) _,
    fun X => T.isBousfieldLocalization_trivial ((isZero_trivial L).of_iso (T.trivialSmash X)) _⟩

/-- If the localization at `E` is smashing, then it is given by smashing with any E-localization
`η : 𝕊 ⟶ Y` of the sphere (any two are uniquely isomorphic under `𝕊`). -/
theorem isBousfieldLocalization_smash_of_isSmashing (E : SSet.SymmetricSpectrum.{u})
    (h : T.IsSmashing E) {Y : D} (η : L.obj sphereSpectrum.{u} ⟶ Y)
    (hη : T.IsBousfieldLocalization E η) (X : D) :
    T.IsBousfieldLocalization E (T.leftUnitor.inv.app X ≫ (T.smash.map η).app X) := by
  obtain ⟨Y', η', hη', hloc⟩ := h
  obtain ⟨φ, hφ, -⟩ := hη'.existsUnique_fac hη.isLocal_target η
  obtain ⟨ψ, hψ, -⟩ := hη.existsUnique_fac hη'.isLocal_target η'
  have h1 : φ ≫ ψ = 𝟙 Y' := (hη'.existsUnique_fac hη'.isLocal_target η').unique
    (by rw [← Category.assoc, hφ, hψ]) (Category.comp_id _)
  have h2 : ψ ≫ φ = 𝟙 Y := (hη.existsUnique_fac hη.isLocal_target η).unique
    (by rw [← Category.assoc, hψ, hφ]) (Category.comp_id _)
  have : IsIso φ := ⟨ψ, h1, h2⟩
  have e : T.leftUnitor.inv.app X ≫ (T.smash.map η).app X =
      (T.leftUnitor.inv.app X ≫ (T.smash.map η').app X) ≫ (T.smash.map φ).app X := by
    rw [← hφ, Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [e]
  have : IsIso ((T.smash.map φ).app X) := NatIso.isIso_app_of_isIso _ X
  exact T.isBousfieldLocalization_comp_isIso E _ (hloc X) _

/-- The localized sphere of a smashing localization is smash idempotent: every
E-localization `η : 𝕊 ⟶ Y` has `η ∧^L Y` an isomorphism. -/
theorem isIso_smash_of_isSmashing (E : SSet.SymmetricSpectrum.{u}) (h : T.IsSmashing E) {Y : D}
    (η : L.obj sphereSpectrum.{u} ⟶ Y) (hη : T.IsBousfieldLocalization E η) :
    IsIso ((T.smash.map η).app Y) :=
  have := T.isIso_of_isBousfieldLocalization E _
    (T.isBousfieldLocalization_smash_of_isSmashing E h η hη Y) hη.isLocal_target
  IsIso.of_isIso_comp_left (T.leftUnitor.inv.app Y) _

/-- If the sphere spectrum is E-local (as it is for `E = Hℤ`), the localization at `E` is smashing
only if every object is E-local. -/
theorem isLocal_of_isSmashing (E : SSet.SymmetricSpectrum.{u}) (h : T.IsSmashing E)
    (hS : T.isLocal E (L.obj sphereSpectrum.{u})) (X : D) : T.isLocal E X := by
  have hX := (T.isBousfieldLocalization_smash_of_isSmashing E h _
    (T.isBousfieldLocalization_id E hS) X).isLocal_target
  exact T.isLocal_of_iso E (T.leftUnitor.app X) hX

end SSet.SymmetricSpectrum.DerivedSmashData

namespace CategoryTheory.MonObj

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The unit (the sphere spectrum) is smash idempotent. -/
theorem isSmashIdempotent_unit : IsSmashIdempotent (𝟙_ C) :=
  ⟨by change IsIso (λ_ (𝟙_ C)).hom; infer_instance⟩

/-- The unit `ℤ` of `(ModuleCat ℤ, ⊗_ℤ, ℤ)`, with its canonical monoid
structure (multiplication the unitor `ℤ ⊗_ℤ ℤ ≅ ℤ`), is smash idempotent. -/
theorem isSmashIdempotent_unitModuleCat : IsSmashIdempotent (𝟙_ (ModuleCat.{0} ℤ)) :=
  isSmashIdempotent_unit

/-- `R` is smash idempotent iff `η ∧ R : 𝕊 ∧ R ⟶ R ∧ R` is an isomorphism. -/
theorem isSmashIdempotent_iff_isIso_one_whiskerRight (R : C) [MonObj R] :
    IsSmashIdempotent R ↔ IsIso ((MonObj.one : 𝟙_ C ⟶ R) ▷ R) := by
  have : IsIso ((MonObj.one : 𝟙_ C ⟶ R) ▷ R ≫ MonObj.mul) := by rw [MonObj.one_mul]; infer_instance
  constructor
  · intro h
    have := h.isIso_mul
    exact IsIso.of_isIso_comp_right _ (MonObj.mul : R ⊗ R ⟶ R)
  · intro _
    exact ⟨IsIso.of_isIso_comp_left ((MonObj.one : 𝟙_ C ⟶ R) ▷ R) (MonObj.mul : R ⊗ R ⟶ R)⟩

/-- The smash product `R ∧ S` of smash idempotent ring spectra is smash
idempotent. -/
theorem isSmashIdempotent_tensorObj [BraidedCategory C] (R S : C) [MonObj R] [MonObj S]
    [hR : IsSmashIdempotent R] [hS : IsSmashIdempotent S] : IsSmashIdempotent (R ⊗ S) := by
  have := hR.isIso_mul
  have := hS.isIso_mul
  have : IsIso (tensorμ R S R S) :=
    ⟨⟨tensorδ R S R S, tensorμ_tensorδ R S R S, tensorδ_tensorμ R S R S⟩⟩
  exact ⟨by rw [MonObj.tensorObj.mul_def]; infer_instance⟩

/-- The rationals as a monoid object (a ring) in `(ModuleCat ℤ, ⊗_ℤ, ℤ)`: unit `ℤ → ℚ`,
multiplication `ℚ ⊗_ℤ ℚ → ℚ`. -/
noncomputable instance ratMonObj : MonObj (ModuleCat.of ℤ ℚ) :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of ℤ ℚ)

/-- The rational numbers, that is `ℤ` localized at the empty set of primes, are smash idempotent as
a monoid object in `(ModuleCat ℤ, ⊗_ℤ, ℤ)`: `ℚ ⊗_ℤ ℚ ⟶ ℚ` is an isomorphism since `ℚ` is a
localization of `ℤ`. On `π₀` this is the example of the rational sphere in Schwede, Symmetric
spectra, Example 9.22. -/
theorem isSmashIdempotent_rat : IsSmashIdempotent (ModuleCat.of ℤ ℚ) where
  isIso_mul := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact IsLocalization.bijective_linearMap_mul' (nonZeroDivisors ℤ) ℚ

/-- The sphere spectrum localized at a set of primes is smash idempotent. For a subring
`R ⊆ ℚ` (`R = ℤ_(P)`), the localized sphere `S_R` (`SubringMooreSpectrum C R`), with a homotopy
ring structure whose unit is `ι : 𝕊 ⟶ S_R`, is smash idempotent, given the two facts about `SHC`
that Schwede uses: the `π_k = Hom(𝕊⟦k⟧, −)` jointly reflect isomorphisms (`hπ`), and for every `X`
the map `X ⟶ X_R = S_R ∧ X` is on each `π_k` a localization at the integers invertible in `R`
(`hloc`; Schwede p. 300–301, `π_*(X_R) = R ⊗ π_*X`). Proof: `π_k(S_R)` is already `R`-local, so
`π_k` of `S_R ⟶ S_R ∧ S_R` is bijective, and this map is `η ∧ S_R` up to the unitor
(`isSmashIdempotent_iff_isIso_one_whiskerRight`).
Catalogue: ht-def-smashing-idempotent-ring-spectrum. -/
theorem isSmashIdempotent_subringMooreSpectrum [Preadditive C] [HasShift C ℤ] (R : Subring ℚ)
    (M : Pretriangulated.SubringMooreSpectrum C R) [MonObj M.obj]
    (hπ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
      (∀ k : ℤ, Function.Bijective (Preadditive.rightComp ((𝟙_ C)⟦k⟧) f)) → IsIso f)
    (hloc : ∀ (X : C) (k : ℤ), IsLocalizedModule ((IsUnit.submonoid R).comap (Int.castRingHom R))
      (Preadditive.rightComp ((𝟙_ C)⟦k⟧) (M.hurewicz X)).toIntLinearMap)
    (hone : (MonObj.one : 𝟙_ C ⟶ M.obj) = M.unit) : IsSmashIdempotent M.obj := by
  rw [isSmashIdempotent_iff_isIso_one_whiskerRight, hone]
  have : IsIso (M.hurewicz M.obj) := hπ _ fun k => by
    set S := (IsUnit.submonoid R).comap (Int.castRingHom R)
    set f := (Preadditive.rightComp ((𝟙_ C)⟦k⟧) (M.hurewicz M.obj)).toIntLinearMap
    have := M.isLocalizedModule k
    have := hloc M.obj k
    have hu : ∀ s : S, Function.Bijective (fun x : (𝟙_ C)⟦k⟧ ⟶ M.obj => (s : ℤ) • x) := fun s =>
      (Module.End.isUnit_iff _).1
        (IsLocalizedModule.map_units (Preadditive.rightComp _ M.unit).toIntLinearMap s)
    have hv : ∀ s : S, Function.Injective
        (fun y : (𝟙_ C)⟦k⟧ ⟶ M.localization M.obj => (s : ℤ) • y) := fun s =>
      ((Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units f s)).1
    change Function.Bijective f
    refine ⟨fun x₁ x₂ h => ?_, fun y => ?_⟩
    · obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := S) (f := f) h
      exact (hu c).1 hc
    · obtain ⟨⟨x, c⟩, hx⟩ := IsLocalizedModule.surj S f y
      obtain ⟨m, rfl⟩ := (hu c).2 x
      refine ⟨m, hv c ?_⟩
      simp only at hx ⊢
      rw [← map_zsmul, ← hx, Submonoid.smul_def]
  have e : M.unit ▷ M.obj = (λ_ M.obj).hom ≫ M.hurewicz M.obj := by
    simp only [Pretriangulated.SubringMooreSpectrum.hurewicz, Iso.hom_inv_id_assoc]
  rw [e]
  infer_instance

end CategoryTheory.MonObj

