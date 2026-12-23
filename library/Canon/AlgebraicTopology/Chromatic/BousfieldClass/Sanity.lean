import Canon.AlgebraicTopology.Chromatic.BousfieldClass
import Canon.Lemmas.ComplementaryLemmas.StableCocycle.Nontrivial
import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.DerivedExists

namespace SSet.SymmetricSpectrum.DerivedSmashData

open CategoryTheory ComplementaryLemmas.SymmetricSmash

universe u

variable {D : Type*} [Category* D] {L : SSet.SymmetricSpectrum.{u} ⥤ D}
  [L.IsLocalization stableEquivalences] (T : DerivedSmashData L)

variable (L) in
/-- The derived smash product exists: it is the smash product of projective resolutions. -/
theorem nonempty_derivedSmashData : Nonempty (DerivedSmashData L) :=
  ⟨⟨derivedSmashProduct L, isIso_counit_derivedSmashProduct L⟩⟩

/-- Any two derived smash products are isomorphic, as functors of both entries. -/
theorem nonempty_smash_iso (T' : DerivedSmashData L) : Nonempty (T.smash ≅ T'.smash) :=
  have := T.isLeftDerivedFunctor
  have := T'.isLeftDerivedFunctor
  ⟨Functor.curry.mapIso (Functor.leftDerivedUnique T'.functor T.functor T.counit T'.counit
    (stableEquivalences.prod stableEquivalences))⟩

/-- So the acyclic spectra do not depend on the chosen derived smash product. -/
theorem isAcyclic_eq (T' : DerivedSmashData L) (E : SSet.SymmetricSpectrum.{u}) :
    T.isAcyclic E = T'.isAcyclic E := by
  obtain ⟨e⟩ := T.nonempty_smash_iso T'
  ext X
  let i := (e.app (L.obj E)).app (L.obj X)
  exact ⟨fun ⟨f⟩ => ⟨i.symm ≪≫ f⟩, fun ⟨f⟩ => ⟨i ≪≫ f⟩⟩

/-- For a flat spectrum `A`, the spectrum `X` is `A`-acyclic exactly when the smash product `A ∧ X`
of symmetric spectra is trivial in `SHC`. -/
theorem isAcyclic_iff_of_isFlat {A : SSet.SymmetricSpectrum.{u}} (hA : IsFlat A)
    (X : SSet.SymmetricSpectrum.{u}) :
    T.isAcyclic A X ↔ Nonempty (L.obj (SSet.SymmetricSpectrum.smash A X) ≅ L.obj trivial.{u}) := by
  have h := T.isIso_counit A X (Or.inl hA)
  let i := @asIso _ _ _ _ (T.counit.app (A, X)) h
  exact ⟨fun ⟨f⟩ => ⟨i.symm ≪≫ f⟩, fun ⟨f⟩ => ⟨i ≪≫ f⟩⟩

/-- Every symmetric spectrum is `∗`-acyclic. -/
theorem isAcyclic_trivial (X : SSet.SymmetricSpectrum.{u}) : T.isAcyclic trivial.{u} X :=
  ⟨T.trivialSmash (L.obj X)⟩

/-- The `S`-acyclic spectra are exactly those trivial in `SHC`. -/
theorem isAcyclic_sphere_iff (X : SSet.SymmetricSpectrum.{u}) :
    T.isAcyclic sphereSpectrum.{u} X ↔ Nonempty (L.obj X ≅ L.obj trivial.{u}) :=
  ⟨fun ⟨e⟩ => ⟨(T.leftUnitor.app (L.obj X)).symm ≪≫ e⟩,
    fun ⟨e⟩ => ⟨T.leftUnitor.app (L.obj X) ≪≫ e⟩⟩

/-- The Bousfield class of the trivial spectrum is the smallest: `⟨∗⟩ ≤ ⟨E⟩`. -/
theorem bousfieldClass_trivial_le (E : SSet.SymmetricSpectrum.{u}) :
    T.bousfieldClass trivial.{u} ≤ T.bousfieldClass E := by
  intro X _
  exact ⟨T.trivialSmash (L.obj X)⟩

/-- The Bousfield class of the sphere spectrum is the largest: `⟨E⟩ ≤ ⟨S⟩`. -/
theorem bousfieldClass_le_sphere (E : SSet.SymmetricSpectrum.{u}) :
    T.bousfieldClass E ≤ T.bousfieldClass sphereSpectrum.{u} := by
  rintro X ⟨e⟩
  exact ⟨(T.smash.obj (L.obj E)).mapIso ((T.leftUnitor.app (L.obj X)).symm ≪≫ e) ≪≫
    ((T.braiding.app _).app _ ≪≫ T.trivialSmash _)⟩

/-- The sphere spectrum is not `S`-acyclic, so `⟨∗⟩ < ⟨S⟩`. -/
theorem bousfieldClass_trivial_lt_sphere :
    T.bousfieldClass trivial.{u} < T.bousfieldClass sphereSpectrum.{u} :=
  lt_of_le_not_ge (T.bousfieldClass_trivial_le _) fun h =>
    ComplementaryLemmas.StableCocycle.not_nonempty_iso_trivial L
      ((T.isAcyclic_sphere_iff _).1 (h _ (T.isAcyclic_trivial _)))

end SSet.SymmetricSpectrum.DerivedSmashData
