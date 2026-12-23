/-
Every bundle for a Borel subgroup has its induced bundles.
-/
import Canon.Lemmas.ClassicalLanglands.BunBorel.InducedLift
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.ChartPresentation
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Reductive
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure
import Canon.Lemmas.ClassicalLanglands.SquareRootDet.InducedLift
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.InducedExists

/-!
# Induced bundles of Borel bundles exist

With a retraction `B → T`, both induced torsors of every family of `B`-torsors exist, so forgetting
them is surjective on objects. Hence it is an equivalence. For a reductive group in characteristic
zero a retraction exists.

## Main statements

* `HopfAlgebra.BorelTorus.exists_bunInduced_bundle_eq`.
* `HopfAlgebra.BorelTorus.isEquivalence_bunInduced_toBorel`.
* `HopfAlgebra.BorelTorus.isEquivalence_toBorel_of_isReductive`.
* `HopfAlgebra.BorelTorus.exists_bunFibreInduced_snd_eq`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands
open scoped MonObj TensorProduct

namespace HopfAlgebra.BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel} {C : Over (Spec (CommRingCat.of k))}
  (hinj : Function.Injective P.productHom) (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)

include hinj hr

/-- Every family of `B`-torsors is the bundle of one with its induced torsors. -/
theorem exists_bunInduced_bundle_eq (b : Bun C P.borelGroup) :
    ∃ a : P.BunInduced C, a.bundle = b := by
  have : LocallyOfFinitePresentation P.ambientGroup.hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
      (RingHom.finitePresentation_algebraMap.mpr
        (Algebra.FinitePresentation.of_finiteType.mp ‹_›))
  have : AddMonoid.FG X := AddGroup.fg_iff_addMonoid_fg.mp (Module.Finite.iff_addGroup_fg.mp ‹_›)
  have : LocallyOfFinitePresentation P.torusGroup.hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
      (RingHom.finitePresentation_algebraMap.mpr
        (Algebra.FinitePresentation.of_finiteType.mp inferInstance))
  have : IsAffineHom P.torusGroup.hom := inferInstanceAs (IsAffineHom
    (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k X)))))
  have : IsAffineHom P.ambientGroup.hom :=
    inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k H))))
  obtain ⟨T, t, ht, ht'⟩ :=
    SchemeTorsor.exists_induced_of_monHom (borelProjection r) b.torsor
  obtain ⟨G, g, hg, hg'⟩ := SchemeTorsor.exists_induced_of_monHom P.borelInclusion b.torsor
  exact ⟨⟨b, T, t, (inducesTorusTorsor_iff hinj hr).2 ⟨ht.trans (Category.comp_id _).symm, ht'⟩,
    G, g, ⟨hg.trans (Category.comp_id _).symm, hg'⟩⟩, rfl⟩

/-- Forgetting the induced bundles is an equivalence. -/
theorem isEquivalence_bunInduced_toBorel :
    (BunInduced.toBorel : P.BunInduced C ⥤ _).IsEquivalence where
  faithful := ⟨fun {a b} f g h => by
    obtain ⟨f₀, -, hf⟩ := existsUnique_bunInduced_lift hinj hr (BunInduced.toBorel.map g)
    exact (hf f h).trans (hf g rfl).symm⟩
  full := ⟨fun φ => (existsUnique_bunInduced_lift hinj hr φ).exists⟩
  essSurj := ⟨fun b => by
    obtain ⟨a, rfl⟩ := exists_bunInduced_bundle_eq hinj hr b
    exact ⟨a, ⟨Iso.refl _⟩⟩⟩

omit hinj hr

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)
include hG

/-- For a reductive group, forgetting the induced bundles is an equivalence with `Bun_B`. -/
theorem isEquivalence_toBorel_of_isReductive :
    (BunInduced.toBorel : P.BunInduced C ⥤ _).IsEquivalence := by
  classical
  obtain ⟨deg, hdeg, -⟩ := P.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨r, hr⟩ := P.exists_torusRetraction hinj hdeg
  exact isEquivalence_bunInduced_toBorel hinj hr

/-- For a reductive group every object of `Bun_{N,F}` lies under one with induced bundles. -/
theorem exists_bunFibreInduced_snd_eq {F : SchemeTorsor P.torusGroup C}
    (y : P.BunFixedTorus C F) : ∃ x : P.BunFibreInduced F, x.snd = y := by
  classical
  obtain ⟨deg, hdeg, -⟩ := P.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨r, hr⟩ := P.exists_torusRetraction hinj hdeg
  obtain ⟨a, ha⟩ := exists_bunInduced_bundle_eq hinj hr y.bundle
  exact ⟨⟨a, y, eqToIso ha⟩, rfl⟩

end HopfAlgebra.BorelTorus

end
