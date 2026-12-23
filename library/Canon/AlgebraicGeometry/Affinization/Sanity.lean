import Canon.AlgebraicGeometry.Affinization
import Canon.Lemmas.AlgebraicGeometry.PuncturedPlane
import Canon.Skein.Cluster.Ensemble.Seed

/-!
# Tests for the affine closure of a scheme

The affine closure `Y.affinization` is an affine scheme with the same regular functions as `Y`,
and the canonical morphism `Y.toSpecΓ` from `Y` to it is the universal morphism from `Y` to an
affine scheme.  It is an isomorphism exactly when `Y` is affine; so the affine closure of `Spec R`
is `Spec R`, nilpotent functions included.  The affine closure of the punctured plane `ℂ² − {0}`
is the plane `ℂ²`, the canonical morphism being the inclusion, which is not an isomorphism.  The
disjoint union of countably many copies of `Spec ℤ` is not isomorphic to its affine closure
either.  The notion agrees with `Scheme.affineClosure` of the cluster ensemble file.
-/

namespace AlgebraicGeometry.Scheme

open CategoryTheory Opposite

universe u

/-- The affine closure is the scheme `Scheme.affineClosure` of the cluster ensemble file. -/
theorem affinization_eq_affineClosure (Y : Scheme.{u}) : Y.affinization = Y.affineClosure :=
  rfl

/-- The affine closure of a scheme is an affine scheme. -/
instance isAffine_affinization (Y : Scheme.{u}) : IsAffine Y.affinization :=
  isAffine_Spec _

/-- The canonical morphism from `Y` to its affine closure induces an isomorphism on rings of
regular functions: the affine closure has the same regular functions as `Y`. -/
theorem isIso_appTop_toSpecΓ (Y : Scheme.{u}) :
    IsIso (Y.toSpecΓ : Y ⟶ Y.affinization).appTop := by
  have h : IsIso Y.toSpecΓ.appTop := by
    rw [Scheme.toSpecΓ_appTop]
    infer_instance
  exact h

/-- Universal property of the affine closure: a morphism from `Y` to the spectrum of a ring
factors through the canonical morphism to the affine closure in exactly one way. -/
theorem existsUnique_toSpecΓ_comp (Y : Scheme.{u}) (R : CommRingCat.{u}) (f : Y ⟶ Spec R) :
    ∃! g : Y.affinization ⟶ Spec R, Y.toSpecΓ ≫ g = f := by
  have key : ∃! g : Spec Γ(Y, ⊤) ⟶ Spec R, Y.toSpecΓ ≫ g = f := by
    refine ⟨Spec.map ((ΓSpec.adjunction.homEquiv Y (op R)).symm f).unop, ?_, ?_⟩
    · have := (ΓSpec.adjunction.homEquiv Y (op R)).apply_symm_apply f
      rw [Adjunction.homEquiv_unit] at this
      exact this
    · intro g hg
      obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = g := ⟨_, Spec.map_preimage _⟩
      congr 1
      have h1 : (ΓSpec.adjunction.homEquiv Y (op R)) (Quiver.Hom.op φ) = f := hg
      exact congrArg Quiver.Hom.unop ((Equiv.eq_symm_apply _).mpr h1)
  exact key

/-- Universal property of the affine closure: a morphism from `Y` to an affine scheme factors
through the canonical morphism to the affine closure in exactly one way. -/
theorem existsUnique_toSpecΓ_comp_of_isAffine (Y Z : Scheme.{u}) [IsAffine Z] (f : Y ⟶ Z) :
    ∃! g : Y.affinization ⟶ Z, Y.toSpecΓ ≫ g = f := by
  obtain ⟨g, hg, hu⟩ := existsUnique_toSpecΓ_comp Y _ (f ≫ Z.isoSpec.hom)
  refine ⟨g ≫ Z.isoSpec.inv, ?_, ?_⟩
  · calc Y.toSpecΓ ≫ g ≫ Z.isoSpec.inv = (Y.toSpecΓ ≫ g) ≫ Z.isoSpec.inv :=
          (Category.assoc _ _ _).symm
      _ = (f ≫ Z.isoSpec.hom) ≫ Z.isoSpec.inv := congrArg (· ≫ Z.isoSpec.inv) hg
      _ = f := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · intro g' hg'
    have h1 : Y.toSpecΓ ≫ g' ≫ Z.isoSpec.hom = f ≫ Z.isoSpec.hom :=
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Z.isoSpec.hom) hg'))
    calc g' = (g' ≫ Z.isoSpec.hom) ≫ Z.isoSpec.inv := by
          rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = g ≫ Z.isoSpec.inv := congrArg (· ≫ Z.isoSpec.inv) (hu _ h1)

/-- The canonical morphism from `Y` to its affine closure is an isomorphism exactly when `Y` is
affine. -/
theorem isIso_toSpecΓ_iff_isAffine (Y : Scheme.{u}) :
    IsIso (Y.toSpecΓ : Y ⟶ Y.affinization) ↔ IsAffine Y :=
  ⟨fun h => ⟨h⟩, fun h => h.affine⟩

/-- A scheme that is isomorphic to its affine closure is affine. -/
theorem isAffine_of_iso_affinization (Y : Scheme.{u}) (e : Y ≅ Y.affinization) : IsAffine Y :=
  IsAffine.of_isIso e.hom

/-- The affine closure of the affine scheme `Spec R` is `Spec R`. -/
theorem nonempty_affinization_spec_iso (R : CommRingCat.{u}) :
    Nonempty ((Spec R).affinization ≅ Spec R) :=
  ⟨(Spec R).isoSpec.symm⟩

/-- Taking the affine closure twice gives nothing new. -/
theorem nonempty_affinization_affinization_iso (Y : Scheme.{u}) :
    Nonempty (Y.affinization.affinization ≅ Y.affinization) :=
  nonempty_affinization_spec_iso _

/-- The affine closure of `Spec ℤ` has a point. -/
theorem nonempty_affinization_spec_int : Nonempty ↥(Spec (CommRingCat.of ℤ)).affinization :=
  (nonempty_affinization_spec_iso (CommRingCat.of ℤ)).elim fun e => nonempty_spec_int.map e.inv

/-- The affine closure keeps nilpotent functions: that of the spectrum of the dual numbers
`ℤ[ε]` is not a reduced scheme. -/
theorem not_isReduced_affinization_dualNumber :
    ¬ IsReduced (Spec (CommRingCat.of (DualNumber ℤ))).affinization := by
  intro h
  obtain ⟨e⟩ := nonempty_affinization_spec_iso (CommRingCat.of (DualNumber ℤ))
  have : IsReduced (Spec (CommRingCat.of (DualNumber ℤ))) := isReduced_of_isOpenImmersion e.inv
  exact not_isReduced_dualNumber_int ((affine_isReduced_iff _).mp this)

/-- The affine closure of the punctured plane `ℂ² − {0}` is the plane `ℂ²`, and the canonical
morphism to the affine closure is the inclusion of the punctured plane in the plane. -/
theorem exists_affinization_puncturedPlane_iso :
    ∃ e : puncturedPlane.affinization ≅ Spec planeRing,
      (puncturedPlane.toSpecΓ ≫ e.hom : puncturedPlane ⟶ Spec planeRing) =
        puncturedPlaneOpens.ι := by
  have h1 : IsIso (Spec.map puncturedPlaneOpens.ι.appTop) := by
    have := isIso_appTop_ι_puncturedPlane
    infer_instance
  refine ⟨@asIso _ _ _ _ (Spec.map puncturedPlaneOpens.ι.appTop) h1 ≪≫
    (Spec planeRing).isoSpec.symm, ?_⟩
  have hnat := Scheme.toSpecΓ_naturality puncturedPlaneOpens.ι
  change puncturedPlaneOpens.toScheme.toSpecΓ ≫ Spec.map puncturedPlaneOpens.ι.appTop ≫
    (Spec planeRing).isoSpec.inv = puncturedPlaneOpens.ι
  rw [← Category.assoc, ← hnat, Category.assoc, Scheme.toSpecΓ_isoSpec_inv, Category.comp_id]

/-- The canonical morphism from the punctured plane to its affine closure is not an
isomorphism: the plane has one more point, the origin. -/
theorem not_isIso_toSpecΓ_puncturedPlane :
    ¬ IsIso (puncturedPlane.toSpecΓ : puncturedPlane ⟶ puncturedPlane.affinization) := by
  intro h
  obtain ⟨e, he⟩ := exists_affinization_puncturedPlane_iso
  have h2 : IsIso puncturedPlaneOpens.ι := by
    rw [← he]
    exact IsIso.comp_isIso' h e.isIso_hom
  exact not_surjective_ι_puncturedPlane
    (ConcreteCategory.bijective_of_isIso (Scheme.forgetToTop.map puncturedPlaneOpens.ι)).2

/-- The punctured plane is not an affine scheme. -/
theorem not_isAffine_puncturedPlane : ¬ IsAffine puncturedPlane := fun h =>
  not_isIso_toSpecΓ_puncturedPlane ((isIso_toSpecΓ_iff_isAffine _).mpr h)

/-- The disjoint union of countably many copies of `Spec ℤ` is not isomorphic to its affine
closure, which is quasi-compact. -/
theorem not_nonempty_iso_affinization_countableCopiesSpecInt :
    ¬ Nonempty (countableCopiesSpecInt ≅ countableCopiesSpecInt.affinization) := fun ⟨e⟩ =>
  not_isAffine_countableCopiesSpecInt (isAffine_of_iso_affinization _ e)

end AlgebraicGeometry.Scheme
