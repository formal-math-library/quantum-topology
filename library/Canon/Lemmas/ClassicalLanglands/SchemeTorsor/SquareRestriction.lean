import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.CommonRestriction

/-!
# Inverse images of modifications of torsors

A modification of torsors on `Y` is an isomorphism of their inverse images on some `U` over `Y`.
Along a square of bases it has an inverse image.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.restrictIsoAlong`: the inverse image of a modification.
* `AlgebraicGeometry.SchemeTorsor.ExtendsModifications`: every modification of an inverse image
  is the inverse image of one modification.
-/

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y D U V : Over B} {o : U ⟶ Y} {w : V ⟶ D}
  {g : D ⟶ Y} {h : V ⟶ U} (e : h ≫ o = w ≫ g) {P P₁ P' P₁' : SchemeTorsor G Y}

/-- The inverse image of a modification along a square of bases. -/
abbrev restrictIsoAlong (β : P.pullback o ≅ P₁.pullback o) :
    (P.pullback g).pullback w ≅ (P₁.pullback g).pullback w :=
  (MapOver.ofPullback P g).pullIso (MapOver.ofPullback P₁ g) h e β

/-- The map of inverse images of a torsor along a square of bases. -/
abbrev squareMap (P : SchemeTorsor G Y) : MapOver h ((P.pullback g).pullback w) (P.pullback o) :=
  (MapOver.ofPullback P g).restrict h e

/-- The inverse image of a modification commutes with the maps of inverse images. -/
theorem restrictIsoAlong_squareMap (β : P.pullback o ≅ P₁.pullback o) :
    (restrictIsoAlong e β).hom.hom ≫ (squareMap e P₁).hom = (squareMap e P).hom ≫ β.hom.hom :=
  MapOver.lift_hom_fst _ _ _ ((Category.id_comp h).trans (Category.comp_id h).symm)

/-- An isomorphism that commutes with the maps of inverse images is the inverse image of the
modification. -/
theorem restrictIsoAlong_eq {β : P.pullback o ≅ P₁.pullback o}
    {α : (P.pullback g).pullback w ≅ (P₁.pullback g).pullback w}
    (hα : α.hom.hom ≫ (squareMap e P₁).hom = (squareMap e P).hom ≫ β.hom.hom) :
    restrictIsoAlong e β = α :=
  Iso.ext (Hom.ext ((squareMap e P₁).isPullback.hom_ext
    ((restrictIsoAlong_squareMap e β).trans hα.symm)
    ((Hom.hom_proj _).trans (Hom.hom_proj _).symm)))

/-- Isomorphisms of torsors commute with the maps of inverse images. -/
theorem pullbackMapIso_squareMap (a : P ≅ P') :
    (pullbackMapIso w (pullbackMapIso g a)).hom.hom ≫ (squareMap e P').hom =
      (squareMap e P).hom ≫ (pullbackMapIso o a).hom.hom := by
  have h₁ : (pullbackMapIso o a).hom.hom ≫ P'.pullbackFst o = P.pullbackFst o ≫ a.hom.hom :=
    pullbackMap_fst a.hom
  have h₂ : (pullbackMapIso g a).hom.hom ≫ P'.pullbackFst g = P.pullbackFst g ≫ a.hom.hom :=
    pullbackMap_fst a.hom
  have h₃ : (pullbackMapIso w (pullbackMapIso g a)).hom.hom ≫ (P'.pullback g).pullbackFst w =
      (P.pullback g).pullbackFst w ≫ (pullbackMapIso g a).hom.hom :=
    pullbackMap_fst (pullbackMapIso g a).hom
  have hs : ∀ P : SchemeTorsor G Y, (squareMap e P).hom ≫ P.pullbackFst o =
      (P.pullback g).pullbackFst w ≫ P.pullbackFst g := fun P => MapOver.restrict_hom_fst _ _ _
  refine (P'.isPullback_pullbackFst o).hom_ext ?_ ?_
  · rw [Category.assoc, hs, Category.assoc, h₁, ← Category.assoc, h₃, Category.assoc,
      h₂, ← Category.assoc, ← hs, Category.assoc]
  · rw [Category.assoc, (squareMap e P').isPullback.w, Category.assoc, Hom.hom_proj,
      (squareMap e P).isPullback.w, ← Category.assoc, Hom.hom_proj]

/-- Inverse images of modifications commute with isomorphisms of torsors when these do. -/
theorem restrictIsoAlong_comm (β : P.pullback o ≅ P₁.pullback o)
    (β' : P'.pullback o ≅ P₁'.pullback o) (a : P ≅ P') (a₁ : P₁ ≅ P₁')
    (H : β ≪≫ pullbackMapIso o a₁ = pullbackMapIso o a ≪≫ β') :
    restrictIsoAlong e β ≪≫ pullbackMapIso w (pullbackMapIso g a₁) =
      pullbackMapIso w (pullbackMapIso g a) ≪≫ restrictIsoAlong e β' := by
  have H' : β.hom.hom ≫ (pullbackMapIso o a₁).hom.hom = (pullbackMapIso o a).hom.hom ≫ β'.hom.hom :=
    congrArg (fun i => i.hom.hom) H
  refine Iso.ext (Hom.ext ((squareMap e P₁').isPullback.hom_ext ?_
    ((Hom.hom_proj _).trans (Hom.hom_proj _).symm)))
  change ((restrictIsoAlong e β).hom.hom ≫ (pullbackMapIso w (pullbackMapIso g a₁)).hom.hom) ≫ _ =
    ((pullbackMapIso w (pullbackMapIso g a)).hom.hom ≫ (restrictIsoAlong e β').hom.hom) ≫ _
  rw [Category.assoc, pullbackMapIso_squareMap, ← Category.assoc, restrictIsoAlong_squareMap,
    Category.assoc, H', Category.assoc, restrictIsoAlong_squareMap, ← Category.assoc,
    ← Category.assoc, pullbackMapIso_squareMap]

/-- Every modification over `V` of the inverse image on `D` of a torsor on `Y` is the inverse image
of a modification over `U`, isomorphisms of modified torsors on `D` that are compatible with one on
`Y` come from `Y`, and isomorphisms on `Y` are determined over `U`. -/
structure ExtendsModifications (G : Over B) [GrpObj G] : Prop where
  exists_torsor (P : SchemeTorsor G Y) (Q : SchemeTorsor G D)
    (α : (P.pullback g).pullback w ≅ Q.pullback w) :
    ∃ (P₁ : SchemeTorsor G Y) (β : P.pullback o ≅ P₁.pullback o) (q : P₁.pullback g ≅ Q),
      restrictIsoAlong e β ≪≫ pullbackMapIso w q = α
  exists_iso {P P₁ P' P₁' : SchemeTorsor G Y} (β : P.pullback o ≅ P₁.pullback o)
    (β' : P'.pullback o ≅ P₁'.pullback o) (a : P ≅ P') (f : P₁.pullback g ≅ P₁'.pullback g) :
    restrictIsoAlong e β ≪≫ pullbackMapIso w f =
        pullbackMapIso w (pullbackMapIso g a) ≪≫ restrictIsoAlong e β' →
      ∃ a₁ : P₁ ≅ P₁', β ≪≫ pullbackMapIso o a₁ = pullbackMapIso o a ≪≫ β' ∧ pullbackMapIso g a₁ = f
  iso_ext {P P' : SchemeTorsor G Y} (a a' : P ≅ P') :
    pullbackMapIso o a = pullbackMapIso o a' → a = a'

end AlgebraicGeometry.SchemeTorsor

end
