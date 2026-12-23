import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.CommonRestriction

/-!
# Isomorphisms of inverse images on smaller parts

An isomorphism of the inverse images of two torsors on a part of their base restricts to every
smaller part.  This commutes with isomorphisms of the torsors and with the identification of
torsors that restrict to one.

## Main definitions and results

* `AlgebraicGeometry.SchemeTorsor.restrictPart`: the restriction.
* `AlgebraicGeometry.SchemeTorsor.restrictPart_comm`, `restrictPart_compare`
-/

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y U V : Over B} {o : U ⟶ Y} {v : V ⟶ Y}
  {h : V ⟶ U} (e : h ≫ o = v) {P P₁ P' P₁' : SchemeTorsor G Y}

/-- The map of inverse images on a smaller part. -/
abbrev partMap (P : SchemeTorsor G Y) : MapOver h (P.pullback v) (P.pullback o) :=
  (MapOver.idMap P rfl).restrict h (e.trans (Category.comp_id v).symm)

theorem partMap_fst (P : SchemeTorsor G Y) :
    (partMap e P).hom ≫ P.pullbackFst o = P.pullbackFst v :=
  (MapOver.restrict_hom_fst _ _ _).trans (Category.comp_id _)

/-- The restriction of an isomorphism of inverse images to a smaller part. -/
abbrev restrictPart (β : P.pullback o ≅ P₁.pullback o) : P.pullback v ≅ P₁.pullback v :=
  (MapOver.idMap P rfl).pullIso (MapOver.idMap P₁ rfl) h (e.trans (Category.comp_id v).symm) β

/-- It commutes with the maps of inverse images. -/
theorem restrictPart_partMap (β : P.pullback o ≅ P₁.pullback o) :
    (restrictPart e β).hom.hom ≫ (partMap e P₁).hom = (partMap e P).hom ≫ β.hom.hom :=
  MapOver.lift_hom_fst _ _ _ ((Category.id_comp h).trans (Category.comp_id h).symm)

/-- It is the only isomorphism that does. -/
theorem eq_restrictPart {β : P.pullback o ≅ P₁.pullback o} {α : P.pullback v ≅ P₁.pullback v}
    (hα : α.hom.hom ≫ (partMap e P₁).hom = (partMap e P).hom ≫ β.hom.hom) : α = restrictPart e β :=
  Iso.ext (Hom.ext ((partMap e P₁).isPullback.hom_ext (hα.trans (restrictPart_partMap e β).symm)
    ((Hom.hom_proj _).trans (Hom.hom_proj _).symm)))

/-- Isomorphisms of torsors commute with the maps of inverse images. -/
theorem pullbackMapIso_partMap (a : P ≅ P') :
    (pullbackMapIso v a).hom.hom ≫ (partMap e P').hom =
      (partMap e P).hom ≫ (pullbackMapIso o a).hom.hom := by
  have hv : (pullbackMapIso v a).hom.hom ≫ P'.pullbackFst v = P.pullbackFst v ≫ a.hom.hom :=
    pullbackMap_fst a.hom
  have ho : (pullbackMapIso o a).hom.hom ≫ P'.pullbackFst o = P.pullbackFst o ≫ a.hom.hom :=
    pullbackMap_fst a.hom
  refine (P'.isPullback_pullbackFst o).hom_ext ?_ ?_
  · rw [Category.assoc, partMap_fst, hv, Category.assoc, ho, ← Category.assoc, partMap_fst]
  · rw [Category.assoc, (partMap e P').isPullback.w, ← Category.assoc, Hom.hom_proj, Category.assoc,
      Hom.hom_proj, (partMap e P).isPullback.w]

/-- Restrictions commute with isomorphisms of torsors when the isomorphisms of inverse images
do. -/
theorem restrictPart_comm (β : P.pullback o ≅ P₁.pullback o) (β' : P'.pullback o ≅ P₁'.pullback o)
    (a : P ≅ P') (a₁ : P₁ ≅ P₁') (H : β ≪≫ pullbackMapIso o a₁ = pullbackMapIso o a ≪≫ β') :
    restrictPart e β ≪≫ pullbackMapIso v a₁ = pullbackMapIso v a ≪≫ restrictPart e β' := by
  have H' : β.hom.hom ≫ (pullbackMapIso o a₁).hom.hom = (pullbackMapIso o a).hom.hom ≫ β'.hom.hom :=
    congrArg (fun i => i.hom.hom) H
  refine Iso.ext (Hom.ext ((partMap e P₁').isPullback.hom_ext ?_
    ((Hom.hom_proj _).trans (Hom.hom_proj _).symm)))
  change ((restrictPart e β).hom.hom ≫ (pullbackMapIso v a₁).hom.hom) ≫ _ =
    ((pullbackMapIso v a).hom.hom ≫ (restrictPart e β').hom.hom) ≫ _
  rw [Category.assoc, pullbackMapIso_partMap, ← Category.assoc, restrictPart_partMap,
    Category.assoc, H', Category.assoc, restrictPart_partMap, ← Category.assoc, ← Category.assoc,
    pullbackMapIso_partMap]

variable {T : SchemeTorsor G U} {T' : SchemeTorsor G V}

/-- The restriction of the identification of two torsors that restrict to one is theirs. -/
theorem restrictPart_compare (s : MapOver o T P) (t : MapOver o T P₁) (r : MapOver h T' T)
    {s' : MapOver v T' P} {t' : MapOver v T' P₁} (hs : r.hom ≫ s.hom = s'.hom)
    (ht : r.hom ≫ t.hom = t'.hom) : s'.compare t' = restrictPart e (s.compare t) := by
  have key : ∀ {P : SchemeTorsor G Y} (s : MapOver o T P) (s' : MapOver v T' P),
      r.hom ≫ s.hom = s'.hom → s'.toPullback.hom.hom ≫ (partMap e P).hom =
        r.hom ≫ s.toPullback.hom.hom := fun {P} s s' hs => by
    have h₂ : s.toPullback.hom.hom ≫ P.pullbackFst o = s.hom := isoPullback_hom_fst _ _ _
    have h₃ : s'.toPullback.hom.hom ≫ P.pullbackFst v = s'.hom := isoPullback_hom_fst _ _ _
    refine (P.isPullback_pullbackFst o).hom_ext ?_ ?_
    · rw [Category.assoc, partMap_fst, h₃, Category.assoc, h₂, hs]
    · rw [Category.assoc, (partMap e P).isPullback.w, ← Category.assoc, Hom.hom_proj,
        Category.assoc, Hom.hom_proj, r.isPullback.w]
  refine eq_restrictPart e ?_
  have : IsIso s'.toPullback.hom.hom := ⟨s'.toPullback.inv.hom,
    congrArg Hom.hom s'.toPullback.hom_inv_id, congrArg Hom.hom s'.toPullback.inv_hom_id⟩
  rw [← cancel_epi s'.toPullback.hom.hom]
  have h₁ : s'.toPullback.hom.hom ≫ (s'.compare t').hom.hom = t'.toPullback.hom.hom :=
    congrArg (fun i => i.hom.hom) (Iso.self_symm_id_assoc s'.toPullback t'.toPullback)
  have h₂ : s.toPullback.hom.hom ≫ (s.compare t).hom.hom = t.toPullback.hom.hom :=
    congrArg (fun i => i.hom.hom) (Iso.self_symm_id_assoc s.toPullback t.toPullback)
  rw [← Category.assoc, h₁, key t t' ht, ← Category.assoc, key s s' hs, Category.assoc, h₂]

/-- Identifications of torsors that restrict to one compose. -/
theorem MapOver.compare_trans {P₂ : SchemeTorsor G Y} (s : MapOver o T P) (t : MapOver o T P₁)
    (r : MapOver o T P₂) : s.compare t ≪≫ t.compare r = s.compare r := by
  rw [compare, compare, Iso.trans_assoc, Iso.self_symm_id_assoc]

end AlgebraicGeometry.SchemeTorsor

end
