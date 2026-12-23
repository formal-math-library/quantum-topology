import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.CoherentNerve.FibrantObjects

/-!
# Localisations restricted to the objects with injectively fibrant values

Every object is replaced, functorially, by one with an injectively fibrant value.  So a
localisation at the levelwise weak equivalences restricts to one on the objects with injectively
fibrant values.

## Main results

* `CobordismGeneral.Models.FibrantObj.isLocalizationAt_ι_comp`.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismGeneral.Models.FibrantObj

variable {A : Type (u + 1)} [Category.{u} A] {E : Type} [SmallCategory E] {U : A ⥤ E ⥤ SSet.{u}}
  [U.Full] [U.Faithful]

/-- The map of replacements of a morphism. -/
def replacementMap (hU : IsKanSaturated U) {a b : A} (f : a ⟶ b) :
    replacement hU a ⟶ replacement hU b :=
  U.preimage ((replacementIso hU a).hom ≫ Canon.InjectiveReplacement.map (U.map f) ≫
    (replacementIso hU b).inv)

/-- The constant families are natural. -/
theorem toReplacement_naturality (hU : IsKanSaturated U) {a b : A} (f : a ⟶ b) :
    f ≫ toReplacement hU b = toReplacement hU a ≫ replacementMap hU f := by
  apply U.map_injective
  rw [U.map_comp, U.map_comp, toReplacement, toReplacement, replacementMap, U.map_preimage,
    U.map_preimage, U.map_preimage, Category.assoc, Iso.inv_hom_id_assoc,
    reassoc_of% Canon.InjectiveReplacement.unit_map (U.map f)]

/-- The replacement of the objects by ones with injectively fibrant values. -/
def replace (hU : IsKanSaturated U) : A ⥤ FibrantObj U where
  obj a := ⟨replacement hU a, isInjectivelyFibrant_of_iso (replacementIso hU a).symm
    (Canon.InjectiveReplacement.isInjectivelyFibrant (hU.kan a))⟩
  map f := replacementMap hU f
  map_id a := U.map_injective (by
    rw [replacementMap, U.map_preimage, U.map_id, Canon.InjectiveReplacement.map_id,
      Category.id_comp, Iso.hom_inv_id]
    exact (U.map_id _).symm)
  map_comp {a b c} f g := U.map_injective (by
    refine Eq.trans ?_ (U.map_comp (replacementMap hU f) (replacementMap hU g)).symm
    rw [replacementMap, replacementMap, replacementMap, U.map_preimage, U.map_preimage,
      U.map_preimage, U.map_comp, Canon.InjectiveReplacement.map_comp]
    simp)

/-- A localisation at the levelwise weak equivalences restricts to one on the objects with
injectively fibrant values. -/
theorem isLocalizationAt_ι_comp (hU : IsKanSaturated U) {C : SSet.{u + 1}} [SSet.Quasicategory C]
    {L : nerve A ⟶ C}
    (hL : SSet.IsLocalizationAt (InfinityCat.nerveEdges (diagramEquivalences U)) L) :
    SSet.IsLocalizationAt (InfinityCat.nerveEdges (diagramEquivalences (ι U ⋙ U)))
      (nerveMap (ι U) ≫ L) := by
  refine InfinityCat.isLocalizationAt_nerveMap_comp_of_deformation hL (ι U) (replace hU)
    (fun _ _ _ h => h) (fun a b f hf j => ?_)
    { app := fun X => toReplacement hU X.obj
      naturality := fun X Y f => toReplacement_naturality hU ((ι U).map f) }
    (fun X => toReplacement_mem hU X.obj)
    { app := fun a => toReplacement hU a
      naturality := fun _ _ f => toReplacement_naturality hU f } (toReplacement_mem hU)
  refine IsWeakEquivalence.of_comp_left (toReplacement_mem hU a j) ?_
  have h := congrArg (fun g => (U.map g).app j) (toReplacement_naturality hU f)
  simp only [U.map_comp, NatTrans.comp_app] at h
  exact (congrArg IsWeakEquivalence h).mp ((hf j).comp (toReplacement_mem hU b j))

end CobordismGeneral.Models.FibrantObj
