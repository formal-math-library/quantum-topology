/-
Localizations after an isomorphism of the source.
-/
import Canon.Lemmas.InfinityCat.LocalizationRestriction

/-!
# Localizations after an isomorphism of the source

Restriction along an isomorphism of simplicial sets is an isomorphism of the complexes of maps,
so a localization composed with an isomorphism of the source is a localization at the
corresponding class.

## Main results

* `InfinityCat.isLocalizationAt_iso_precomp`
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

variable {A X L : SSet.{u}}

/-- An object is in the essential image of a functor followed by an equivalence exactly when the
inverse of the equivalence carries it into the essential image of the functor. -/
theorem essImage_comp_equivalence_iff {C D D' : Type*} [Category C] [Category D] [Category D']
    (F : C ⥤ D) (Φ : D ≌ D') (y : D') :
    (F ⋙ Φ.functor).essImage y ↔ F.essImage (Φ.inverse.obj y) :=
  ⟨fun ⟨x, ⟨m⟩⟩ => ⟨x, ⟨Φ.unitIso.app _ ≪≫ Φ.inverse.mapIso m⟩⟩,
    fun ⟨x, ⟨m⟩⟩ => ⟨x, ⟨Φ.functor.mapIso m ≪≫ Φ.counitIso.app y⟩⟩⟩

/-- A localization composed with an isomorphism of the source is a localization. -/
theorem isLocalizationAt_iso_precomp {S : X _⦋1⦌ → Prop} {i : X ⟶ L} (e : A ≅ X)
    (hi : IsLocalizationAt S i) :
    IsLocalizationAt (fun a : A _⦋1⦌ => S (e.hom.app _ a)) (e.hom ≫ i) := by
  refine ⟨fun a ha => hi.1 _ ha, fun E hE => ?_⟩
  obtain ⟨hfull, hfaith, hess⟩ := hi.2 E hE
  have hmap : (hoFunctor.map ((pre (e.hom ≫ i)).app E)).toFunctor =
      (hoFunctor.map ((pre i).app E)).toFunctor ⋙
        (hoFunctor.map ((pre e.hom).app E)).toFunctor := by
    rw [MonoidalClosed.pre_map, NatTrans.comp_app, Functor.map_comp]
    rfl
  let P := Cat.equivOfIso (hoFunctor.mapIso
    (show (ihom X).obj E ≅ (ihom A).obj E from
      { hom := (pre e.hom).app E
        inv := (pre e.inv).app E
        hom_inv_id := by
          rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e.inv_hom_id, MonoidalClosed.pre_id]
          rfl
        inv_hom_id := by
          rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e.hom_inv_id, MonoidalClosed.pre_id]
          rfl }))
  refine ⟨hmap ▸ (inferInstance : ((hoFunctor.map ((pre i).app E)).toFunctor ⋙ P.functor).Full),
    hmap ▸ (inferInstance : ((hoFunctor.map ((pre i).app E)).toFunctor ⋙ P.functor).Faithful),
    fun G => ?_⟩
  have hG : ∀ a, S a ↔ S (e.hom.app _ (e.inv.app _ a)) := fun a => by
    rw [show e.hom.app _ (e.inv.app _ a) = a from
      ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id _) a]
  have hval : ∀ a : X _⦋1⦌, (homOfVertex (((pre e.inv).app E).app _ G)).app _ a =
      (homOfVertex G).app _ (e.inv.app _ a) := fun a => by
    rw [homOfVertex_pre_app_vertex]
    rfl
  have hstep : (hoFunctor.map ((pre (e.hom ≫ i)).app E)).toFunctor.essImage (hoObj G) ↔
      (hoFunctor.map ((pre i).app E)).toFunctor.essImage (hoObj (((pre e.inv).app E).app _ G)) := by
    rw [hmap]
    exact essImage_comp_equivalence_iff _ P (hoObj G)
  rw [hstep, hess]
  refine ⟨fun h a ha => ?_, fun h a ha => ?_⟩
  · have := h _ ha
    rwa [hval, show e.inv.app _ (e.hom.app _ a) = a from
      ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id _) a] at this
  · rw [hval]
    exact h _ ((hG a).1 ha)

end InfinityCat

end
