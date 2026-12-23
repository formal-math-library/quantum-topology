import Canon.Lemmas.Algebra.Homology.AlternatingCech.Augmentation
import Canon.Lemmas.Algebra.Homology.AlternatingCech.MapIso

/-!
# Additive functors respect the augmentation of an alternating Čech complex

The comparison isomorphism of an additive functor with the alternating Čech complex carries the
image of the augmentation to the augmentation of the image system.

## Main results

* `CategoryTheory.AlternatingCech.map_augmentation_mapTotalIso`
-/

noncomputable section

open CategoryTheory Limits

universe w v v' u u'

namespace CategoryTheory.AlternatingCech

variable {ι : Type w} [LinearOrder ι] [Fintype ι] {A : Type u} [Category.{v} A] [Preadditive A]
  [HasFiniteProducts A] {B : Type u'} [Category.{v'} B] [Preadditive B] [HasFiniteProducts B]
  (F : A ⥤ B) [F.Additive]
  [∀ (G : Finset ι ⥤ CochainComplex A ℤ) (n : ℤ), PreservesLimit
    (Discrete.functor fun s : ↥(nonemptyFamily ι) ↦ (G.obj s.1).X (n + 1 - (s.1.card : ℤ))) F]
  (G : Finset ι ⥤ CochainComplex A ℤ)

/-- An additive functor carries the augmentation to the augmentation. -/
theorem map_augmentation_mapTotalIso :
    (F.mapHomologicalComplex (.up ℤ)).map (augmentation G) ≫
        (mapTotalIso F (isUpperFamily_nonemptyFamily ι) G).hom =
      augmentation (G ⋙ F.mapHomologicalComplex (.up ℤ)) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ hom_ext fun s _ p _ ↦ ?_
  change (F.map (augHom G n) ≫ (mapObjIso F _ G n).hom) ≫ _ =
    augHom (G ⋙ F.mapHomologicalComplex (.up ℤ)) n ≫ _
  rw [Category.assoc, mapObjIso_hom_proj, augHom_proj]
  erw [← F.map_comp, augHom_proj]
  by_cases h : s.card = 1 ∧ p = n
  · obtain ⟨hc, rfl⟩ := h
    rw [augComp_of_card_one G hc, augComp_of_card_one _ hc]
    rfl
  · rw [augComp_eq_zero G h, augComp_eq_zero _ h, F.map_zero]
    rfl

end CategoryTheory.AlternatingCech
