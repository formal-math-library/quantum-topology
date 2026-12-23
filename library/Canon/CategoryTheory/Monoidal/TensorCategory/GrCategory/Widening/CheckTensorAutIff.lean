import Canon.CategoryTheory.Monoidal.TensorCategory.GrCategory


universe v u

namespace GrCategoryCheck

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

theorem isTensorAutoequivalence_iff (C : Type u) [Category.{v} C] [MonoidalCategory C]
    (F : LaxMonoidalFunctor C C) :
    LaxMonoidalFunctor.isTensorAutoequivalence C F ↔
      LaxMonoidalFunctor.isStrong C F ∧ F.toFunctor.IsEquivalence := by
  have under : ∀ {A B : LaxMonoidalFunctor C C}, (A ≅ B) →
      Nonempty (A.toFunctor ≅ B.toFunctor) := fun E =>
    ⟨{ hom := E.hom.hom
       inv := E.inv.hom
       hom_inv_id := by rw [← LaxMonoidalFunctor.comp_hom, E.hom_inv_id]; rfl
       inv_hom_id := by rw [← LaxMonoidalFunctor.comp_hom, E.inv_hom_id]; rfl }⟩
  constructor
  · rintro ⟨h, hu⟩
    refine ⟨h, ?_⟩
    obtain ⟨b, hb₁, hb₂⟩ := isUnit_iff_exists.1 hu
    set X : (LaxMonoidalFunctor.isStrong C).FullSubcategory := ⟨F, h⟩ with hX
    set Y := (fromSkeleton _).obj b with hY
    have hYb : toSkeleton Y = b := toSkeleton_fromSkeleton_obj b
    have k₁ : toSkeleton (X ⊗ Y) = toSkeleton (𝟙_ _) := by
      rw [Skeleton.toSkeleton_tensorObj, hYb]
      exact hb₁
    have k₂ : toSkeleton (Y ⊗ X) = toSkeleton (𝟙_ _) := by
      rw [Skeleton.toSkeleton_tensorObj, hYb]
      exact hb₂
    obtain ⟨e₁⟩ := toSkeleton_eq_toSkeleton_iff.1 k₁
    obtain ⟨e₂⟩ := toSkeleton_eq_toSkeleton_iff.1 k₂
    obtain ⟨c⟩ := under ((ObjectProperty.ι _).mapIso e₁)
    obtain ⟨u⟩ := under ((ObjectProperty.ι _).mapIso e₂)
    exact (CategoryTheory.Equivalence.mk F.toFunctor Y.obj.toFunctor u.symm
      c).isEquivalence_functor
  · rintro ⟨h, hE⟩
    refine ⟨h, ?_⟩
    have : IsIso (ε F.toFunctor) := h.1
    have : ∀ X Y : C, IsIso (μ F.toFunctor X Y) := h.2
    let M₀ : F.toFunctor.Monoidal := Functor.Monoidal.ofLaxMonoidal F.toFunctor
    let instF : F.toFunctor.Monoidal :=
      { toLaxMonoidal := F.laxMonoidal
        toOplaxMonoidal := M₀.toOplaxMonoidal
        ε_η := Functor.Monoidal.ε_η (self := M₀) F.toFunctor
        η_ε := Functor.Monoidal.η_ε (self := M₀) F.toFunctor
        μ_δ := Functor.Monoidal.μ_δ (self := M₀) F.toFunctor
        δ_μ := Functor.Monoidal.δ_μ (self := M₀) F.toFunctor }
    let adj : F.toFunctor ⊣ F.toFunctor.inv := F.toFunctor.asEquivalence.toAdjunction
    have iu : IsIso adj.unit := inferInstanceAs (IsIso F.toFunctor.asEquivalence.unitIso.hom)
    have ic : IsIso adj.counit :=
      inferInstanceAs (IsIso F.toFunctor.asEquivalence.counitIso.hom)
    let instG : F.toFunctor.inv.LaxMonoidal := adj.rightAdjointLaxMonoidal
    have hadj : adj.IsMonoidal := ⟨rfl, fun _ _ => rfl⟩
    have hG₁ : IsIso (ε F.toFunctor.inv) := by
      change IsIso (adj.homEquiv _ _ (η F.toFunctor))
      rw [Adjunction.homEquiv_unit]
      infer_instance
    have hG₂ : ∀ X Y : C, IsIso (μ F.toFunctor.inv X Y) := fun X Y => by
      change IsIso (adj.homEquiv _ _
        (δ F.toFunctor _ _ ≫ (adj.counit.app X ⊗ₘ adj.counit.app Y)))
      rw [Adjunction.homEquiv_unit]
      infer_instance
    let X : (LaxMonoidalFunctor.isStrong C).FullSubcategory := ⟨F, h⟩
    let Y : (LaxMonoidalFunctor.isStrong C).FullSubcategory :=
      ⟨LaxMonoidalFunctor.of F.toFunctor.inv, hG₁, hG₂⟩
    let c₀ := asIso adj.counit
    let u₀ := asIso adj.unit
    have hc : NatTrans.IsMonoidal c₀.hom := (inferInstance : NatTrans.IsMonoidal adj.counit)
    have hu : NatTrans.IsMonoidal u₀.hom := (inferInstance : NatTrans.IsMonoidal adj.unit)
    have e₁ : X ⊗ Y ≅ 𝟙_ _ := ObjectProperty.isoMk _
      (@LaxMonoidalFunctor.isoMk _ _ _ _ _ _ (X ⊗ Y).obj
        (𝟙_ (LaxMonoidalFunctor.isStrong C).FullSubcategory).obj c₀ hc)
    have e₂ : Y ⊗ X ≅ 𝟙_ _ := ObjectProperty.isoMk _
      (@LaxMonoidalFunctor.isoMk _ _ _ _ _ _
        (𝟙_ (LaxMonoidalFunctor.isStrong C).FullSubcategory).obj (Y ⊗ X).obj u₀ hu).symm
    refine isUnit_iff_exists.2 ⟨toSkeleton Y, ?_, ?_⟩
    · rw [← Skeleton.toSkeleton_tensorObj]
      exact congr_toSkeleton_of_iso e₁
    · rw [← Skeleton.toSkeleton_tensorObj]
      exact congr_toSkeleton_of_iso e₂

end GrCategoryCheck
