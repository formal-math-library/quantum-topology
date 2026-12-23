import Canon.CategoryTheory.Monoidal.TensorCategory.GrCategory.Sanity


namespace GrCategorySanity
open CategoryTheory MonoidalCategory groupCohomology

section TensorAutIff

theorem isTensorAutoequivalence_iff_isStrong_and_isEquivalence {C : Type*} [Category C]
    [MonoidalCategory C] (F : LaxMonoidalFunctor C C) :
    LaxMonoidalFunctor.isTensorAutoequivalence C F ↔
      LaxMonoidalFunctor.isStrong C F ∧ F.toFunctor.IsEquivalence := by
  constructor
  · rintro ⟨hS, u, hu⟩
    let Y := (↑u⁻¹ : Skeleton (LaxMonoidalFunctor.isStrong C).FullSubcategory).out
    have hY : toSkeleton Y = ↑u⁻¹ := Quotient.out_eq _
    have h₁ : toSkeleton ((⟨F, hS⟩ : (LaxMonoidalFunctor.isStrong C).FullSubcategory) ⊗ Y) =
        toSkeleton (𝟙_ _) := by
      rw [Skeleton.toSkeleton_tensorObj, hY, ← hu, Units.mul_inv, Skeleton.one_eq]
    have h₂ : toSkeleton (Y ⊗ (⟨F, hS⟩ : (LaxMonoidalFunctor.isStrong C).FullSubcategory)) =
        toSkeleton (𝟙_ _) := by
      rw [Skeleton.toSkeleton_tensorObj, hY, ← hu, Units.inv_mul, Skeleton.one_eq]
    obtain ⟨e₁⟩ := Quotient.exact h₁
    obtain ⟨e₂⟩ := Quotient.exact h₂
    let f₁ := (ObjectProperty.ι _).mapIso e₁
    let f₂ := (ObjectProperty.ι _).mapIso e₂
    let i₁ : Y.obj.toFunctor ⋙ F.toFunctor ≅ 𝟭 C :=
      { hom := f₁.hom.hom
        inv := f₁.inv.hom
        hom_inv_id := by rw [← LaxMonoidalFunctor.comp_hom, f₁.hom_inv_id]; rfl
        inv_hom_id := by rw [← LaxMonoidalFunctor.comp_hom, f₁.inv_hom_id]; rfl }
    let i₂ : F.toFunctor ⋙ Y.obj.toFunctor ≅ 𝟭 C :=
      { hom := f₂.hom.hom
        inv := f₂.inv.hom
        hom_inv_id := by rw [← LaxMonoidalFunctor.comp_hom, f₂.hom_inv_id]; rfl
        inv_hom_id := by rw [← LaxMonoidalFunctor.comp_hom, f₂.inv_hom_id]; rfl }
    exact ⟨hS, inferInstanceAs
      (CategoryTheory.Equivalence.mk F.toFunctor Y.obj.toFunctor i₂.symm i₁).functor.IsEquivalence⟩
  · rintro ⟨hS, hE⟩
    refine ⟨hS, ?_⟩
    have : IsIso (Functor.LaxMonoidal.ε F.toFunctor) := hS.1
    have : ∀ X Y : C, IsIso (Functor.LaxMonoidal.μ F.toFunctor X Y) := hS.2
    let e : C ≌ C := F.toFunctor.asEquivalence
    let : e.functor.Monoidal := Functor.Monoidal.ofLaxMonoidal F.toFunctor
    let : e.inverse.Monoidal := e.inverseMonoidal
    have : e.IsMonoidal := ⟨rfl, fun _ _ => rfl⟩
    have hc : NatTrans.IsMonoidal e.counitIso.hom := inferInstanceAs (NatTrans.IsMonoidal e.counit)
    have : NatTrans.IsMonoidal e.unitIso.hom := inferInstanceAs (NatTrans.IsMonoidal e.unit)
    have hu : NatTrans.IsMonoidal e.unitIso.symm.hom :=
      inferInstanceAs (NatTrans.IsMonoidal e.unitIso.inv)
    let G : LaxMonoidalFunctor C C := LaxMonoidalFunctor.of e.inverse
    have hG : LaxMonoidalFunctor.isStrong C G :=
      ⟨inferInstanceAs (IsIso (Functor.LaxMonoidal.ε e.inverse)),
        fun X Y => inferInstanceAs (IsIso (Functor.LaxMonoidal.μ e.inverse X Y))⟩
    refine isUnit_iff_exists.2 ⟨toSkeleton ⟨G, hG⟩, ?_, ?_⟩
    · rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
      exact congr_toSkeleton_of_iso
        (ObjectProperty.isoMk _ (@LaxMonoidalFunctor.isoMk _ _ _ _ _ _ _ _ e.counitIso hc))
    · rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
      exact congr_toSkeleton_of_iso
        (ObjectProperty.isoMk _ (@LaxMonoidalFunctor.isoMk _ _ _ _ _ _ _ _ e.unitIso.symm hu))

end TensorAutIff

end GrCategorySanity
