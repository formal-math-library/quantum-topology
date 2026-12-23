import Mathlib.CategoryTheory.Functor.Derived.RightDerived

/-!
# Right derived functors from functorial resolutions

Let `L : C ⥤ D` be a localization at `W` and `a : 𝟭 C ⟶ ρ` a functorial resolution, with all
components in `W`. A natural transformation `α : F ⟶ L ⋙ RF` that is invertible on the
resolutions makes `RF` a right derived functor of `F`. This is stable under postcomposition, so
these derived functors are absolute; and `RF` exists as soon as `ρ ⋙ F` inverts `W` and `F`
inverts the resolutions of resolutions.

## Main results

* `CategoryTheory.Functor.isRightDerivedFunctor_of_resolution`
* `CategoryTheory.Functor.isRightDerivedFunctor_whiskerRight_of_resolution`
* `CategoryTheory.Functor.resolutionUnit` and its invertibility.
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {H : Type u₃} [Category.{v₃} H] {L : C ⥤ D} {W : MorphismProperty C} [L.IsLocalization W]
  {ρ : C ⥤ C} (a : 𝟭 C ⟶ ρ) {F : C ⥤ H}

section

variable {RF : D ⥤ H} (α : F ⟶ L ⋙ RF)

/-- A natural transformation invertible on functorial resolutions exhibits a right derived
functor. -/
theorem isRightDerivedFunctor_of_resolution (ha : ∀ K, W (a.app K))
    (hα : ∀ K, IsIso (α.app (ρ.obj K))) : RF.IsRightDerivedFunctor α W := by
  have hL (K : C) : IsIso (L.map (a.app K)) := Localization.inverts L W _ (ha K)
  -- the component at `L.obj K` of the map out of `RF`
  let τ (G : D ⥤ H) (β : F ⟶ L ⋙ G) : L ⋙ RF ⟶ L ⋙ G :=
    { app := fun K ↦ RF.map (L.map (a.app K)) ≫ CategoryTheory.inv (α.app (ρ.obj K)) ≫ β.app (ρ.obj K) ≫
        CategoryTheory.inv (G.map (L.map (a.app K)))
      naturality := fun K K' φ ↦ by
        have h₁ : L.map φ ≫ L.map (a.app K') = L.map (a.app K) ≫ L.map (ρ.map φ) := by
          rw [← L.map_comp, ← L.map_comp]
          exact congrArg L.map (a.naturality φ)
        have h₂ : RF.map (L.map (ρ.map φ)) ≫ CategoryTheory.inv (α.app (ρ.obj K')) =
            CategoryTheory.inv (α.app (ρ.obj K)) ≫ F.map (ρ.map φ) := by
          rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
          exact (α.naturality (ρ.map φ)).symm
        have h₃ : G.map (L.map (ρ.map φ)) ≫ CategoryTheory.inv (G.map (L.map (a.app K'))) =
            CategoryTheory.inv (G.map (L.map (a.app K))) ≫ G.map (L.map φ) := by
          rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, ← G.map_comp, ← G.map_comp,
            h₁]
        simp only [comp_map, comp_obj, Category.assoc]
        rw [← RF.map_comp_assoc, h₁, RF.map_comp_assoc, reassoc_of% h₂,
          reassoc_of% (β.naturality (ρ.map φ))]
        simp [h₃] }
  refine ⟨?_⟩
  refine ⟨⟨IsInitial.ofUniqueHom (fun Y ↦ StructuredArrow.homMk
    (Localization.liftNatTrans L W (L ⋙ RF) (L ⋙ Y.right) RF Y.right (τ Y.right Y.hom)) ?_)
    fun Y m ↦ ?_⟩⟩
  · ext K
    have h : α.app K ≫ RF.map (L.map (a.app K)) = F.map (a.app K) ≫ α.app (ρ.obj K) :=
      (α.naturality (a.app K)).symm
    change α.app K ≫ (Localization.liftNatTrans L W (L ⋙ RF) (L ⋙ Y.right) RF Y.right
      (τ Y.right Y.hom)).app (L.obj K) = Y.hom.app K
    simp only [Localization.liftNatTrans_app, Localization.Lifting.iso]
    simp only [τ, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Category.id_comp, Category.comp_id]
    rw [reassoc_of% h, IsIso.hom_inv_id_assoc, ← Category.assoc, IsIso.comp_inv_eq]
    exact Y.hom.naturality (a.app K)
  · refine StructuredArrow.ext _ _ (Localization.natTrans_ext L W fun K ↦ ?_)
    change m.right.app (L.obj K) = (Localization.liftNatTrans L W (L ⋙ RF) (L ⋙ Y.right) RF
      Y.right (τ Y.right Y.hom)).app (L.obj K)
    simp only [Localization.liftNatTrans_app, Localization.Lifting.iso]
    simp only [τ, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Category.id_comp, Category.comp_id]
    let t : RF ⟶ Y.right := m.right
    change t.app (L.obj K) = _
    have hw : α.app (ρ.obj K) ≫ t.app (L.obj (ρ.obj K)) = Y.hom.app (ρ.obj K) :=
      NatTrans.congr_app (StructuredArrow.w m) (ρ.obj K)
    rw [← hw]
    simp only [Category.assoc, IsIso.inv_hom_id_assoc, comp_obj]
    rw [← Category.assoc, IsIso.eq_comp_inv]
    exact (t.naturality (L.map (a.app K))).symm

/-- Such a derived functor is absolute: it stays one after postcomposition. -/
theorem isRightDerivedFunctor_whiskerRight_of_resolution {E : Type u₄} [Category.{v₄} E]
    (G : H ⥤ E) (ha : ∀ K, W (a.app K)) (hα : ∀ K, IsIso (α.app (ρ.obj K))) :
    (RF ⋙ G).IsRightDerivedFunctor (whiskerRight α G ≫ (associator _ _ _).hom) W :=
  isRightDerivedFunctor_of_resolution a _ ha fun K ↦ by
    have := hα K
    simp only [NatTrans.comp_app, whiskerRight_app, associator_hom_app]
    infer_instance

end

variable (W) (RF : D ⥤ H) [Localization.Lifting L W (ρ ⋙ F) RF]

/-- For `RF` induced by `ρ ⋙ F`, the map from `F`: the image of the resolution. -/
def resolutionUnit : F ⟶ L ⋙ RF :=
  F.leftUnitor.inv ≫ whiskerRight a F ≫ (Localization.Lifting.iso L W (ρ ⋙ F) RF).inv

omit [L.IsLocalization W] in
lemma resolutionUnit_app (K : C) : (resolutionUnit W a RF).app K =
    F.map (a.app K) ≫ (Localization.Lifting.iso L W (ρ ⋙ F) RF).inv.app K :=
  Category.id_comp _

omit [L.IsLocalization W] in
/-- The map from `F` is invertible on resolutions as soon as `F` inverts the resolutions of
resolutions. -/
lemma isIso_resolutionUnit_app (hF : ∀ K, IsIso (F.map (a.app (ρ.obj K)))) (K : C) :
    IsIso ((resolutionUnit (L := L) (F := F) W a RF).app (ρ.obj K)) := by
  have := hF K
  rw [resolutionUnit_app]
  infer_instance

end CategoryTheory.Functor
