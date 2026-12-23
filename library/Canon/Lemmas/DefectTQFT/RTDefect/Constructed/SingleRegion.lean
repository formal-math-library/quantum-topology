import Canon.DefectTQFT.RTDefect.RegionProduct

/-!
# The product of one region

The category of a region is a product of this region alone
(`DefectTQFT.RTDefect.singleRegionProduct`).
-/

open CategoryTheory MonoidalCategory TensorCat Limits PiTensorProduct

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

/-- The category of a region as the product of this region alone. -/
def singleRegionProduct (k : Type v) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [BraidedCategory C] [RightRigidCategory C] [HasFiniteBiproducts C] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsTwist θ) (hs : IsSplitSemisimple k C) :
    RegionProduct k (C := fun _ : Fin 1 => C) fun _ => θ where
  isSplitSemisimple _ := hs
  isTwist_regions _ := h
  carrier := C
  slot _ := 𝟭 C
  twist := θ
  isTwist := h
  twist_slot _ _ := rfl
  braiding_slot i j hij := absurd (Subsingleton.elim i j) hij
  hasFiniteBiproducts := inferInstance
  exists_homEquiv X Y :=
    ⟨(subsingletonEquiv (0 : Fin 1)).trans
      (Linear.homCongr k (ρ_ (X 0)).symm (ρ_ (Y 0)).symm), fun f => by
        rw [LinearEquiv.trans_apply, subsingletonEquiv_apply_tprod]
        change ((ρ_ (X 0)).hom ≫ f 0) ≫ (ρ_ (Y 0)).inv = f 0 ⊗ₘ 𝟙 (𝟙_ C)
        rw [tensorHom_id, ← rightUnitor_naturality, Category.assoc, Iso.hom_inv_id,
          Category.comp_id]⟩
  exists_biproduct Z := by
    refine ⟨1, fun _ _ => Z, biproduct.bicone fun _ : Fin 1 => Z ⊗ 𝟙_ C,
      ⟨biproduct.isBilimit _⟩, ⟨biproductUniqueIso (fun _ : Fin 1 => Z ⊗ 𝟙_ C) ≪≫ ρ_ Z⟩⟩

end DefectTQFT.RTDefect

end
