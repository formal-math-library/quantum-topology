/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Monoidal/Mon.lean
  Copyright (c) 2020 Kim Morrison. Authors: Kim Morrison
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

def Functor.Monoidal.IsStrict (F : C ⥤ D) [F.Monoidal] : Prop :=
  (∃ h : 𝟙_ D = F.obj (𝟙_ C), ε F = eqToHom h) ∧
    ∀ X Y : C, ∃ h : F.obj X ⊗ F.obj Y = F.obj (X ⊗ Y), μ F X Y = eqToHom h

section Braided

variable [BraidedCategory C] [BraidedCategory D]

variable (C D) in
structure BraidedFunctor extends C ⥤ D where
  braided : toFunctor.Braided := by infer_instance

namespace BraidedFunctor

attribute [instance] braided

@[ext]
structure Hom (F G : BraidedFunctor C D) where
  hom : F.toFunctor ⟶ G.toFunctor
  isMonoidal : NatTrans.IsMonoidal hom := by infer_instance

attribute [instance] Hom.isMonoidal

instance category : Category (BraidedFunctor C D) where
  Hom := Hom
  id F := { hom := 𝟙 F.toFunctor }
  comp α β := { hom := α.hom ≫ β.hom }

end BraidedFunctor

end Braided

section Pointwise

instance Functor.LaxMonoidal.tensorObj [BraidedCategory D] (F G : C ⥤ D) [F.LaxMonoidal]
    [G.LaxMonoidal] : (F ⊗ G).LaxMonoidal :=
  inferInstanceAs (F.prod' G ⋙ tensor D).LaxMonoidal

instance Functor.Monoidal.tensorObj [BraidedCategory D] (F G : C ⥤ D) [F.Monoidal]
    [G.Monoidal] : (F ⊗ G).Monoidal :=
  inferInstanceAs (F.prod' G ⋙ tensor D).Monoidal

instance Functor.Monoidal.tensorUnit : (𝟙_ (C ⥤ D)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => λ_ (𝟙_ D)
      μIso_hom_natural_left := fun _ _ => by
        simp only [Monoidal.tensorUnit_obj, Monoidal.tensorUnit_map,
          MonoidalCategory.whiskerRight_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
      μIso_hom_natural_right := fun _ _ => by
        simp only [Monoidal.tensorUnit_obj, Monoidal.tensorUnit_map,
          MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
      associativity := fun _ _ _ => by
        simp only [Monoidal.tensorUnit_obj, MonoidalCategory.whiskerRight_id,
          Monoidal.tensorUnit_map, Category.comp_id, Category.assoc, id_whiskerLeft,
          Iso.hom_inv_id]
        monoidal
      left_unitality := fun _ => by
        simp only [Monoidal.tensorUnit_obj, Iso.refl_hom, MonoidalCategory.whiskerRight_id,
          Category.id_comp, Iso.hom_inv_id, Monoidal.tensorUnit_map, Category.comp_id]
      right_unitality := fun _ => by
        simp only [Monoidal.tensorUnit_obj, Iso.refl_hom, MonoidalCategory.whiskerLeft_id,
          Monoidal.tensorUnit_map, Category.comp_id, Category.id_comp]
        monoidal }

@[simp]
lemma Functor.Monoidal.tensorObj_ε [BraidedCategory D] (F G : C ⥤ D) [F.LaxMonoidal]
    [G.LaxMonoidal] : ε (F ⊗ G) = (λ_ (𝟙_ D)).inv ≫ (ε F ⊗ₘ ε G) := by
  change ε (F.prod' G ⋙ tensor D) = _
  simp only [comp_obj, prod'_obj, tensor_obj, comp_ε, prodMonoidal_tensorUnit, tensor_ε, tensor_map,
    prod'_ε_fst, prod'_ε_snd]

@[simp]
lemma Functor.Monoidal.tensorObj_μ [BraidedCategory D] (F G : C ⥤ D) [F.LaxMonoidal]
    [G.LaxMonoidal] (X Y : C) : μ (F ⊗ G) X Y = tensorμ _ _ _ _ ≫ (μ F X Y ⊗ₘ μ G X Y) := by
  change μ (F.prod' G ⋙ tensor D) X Y = _
  simp only [comp_obj, prod'_obj, tensor_obj, comp_μ, prodMonoidal_tensorObj, tensor_μ, tensor_map,
    prod'_μ_fst, prod'_μ_snd]

@[simp]
lemma Functor.Monoidal.tensorUnit_ε : ε (𝟙_ (C ⥤ D)) = 𝟙 (𝟙_ D) := rfl

@[simp]
lemma Functor.Monoidal.tensorUnit_μ (X Y : C) : μ (𝟙_ (C ⥤ D)) X Y = (λ_ (𝟙_ D)).hom := rfl

instance Functor.LaxBraided.tensorObj [BraidedCategory C] [SymmetricCategory D] (F G : C ⥤ D)
    [F.LaxBraided] [G.LaxBraided] : (F ⊗ G).LaxBraided where
  braided X Y := by
    have braiding_tensorHom_comp_tensorμ (X₁ X₂ Y₁ Y₂ : D) :
        ((β_ X₁ X₂).hom ⊗ₘ (β_ Y₁ Y₂).hom) ≫ tensorμ X₂ X₁ Y₂ Y₁ =
          tensorμ X₁ X₂ Y₁ Y₂ ≫ (β_ (X₁ ⊗ Y₁) (X₂ ⊗ Y₂)).hom := by
      apply Eq.symm
      simp only [tensorμ, Category.assoc, BraidedCategory.braiding_tensor_right_hom,
        BraidedCategory.braiding_tensor_left_hom, MonoidalCategory.comp_whiskerRight,
        MonoidalCategory.whisker_assoc, MonoidalCategory.whiskerLeft_comp, pentagon_assoc,
        pentagon_inv_hom_hom_hom_inv_assoc, Iso.inv_hom_id_assoc,
        MonoidalCategory.whiskerLeft_hom_inv_assoc]
      slice_lhs 3 4 =>
        rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.comp_whiskerRight,
          SymmetricCategory.symmetry]
      simp only [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
        Category.id_comp, Category.assoc, pentagon_inv_assoc, Iso.hom_inv_id_assoc]
      slice_lhs 1 2 => rw [← associator_inv_naturality_left]
      slice_lhs 2 3 => rw [Iso.inv_hom_id]
      rw [Category.id_comp]
      slice_lhs 2 3 => rw [← associator_naturality_right]
      slice_lhs 1 2 => rw [← tensorHom_def]
      simp only [Category.assoc]
    have tensorμ_comp_tensorμ (X₁ X₂ Y₁ Y₂ : D) :
        tensorμ X₁ X₂ Y₁ Y₂ ≫ tensorμ X₁ Y₁ X₂ Y₂ = 𝟙 _ := by
      simp only [tensorμ, Category.assoc, Iso.inv_hom_id_assoc]
      simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id_assoc]
      simp only [← MonoidalCategory.comp_whiskerRight_assoc, SymmetricCategory.symmetry]
      simp only [id_whiskerRight, Category.id_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
        Iso.hom_inv_id]
    have tensorμ_comp_braiding_tensorHom (X₁ X₂ Y₁ Y₂ : D) :
        tensorμ X₁ X₂ Y₁ Y₂ ≫ ((β_ X₁ Y₁).hom ⊗ₘ (β_ X₂ Y₂).hom) =
          (β_ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂)).hom ≫ tensorμ Y₁ Y₂ X₁ X₂ := by
      have h := congrArg (fun f => tensorμ X₁ X₂ Y₁ Y₂ ≫ f ≫ tensorμ Y₁ Y₂ X₁ X₂)
        (braiding_tensorHom_comp_tensorμ X₁ Y₁ X₂ Y₂)
      simpa only [tensorμ_comp_tensorμ, Category.assoc, reassoc_of% tensorμ_comp_tensorμ,
        Category.comp_id] using h
    simp only [Functor.Monoidal.tensorObj_μ, Monoidal.tensorObj_map, Monoidal.tensorObj_obj,
      Category.assoc, tensorHom_comp_tensorHom, Functor.LaxBraided.braided]
    rw [← tensorHom_comp_tensorHom, reassoc_of% tensorμ_comp_braiding_tensorHom]

instance Functor.Braided.tensorObj [BraidedCategory C] [SymmetricCategory D] (F G : C ⥤ D)
    [F.Braided] [G.Braided] : (F ⊗ G).Braided where
  braided := Functor.LaxBraided.braided (F := F ⊗ G)

instance Functor.Braided.tensorUnit [BraidedCategory C] [BraidedCategory D] :
    (𝟙_ (C ⥤ D)).Braided where
  braided X Y := by
    simp only [Monoidal.tensorUnit_obj, Monoidal.tensorUnit_μ, Monoidal.tensorUnit_map,
      Category.comp_id, braiding_tensorUnit_right, Category.assoc, Iso.inv_hom_id]
    monoidal

instance NatTrans.IsMonoidal.tensorHom [BraidedCategory D] {F G F' G' : C ⥤ D}
    [F.LaxMonoidal] [G.LaxMonoidal] [F'.LaxMonoidal] [G'.LaxMonoidal] (α : F ⟶ G) (β : F' ⟶ G')
    [NatTrans.IsMonoidal α] [NatTrans.IsMonoidal β] : NatTrans.IsMonoidal (α ⊗ₘ β) :=
  inferInstanceAs
    (NatTrans.IsMonoidal (Functor.whiskerRight (NatTrans.prod' α β) (MonoidalCategory.tensor D)))

instance NatTrans.IsMonoidal.tensorWhiskerLeft [BraidedCategory D] (F : C ⥤ D) {G G' : C ⥤ D}
    [F.LaxMonoidal] [G.LaxMonoidal] [G'.LaxMonoidal] (β : G ⟶ G') [NatTrans.IsMonoidal β] :
    NatTrans.IsMonoidal (F ◁ β) := by
  rw [← id_tensorHom]; infer_instance

instance NatTrans.IsMonoidal.tensorWhiskerRight [BraidedCategory D] {F F' : C ⥤ D} (G : C ⥤ D)
    [F.LaxMonoidal] [F'.LaxMonoidal] [G.LaxMonoidal] (α : F ⟶ F') [NatTrans.IsMonoidal α] :
    NatTrans.IsMonoidal (α ▷ G) := by
  rw [← tensorHom_id]; infer_instance

instance NatTrans.IsMonoidal.associator [BraidedCategory D] (F G H : C ⥤ D) [F.LaxMonoidal]
    [G.LaxMonoidal] [H.LaxMonoidal] : NatTrans.IsMonoidal (α_ F G H).hom where
  unit := by
    simp only [Monoidal.tensorObj_obj, Functor.Monoidal.tensorObj_ε, Monoidal.associator_hom_app,
      Category.assoc, Iso.cancel_iso_inv_left]
    monoidal
  tensor X Y := by
    simp only [Functor.Monoidal.tensorObj_μ, Monoidal.associator_hom_app, Monoidal.tensorObj_obj]
    rw [← whiskerRight_comp_tensorHom, Category.assoc, Category.assoc, associator_naturality,
      associator_monoidal_assoc, whiskerLeft_comp_tensorHom]

instance NatTrans.IsMonoidal.leftUnitor [BraidedCategory D] (F : C ⥤ D) [F.LaxMonoidal] :
    NatTrans.IsMonoidal (λ_ F).hom where
  unit := by
    simp only [Monoidal.tensorObj_obj, Monoidal.tensorUnit_obj, Functor.Monoidal.tensorObj_ε,
      Functor.Monoidal.tensorUnit_ε, id_tensorHom, id_whiskerLeft, Iso.inv_hom_id_assoc,
      Monoidal.leftUnitor_hom_app, left_unitality, Category.assoc, left_unitality_inv_assoc,
      Iso.map_inv_hom_id, Category.comp_id]
  tensor X Y := by
    simp only [Functor.Monoidal.tensorObj_μ, Functor.Monoidal.tensorUnit_μ,
      Monoidal.leftUnitor_hom_app, Monoidal.tensorObj_obj, Monoidal.tensorUnit_obj]
    rw [leftUnitor_monoidal_assoc, ← leftUnitor_naturality, tensorHom_def, Category.assoc,
      Category.assoc]

instance NatTrans.IsMonoidal.rightUnitor [BraidedCategory D] (F : C ⥤ D) [F.LaxMonoidal] :
    NatTrans.IsMonoidal (ρ_ F).hom where
  unit := by
    simp only [Monoidal.tensorObj_obj, Monoidal.tensorUnit_obj, Functor.Monoidal.tensorObj_ε,
      Functor.Monoidal.tensorUnit_ε, tensorHom_id, whiskerRight_id, Monoidal.rightUnitor_hom_app,
      right_unitality, Category.assoc, right_unitality_inv_assoc, Iso.map_inv_hom_id,
      Category.comp_id]
    rw [← Category.assoc, show (λ_ (𝟙_ D)).inv ≫ (ρ_ (𝟙_ D)).hom = 𝟙 _ by monoidal,
      Category.id_comp]
  tensor X Y := by
    simp only [Functor.Monoidal.tensorObj_μ, Functor.Monoidal.tensorUnit_μ,
      Monoidal.rightUnitor_hom_app, Monoidal.tensorObj_obj, Monoidal.tensorUnit_obj]
    rw [rightUnitor_monoidal_assoc, ← rightUnitor_naturality, tensorHom_def', Category.assoc,
      Category.assoc]

instance NatTrans.IsMonoidal.braiding [SymmetricCategory D] (F G : C ⥤ D) [F.LaxMonoidal]
    [G.LaxMonoidal] : NatTrans.IsMonoidal (β_ F G).hom where
  unit := by
    change _ ≫ (β_ _ _).hom = _
    simp only [Functor.Monoidal.tensorObj_ε, Category.assoc, BraidedCategory.braiding_naturality,
      braiding_tensorUnit_left, Iso.inv_hom_id_assoc]
    rw [show (ρ_ (𝟙_ D)).inv = (λ_ (𝟙_ D)).inv by monoidal]
  tensor X Y := by
    have braiding_tensorHom_comp_tensorμ (X₁ X₂ Y₁ Y₂ : D) :
        ((β_ X₁ X₂).hom ⊗ₘ (β_ Y₁ Y₂).hom) ≫ tensorμ X₂ X₁ Y₂ Y₁ =
          tensorμ X₁ X₂ Y₁ Y₂ ≫ (β_ (X₁ ⊗ Y₁) (X₂ ⊗ Y₂)).hom := by
      apply Eq.symm
      simp only [tensorμ, Category.assoc, BraidedCategory.braiding_tensor_right_hom,
        BraidedCategory.braiding_tensor_left_hom, MonoidalCategory.comp_whiskerRight,
        MonoidalCategory.whisker_assoc, MonoidalCategory.whiskerLeft_comp, pentagon_assoc,
        pentagon_inv_hom_hom_hom_inv_assoc, Iso.inv_hom_id_assoc,
        MonoidalCategory.whiskerLeft_hom_inv_assoc]
      slice_lhs 3 4 =>
        rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.comp_whiskerRight,
          SymmetricCategory.symmetry]
      simp only [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
        Category.id_comp, Category.assoc, pentagon_inv_assoc, Iso.hom_inv_id_assoc]
      slice_lhs 1 2 => rw [← associator_inv_naturality_left]
      slice_lhs 2 3 => rw [Iso.inv_hom_id]
      rw [Category.id_comp]
      slice_lhs 2 3 => rw [← associator_naturality_right]
      slice_lhs 1 2 => rw [← tensorHom_def]
      simp only [Category.assoc]
    change _ ≫ (β_ _ _).hom = ((β_ _ _).hom ⊗ₘ (β_ _ _).hom) ≫ _
    simp only [Functor.Monoidal.tensorObj_μ, Category.assoc,
      BraidedCategory.braiding_naturality, reassoc_of% braiding_tensorHom_comp_tensorμ]

end Pointwise

namespace BraidedFunctor

variable [BraidedCategory C] [SymmetricCategory D]

def isoMk {F G : BraidedFunctor C D} (e : F.toFunctor ≅ G.toFunctor)
    [NatTrans.IsMonoidal e.hom] : F ≅ G where
  hom := { hom := e.hom }
  inv := { hom := e.inv }
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

instance monoidalCategoryStruct : MonoidalCategoryStruct (BraidedFunctor C D) where
  tensorObj F G := { toFunctor := F.toFunctor ⊗ G.toFunctor }
  whiskerLeft F _ _ β := { hom := F.toFunctor ◁ β.hom }
  whiskerRight α G := { hom := α.hom ▷ G.toFunctor }
  tensorHom α β := { hom := α.hom ⊗ₘ β.hom }
  tensorUnit := { toFunctor := 𝟙_ (C ⥤ D) }
  associator F G H := isoMk (α_ F.toFunctor G.toFunctor H.toFunctor)
  leftUnitor F := isoMk (λ_ F.toFunctor)
  rightUnitor F := isoMk (ρ_ F.toFunctor)

instance monoidalCategory : MonoidalCategory (BraidedFunctor C D) where
  tensorHom_def _ _ := Hom.ext (tensorHom_def _ _)
  id_tensorHom_id _ _ := Hom.ext (id_tensorHom_id _ _)
  tensorHom_comp_tensorHom _ _ _ _ := Hom.ext (tensorHom_comp_tensorHom _ _ _ _)
  whiskerLeft_id _ _ := Hom.ext (whiskerLeft_id _ _)
  id_whiskerRight _ _ := Hom.ext (id_whiskerRight _ _)
  associator_naturality _ _ _ := Hom.ext (associator_naturality _ _ _)
  leftUnitor_naturality _ := Hom.ext (leftUnitor_naturality _)
  rightUnitor_naturality _ := Hom.ext (rightUnitor_naturality _)
  pentagon _ _ _ _ := Hom.ext (pentagon _ _ _ _)
  triangle _ _ := Hom.ext (triangle _ _)

instance symmetricCategory : SymmetricCategory (BraidedFunctor C D) where
  braiding F G := isoMk (β_ F.toFunctor G.toFunctor)
  braiding_naturality_right _ _ _ _ := Hom.ext (BraidedCategory.braiding_naturality_right _ _)
  braiding_naturality_left _ _ := Hom.ext (BraidedCategory.braiding_naturality_left _ _)
  hexagon_forward _ _ _ := Hom.ext (BraidedCategory.hexagon_forward _ _ _)
  hexagon_reverse _ _ _ := Hom.ext (BraidedCategory.hexagon_reverse _ _ _)
  symmetry _ _ := Hom.ext (SymmetricCategory.symmetry _ _)

end BraidedFunctor

variable (C D) in
structure MonoidalEquivalence where
  toEquivalence : C ≌ D
  [functorMonoidal : toEquivalence.functor.Monoidal]
  [inverseMonoidal : toEquivalence.inverse.Monoidal]
  isMonoidal : toEquivalence.IsMonoidal

attribute [instance] MonoidalEquivalence.functorMonoidal MonoidalEquivalence.inverseMonoidal

def MonoidalEquivalence.IsBraided [BraidedCategory C] [BraidedCategory D]
    (E : MonoidalEquivalence C D) : Prop :=
  (∀ X Y : C, μ E.toEquivalence.functor X Y ≫ E.toEquivalence.functor.map (β_ X Y).hom =
      (β_ (E.toEquivalence.functor.obj X) (E.toEquivalence.functor.obj Y)).hom ≫
        μ E.toEquivalence.functor Y X) ∧
    ∀ X Y : D, μ E.toEquivalence.inverse X Y ≫ E.toEquivalence.inverse.map (β_ X Y).hom =
      (β_ (E.toEquivalence.inverse.obj X) (E.toEquivalence.inverse.obj Y)).hom ≫
        μ E.toEquivalence.inverse Y X

end CategoryTheory
