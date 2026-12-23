import Canon.AlgebraicTopology.ModelCategory.Homotopy
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Types.Basic

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace CylinderComparisonWidening

abbrev topWeakEquivalences : CategoryWithWeakEquivalences Type := ⟨⊤⟩

abbrev topFibrations : CategoryWithFibrations Type := ⟨⊤⟩

abbrev isoCofibrations : CategoryWithCofibrations Type := ⟨isomorphisms Type⟩

attribute [local instance] topWeakEquivalences topFibrations isoCofibrations

abbrev isoCofModelCategory : ModelCategory Type where
  categoryWithFibrations := topFibrations
  categoryWithCofibrations := isoCofibrations
  categoryWithWeakEquivalences := topWeakEquivalences
  cm2 :=
    { comp_mem := fun _ _ _ _ ↦ trivial
      of_postcomp := fun _ _ _ _ ↦ trivial
      of_precomp := fun _ _ _ _ ↦ trivial }
  cm3a := ⟨fun _ _ ↦ trivial⟩
  cm3b := ⟨fun _ _ ↦ trivial⟩
  cm3c := inferInstanceAs (isomorphisms Type).IsStableUnderRetracts
  cm4a i _ _ _ _ := by
    have : IsIso i := mem_cofibrations i
    infer_instance
  cm4b i _ _ _ _ := by
    have : IsIso i := mem_cofibrations i
    infer_instance
  cm5a := ⟨fun f ↦ ⟨⟨_, 𝟙 _, f, Category.id_comp f,
    ⟨isomorphisms.infer_property (𝟙 _), trivial⟩, trivial⟩⟩⟩
  cm5b := ⟨fun f ↦ ⟨⟨_, 𝟙 _, f, Category.id_comp f,
    isomorphisms.infer_property (𝟙 _), ⟨trivial, trivial⟩⟩⟩⟩

attribute [local instance] isoCofModelCategory

noncomputable abbrev coprodCylinder (A : Type) : Cylinder A where
  I := A ⨿ A
  i₀ := coprod.inl
  i₁ := coprod.inr
  π := coprod.desc (𝟙 A) (𝟙 A)
  i₀_π := coprod.inl_desc _ _
  i₁_π := coprod.inr_desc _ _
  weakEquivalence_π := ⟨trivial⟩

theorem coprodCylinder_i (A : Type) : (coprodCylinder A).i = 𝟙 (A ⨿ A) := by
  apply coprod.hom_ext
  · rw [Precylinder.inl_i, Category.comp_id]
  · rw [Precylinder.inr_i, Category.comp_id]

theorem isVeryGood_coprodCylinder (A : Type) : (coprodCylinder A).IsVeryGood where
  cofibration_i := by
    rw [cofibration_iff, coprodCylinder_i]
    exact isomorphisms.infer_property (𝟙 (A ⨿ A))
  fibration_π := ⟨trivial⟩

attribute [local instance] isVeryGood_coprodCylinder

abbrev pointCylinder : Cylinder Unit where
  I := Unit
  i₀ := 𝟙 _
  i₁ := 𝟙 _
  π := 𝟙 _
  weakEquivalence_π := ⟨trivial⟩

abbrev trueOfUnit : Unit ⟶ Bool := TypeCat.ofHom fun _ ↦ true

theorem cylMap_trueOfUnit :
    (coprodCylinder Unit).cylMap (coprodCylinder Bool) trueOfUnit =
      coprod.map trueOfUnit trueOfUnit := by
  have h : (coprodCylinder Unit).i ≫ (coprodCylinder Unit).cylMap (coprodCylinder Bool)
      trueOfUnit = coprod.map trueOfUnit trueOfUnit ≫ (coprodCylinder Bool).i := by
    unfold Cylinder.cylMap CommSq.lift
    exact CommSq.LiftStruct.fac_left _
  rwa [coprodCylinder_i, coprodCylinder_i, Category.id_comp, Category.comp_id] at h

theorem not_cofibration_trueOfUnit : ¬ Cofibration trueOfUnit := by
  intro h
  have hi : IsIso trueOfUnit := mem_cofibrations trueOfUnit
  obtain ⟨x, hx⟩ := ((isIso_iff_bijective trueOfUnit).1 hi).2 false
  exact Bool.noConfusion hx

theorem not_isCofibrant_of_mem {A : Type} (a : A) : ¬ IsCofibrant A := by
  intro h
  rw [isCofibrant_iff] at h
  have hi : IsIso (initial.to A) := mem_cofibrations (initial.to A)
  exact ((inv (initial.to A) ≫ initial.to Empty) a).elim

theorem not_isCofibrant_unit_bool : ¬ IsCofibrant Unit ∧ ¬ IsCofibrant Bool :=
  ⟨not_isCofibrant_of_mem (), not_isCofibrant_of_mem true⟩

theorem not_surjective_cylMap_trueOfUnit :
    ¬ Function.Surjective ((coprodCylinder Unit).cylMap (coprodCylinder Bool) trueOfUnit) := by
  intro hs
  rw [cylMap_trueOfUnit] at hs
  obtain ⟨x, hx⟩ := hs ((coprod.inl : Bool ⟶ Bool ⨿ Bool) false)
  let g : Bool ⨿ Bool ⟶ Bool := coprod.desc (𝟙 Bool) (𝟙 Bool)
  have hg : coprod.map trueOfUnit trueOfUnit ≫ g =
      coprod.desc (𝟙 Unit) (𝟙 Unit) ≫ trueOfUnit := by
    ext
    · rw [coprod.inl_map_assoc, coprod.inl_desc, coprod.inl_desc_assoc, Category.comp_id,
        Category.id_comp]
    · rw [coprod.inr_map_assoc, coprod.inr_desc, coprod.inr_desc_assoc, Category.comp_id,
        Category.id_comp]
  have hl : (coprod.inl : Bool ⟶ Bool ⨿ Bool) ≫ g = 𝟙 Bool := coprod.inl_desc _ _
  have e1 := ConcreteCategory.congr_hom hg x
  have e2 := ConcreteCategory.congr_hom hl false
  rw [types_comp_apply, hx] at e1
  rw [types_comp_apply] at e2
  rw [e2] at e1
  exact Bool.noConfusion e1

theorem isCofibrant_empty : IsCofibrant Empty := by
  rw [isCofibrant_iff, cofibration_iff]
  exact (isIso_iff_bijective _).2
    ⟨fun x _ _ ↦ ((initial.to Empty) x).elim, fun e ↦ e.elim⟩

theorem not_isGood_pointCylinder : ¬ pointCylinder.IsGood := by
  intro h
  have hi : IsIso pointCylinder.i := h.cofibration_i.mem
  have hinj := ((isIso_iff_bijective pointCylinder.i).1 hi).1
  let g : Unit ⨿ Unit ⟶ Bool :=
    coprod.desc (TypeCat.ofHom fun _ ↦ true) (TypeCat.ofHom fun _ ↦ false)
  have e : (coprod.inl : Unit ⟶ Unit ⨿ Unit) () = (coprod.inr : Unit ⟶ Unit ⨿ Unit) () :=
    hinj rfl
  have e1 : g ((coprod.inl : Unit ⟶ Unit ⨿ Unit) ()) = true :=
    ConcreteCategory.congr_hom
      (coprod.inl_desc (TypeCat.ofHom fun _ ↦ true) (TypeCat.ofHom fun _ ↦ false)) ()
  have e2 : g ((coprod.inr : Unit ⟶ Unit ⨿ Unit) ()) = false :=
    ConcreteCategory.congr_hom
      (coprod.inr_desc (TypeCat.ofHom fun _ ↦ true) (TypeCat.ofHom fun _ ↦ false)) ()
  rw [e, e2] at e1
  exact Bool.noConfusion e1

theorem not_isVeryGood_pointCylinder : ¬ pointCylinder.IsVeryGood :=
  fun h ↦ not_isGood_pointCylinder h.toIsGood

noncomputable abbrev foldUnit : (coprodCylinder Unit).I ⟶ pointCylinder.I :=
  coprod.desc (𝟙 Unit) (𝟙 Unit)

theorem foldUnit_sq :
    (coprodCylinder Unit).i ≫ foldUnit = coprod.map (𝟙 Unit) (𝟙 Unit) ≫ pointCylinder.i := by
  ext

theorem spoolComparison_pointCylinder :
    pushout.inl _ _ ≫ (coprodCylinder Unit).spoolComparison pointCylinder (𝟙 Unit) foldUnit
        foldUnit_sq = pointCylinder.i ∧
      pushout.inr _ _ ≫ (coprodCylinder Unit).spoolComparison pointCylinder (𝟙 Unit) foldUnit
        foldUnit_sq = foldUnit :=
  ⟨pushout.inl_desc _ _ _, pushout.inr_desc _ _ _⟩

end CylinderComparisonWidening
