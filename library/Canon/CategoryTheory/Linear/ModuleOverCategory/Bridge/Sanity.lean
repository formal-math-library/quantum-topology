import Canon.CategoryTheory.Linear.ModuleOverCategory.Bridge

namespace CategoryTheory.ModuleOverCategoryBridgeSanity

open MonoidalCategory Limits

universe v u u₁

/-- The library's coend, read through the braiding `N X ⊗ P X ≅ P X ⊗ N X`, is a cowedge on the
multispan in the printed order: both printed actions give the same map. -/
theorem printed_condition : ∀ (V : Type u) [Category.{v} V] [MonoidalCategory V]
    [SymmetricCategory V] (A : Type u₁) [EnrichedCategory V A] (P : EnrichedRightModule V A)
    (N : EnrichedLeftModule V A) [HasMulticoequalizer (P.coendIndex N)] (X Y : A),
    (P.printedCoendIndex N).fst (X, Y) ≫ (β_ (N.obj X) (P.obj X)).inv ≫
        Multicoequalizer.π (P.coendIndex N) X =
      (P.printedCoendIndex N).snd (X, Y) ≫ (β_ (N.obj Y) (P.obj Y)).inv ≫
        Multicoequalizer.π (P.coendIndex N) Y := by
  intro V _ _ _ A _ P N _ X Y
  have hX : (β_ (N.obj X) (P.obj X)).inv ≫ Multicoequalizer.π (P.coendIndex N) X =
      Multicoequalizer.π (P.printedCoendIndex N) X ≫ (P.coendTensorIsoPrinted N).inv := by
    rw [Iso.eq_comp_inv, Category.assoc, EnrichedRightModule.π_coendTensorIsoPrinted_hom,
      Iso.inv_hom_id_assoc]
  have hY : (β_ (N.obj Y) (P.obj Y)).inv ≫ Multicoequalizer.π (P.coendIndex N) Y =
      Multicoequalizer.π (P.printedCoendIndex N) Y ≫ (P.coendTensorIsoPrinted N).inv := by
    rw [Iso.eq_comp_inv, Category.assoc, EnrichedRightModule.π_coendTensorIsoPrinted_hom,
      Iso.inv_hom_id_assoc]
  have hc := Multicoequalizer.condition (P.printedCoendIndex N) (X, Y)
  exact (congrArg ((P.printedCoendIndex N).fst (X, Y) ≫ ·) hX).trans
    ((Category.assoc _ _ _).symm.trans ((eq_whisker hc _).trans
      ((Category.assoc _ _ _).trans (congrArg ((P.printedCoendIndex N).snd (X, Y) ≫ ·) hY.symm))))

/-- `coendLeftIso` is an isomorphism `N ⊗ (H ⊗ P) ≅ P ⊗ (H ⊗ N)`: `hom ≫ inv` is the
identity, and its forward map is the braiding composite written out. -/
theorem coendLeftIso_hom_inv : ∀ (V : Type u) [Category.{v} V] [MonoidalCategory V]
    [SymmetricCategory V] (N H P : V),
    (EnrichedRightModule.coendLeftIso N H P).hom =
      (β_ N (H ⊗ P)).hom ≫ (β_ H P).hom ▷ N ≫ (α_ P H N).hom ∧
    (EnrichedRightModule.coendLeftIso N H P).hom ≫ (EnrichedRightModule.coendLeftIso N H P).inv =
      𝟙 _ := by
  intro V _ _ _ N H P
  exact ⟨rfl, Iso.hom_inv_id _⟩

/-- On the targets the dictionary is the braiding `N X ⊗ P X ≅ P X ⊗ N X`. -/
theorem coendIndexIsoPrinted_right : ∀ (V : Type u) [Category.{v} V] [MonoidalCategory V]
    [SymmetricCategory V] (A : Type u₁) [EnrichedCategory V A] (P : EnrichedRightModule V A)
    (N : EnrichedLeftModule V A) (X : A),
    (P.coendIndexIsoPrinted N).hom.app (WalkingMultispan.right X) = (β_ (N.obj X) (P.obj X)).hom :=
  fun _ _ _ _ _ _ _ _ _ => rfl

end CategoryTheory.ModuleOverCategoryBridgeSanity
