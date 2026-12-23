import Canon.CategoryTheory.Monoidal.TensorCategory.Component
import Canon.Models.CharacterBimodule


namespace CategoryTheory.MonoidalCategory.MatrixUnitExample

open _root_.CategoryTheory.Limits

section General

variable {C : Type*} [Category C] [MonoidalCategory C] [HasImages C] [HasEqualizers C]

theorem ι_comp_π_of_idem {p : 𝟙_ C ⟶ 𝟙_ C} (hp : p ≫ p = p) :
    image.ι p ≫ factorThruImage p = 𝟙 (unitComponent p) := by
  rw [← cancel_mono (image.ι p), Category.assoc, image.fac, Category.id_comp,
    ← cancel_epi (factorThruImage p), image.fac_assoc, image.fac, hp]

theorem ι_comp_self_of_idem {p : 𝟙_ C ⟶ 𝟙_ C} (hp : p ≫ p = p) :
    image.ι p ≫ p = image.ι p := by
  rw [← cancel_epi (factorThruImage p), image.fac_assoc, image.fac, hp]

omit [HasImages C] [HasEqualizers C] in
theorem leftAct_naturality (p : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (f : X ⟶ Y) :
    ((λ_ X).inv ≫ p ▷ X ≫ (λ_ X).hom) ≫ f = f ≫ (λ_ Y).inv ≫ p ▷ Y ≫ (λ_ Y).hom := by
  rw [Category.assoc, Category.assoc, ← leftUnitor_naturality, ← whisker_exchange_assoc,
    leftUnitor_inv_naturality_assoc]

omit [HasImages C] [HasEqualizers C] in
theorem leftAct_unit (p : 𝟙_ C ⟶ 𝟙_ C) : (λ_ (𝟙_ C)).inv ≫ p ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = p := by
  rw [unitors_equal, unitors_inv_equal, whiskerRight_id]
  simp

omit [HasImages C] [HasEqualizers C] in
theorem leftAct_tensor (p : 𝟙_ C ⟶ 𝟙_ C) (X Y : C) :
    (λ_ (X ⊗ Y)).inv ≫ p ▷ (X ⊗ Y) ≫ (λ_ (X ⊗ Y)).hom =
      ((λ_ X).inv ≫ p ▷ X ≫ (λ_ X).hom) ▷ Y := by
  rw [leftUnitor_tensor_hom, leftUnitor_tensor_inv, whiskerRight_tensor]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]

theorem leftAct_unitComponent {p : 𝟙_ C ⟶ 𝟙_ C} (hp : p ≫ p = p) :
    (λ_ (unitComponent p)).inv ≫ p ▷ unitComponent p ≫ (λ_ (unitComponent p)).hom = 𝟙 _ := by
  rw [← cancel_mono (image.ι p), leftAct_naturality, leftAct_unit, ι_comp_self_of_idem hp,
    Category.id_comp]

theorem leftAct_unitComponent_of_comp_eq_zero [HasZeroMorphisms C] {p q : 𝟙_ C ⟶ 𝟙_ C}
    (hp : p ≫ p = p) (h : p ≫ q = 0) :
    (λ_ (unitComponent p)).inv ≫ q ▷ unitComponent p ≫ (λ_ (unitComponent p)).hom = 0 := by
  rw [← cancel_mono (image.ι p), leftAct_naturality, leftAct_unit, zero_comp,
    ← ι_comp_self_of_idem hp, Category.assoc, h, comp_zero]

omit [HasEqualizers C] in
theorem not_isZero_unitComponent_of_ne_zero [HasZeroMorphisms C] {p : 𝟙_ C ⟶ 𝟙_ C}
    (hp0 : p ≠ 0) : ¬IsZero (unitComponent p) := fun h =>
  hp0 ((image.fac p).symm.trans (by rw [h.eq_of_src (image.ι p) 0, comp_zero]))

theorem isEmpty_unitComponent_iso_unit [HasZeroMorphisms C] {p q : 𝟙_ C ⟶ 𝟙_ C}
    (hp : p ≫ p = p) (h : p ≫ q = 0) (hq0 : q ≠ 0) : IsEmpty (unitComponent p ≅ 𝟙_ C) :=
  ⟨fun i => hq0 (by
    have h1 := leftAct_naturality q i.hom
    rw [leftAct_unitComponent_of_comp_eq_zero hp h, zero_comp, leftAct_unit] at h1
    rw [← cancel_epi i.hom, ← h1, comp_zero])⟩

theorem isEmpty_unitComponent_iso [HasZeroMorphisms C] {p q : 𝟙_ C ⟶ 𝟙_ C}
    (hp : p ≫ p = p) (hq : q ≫ q = q) (h : p ≫ q = 0) (hq0 : ¬IsZero (unitComponent q)) :
    IsEmpty (unitComponent p ≅ unitComponent q) :=
  ⟨fun i => hq0 (by
    have h1 := leftAct_naturality q i.hom
    rw [leftAct_unitComponent_of_comp_eq_zero hp h, zero_comp, leftAct_unitComponent hq,
      Category.comp_id] at h1
    exact (IsZero.iff_id_eq_zero _).2 (by rw [← i.inv_hom_id, ← h1, comp_zero]))⟩

theorem leftAct_eq_id_of_mem {p q : 𝟙_ C ⟶ 𝟙_ C} (hp : p ≫ p = p) {X : C}
    (hX : componentSubcategory p q X) : (λ_ X).inv ≫ p ▷ X ≫ (λ_ X).hom = 𝟙 X := by
  obtain ⟨Y, ⟨e⟩⟩ := hX
  have hZ : (λ_ ((unitComponent p ⊗ Y) ⊗ unitComponent q)).inv ≫
      p ▷ ((unitComponent p ⊗ Y) ⊗ unitComponent q) ≫
        (λ_ ((unitComponent p ⊗ Y) ⊗ unitComponent q)).hom = 𝟙 _ := by
    rw [leftAct_tensor, leftAct_tensor, leftAct_unitComponent hp, id_whiskerRight,
      id_whiskerRight]
  have h := leftAct_naturality p e.hom
  erw [hZ, Category.id_comp] at h
  rw [← cancel_epi e.hom, ← h, Category.comp_id]

noncomputable def leftIso {p : 𝟙_ C ⟶ 𝟙_ C} (hp : p ≫ p = p) {X : C}
    (hX : (λ_ X).inv ≫ p ▷ X ≫ (λ_ X).hom = 𝟙 X) : unitComponent p ⊗ X ≅ X where
  hom := image.ι p ▷ X ≫ (λ_ X).hom
  inv := (λ_ X).inv ≫ factorThruImage p ▷ X
  hom_inv_id := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight, ι_comp_π_of_idem hp,
      id_whiskerRight]
  inv_hom_id := by rw [Category.assoc, ← comp_whiskerRight_assoc, image.fac, hX]

noncomputable def rightIso {q : 𝟙_ C ⟶ 𝟙_ C} (hq : q ≫ q = q) {X : C}
    (hX : (ρ_ X).inv ≫ X ◁ q ≫ (ρ_ X).hom = 𝟙 X) : X ⊗ unitComponent q ≅ X where
  hom := X ◁ image.ι q ≫ (ρ_ X).hom
  inv := (ρ_ X).inv ≫ X ◁ factorThruImage q
  hom_inv_id := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← whiskerLeft_comp, ι_comp_π_of_idem hq,
      whiskerLeft_id]
  inv_hom_id := by rw [Category.assoc, ← whiskerLeft_comp_assoc, image.fac, hX]

theorem mem_of_acts {p q : 𝟙_ C ⟶ 𝟙_ C} (hp : p ≫ p = p) (hq : q ≫ q = q) {X : C}
    (hl : (λ_ X).inv ≫ p ▷ X ≫ (λ_ X).hom = 𝟙 X) (hr : (ρ_ X).inv ≫ X ◁ q ≫ (ρ_ X).hom = 𝟙 X) :
    componentSubcategory p q X :=
  ⟨X, ⟨whiskerRightIso (leftIso hp hl) (unitComponent q) ≪≫ rightIso hq hr⟩⟩

end General

section Example

open AlgCat.Bimodules CharacterBimodule

abbrev Mat2 := AlgCat.Bimodules ℚ (ℚ × ℚ)

noncomputable abbrev P₁ : 𝟙_ Mat2 ⟶ 𝟙_ Mat2 := unitMul ((1, 0) : ℚ × ℚ)

noncomputable abbrev P₂ : 𝟙_ Mat2 ⟶ 𝟙_ Mat2 := unitMul ((0, 1) : ℚ × ℚ)

noncomputable abbrev E₁₂ : Mat2 := charBimodule (AlgHom.fst ℚ ℚ ℚ) (AlgHom.snd ℚ ℚ ℚ)

theorem isPrimitiveIdempotentElem_P₁ : IsPrimitiveIdempotentElem (A := End (𝟙_ Mat2)) P₁ :=
  isPrimitiveIdempotentElem_of_evalUnit (by
    rw [evalUnit_unitMul]; exact isPrimitiveIdempotentElem_one_zero)

theorem isPrimitiveIdempotentElem_P₂ : IsPrimitiveIdempotentElem (A := End (𝟙_ Mat2)) P₂ :=
  isPrimitiveIdempotentElem_of_evalUnit (by
    rw [evalUnit_unitMul]; exact isPrimitiveIdempotentElem_zero_one)

theorem P₁_ne_P₂ : P₁ ≠ P₂ := fun h => by
  have h1 := congrArg (evalUnit (k := ℚ) (A := ℚ × ℚ)) h
  rw [evalUnit_unitMul, evalUnit_unitMul] at h1
  simp at h1

theorem P₁_comp_P₂ : P₁ ≫ P₂ = 0 :=
  evalUnit_injective (k := ℚ) (A := ℚ × ℚ) (by
    show evalUnit ((show End (𝟙_ Mat2) from P₂) * (show End (𝟙_ Mat2) from P₁)) = evalUnit 0
    rw [map_mul, map_zero, evalUnit_unitMul, evalUnit_unitMul]
    simp)

theorem P₂_comp_P₁ : P₂ ≫ P₁ = 0 :=
  evalUnit_injective (k := ℚ) (A := ℚ × ℚ) (by
    show evalUnit ((show End (𝟙_ Mat2) from P₁) * (show End (𝟙_ Mat2) from P₂)) = evalUnit 0
    rw [map_mul, map_zero, evalUnit_unitMul, evalUnit_unitMul]
    simp)

theorem not_isZero_unitComponent_P₁ : ¬IsZero (unitComponent P₁) :=
  not_isZero_unitComponent_of_ne_zero isPrimitiveIdempotentElem_P₁.ne_zero

theorem not_isZero_unitComponent_P₂ : ¬IsZero (unitComponent P₂) :=
  not_isZero_unitComponent_of_ne_zero isPrimitiveIdempotentElem_P₂.ne_zero

theorem isEmpty_unitComponent_P₁_iso_unit : IsEmpty (unitComponent P₁ ≅ 𝟙_ Mat2) :=
  isEmpty_unitComponent_iso_unit isPrimitiveIdempotentElem_P₁.isIdempotentElem.eq P₁_comp_P₂
    isPrimitiveIdempotentElem_P₂.ne_zero

theorem isEmpty_unitComponent_P₁_iso_P₂ : IsEmpty (unitComponent P₁ ≅ unitComponent P₂) :=
  isEmpty_unitComponent_iso isPrimitiveIdempotentElem_P₁.isIdempotentElem.eq
    isPrimitiveIdempotentElem_P₂.isIdempotentElem.eq P₁_comp_P₂ not_isZero_unitComponent_P₂

theorem leftAct_P₁_E₁₂ : (λ_ E₁₂).inv ≫ P₁ ▷ E₁₂ ≫ (λ_ E₁₂).hom = 𝟙 E₁₂ :=
  AlgCat.Bimodules.hom_ext fun m => by
    rw [AlgCat.Bimodules.comp_apply, AlgCat.Bimodules.comp_apply,
      AlgCat.Bimodules.leftUnitor_inv_apply, AlgCat.Bimodules.whiskerRight_tmul,
      AlgCat.Bimodules.leftUnitor_hom_tmul]
    show ((1, 0) * toA (ofA (k := ℚ) (1 : ℚ × ℚ))).1 * (show ℚ from m) = m
    simp only [toA_ofA, mul_one]
    exact one_mul (show ℚ from m)

theorem leftAct_P₂_E₁₂ : (λ_ E₁₂).inv ≫ P₂ ▷ E₁₂ ≫ (λ_ E₁₂).hom = 0 :=
  AlgCat.Bimodules.hom_ext fun m => by
    rw [AlgCat.Bimodules.comp_apply, AlgCat.Bimodules.comp_apply,
      AlgCat.Bimodules.leftUnitor_inv_apply, AlgCat.Bimodules.whiskerRight_tmul,
      AlgCat.Bimodules.leftUnitor_hom_tmul]
    show ((0, 1) * toA (ofA (k := ℚ) (1 : ℚ × ℚ))).1 * (show ℚ from m) = 0
    simp only [toA_ofA, mul_one]
    exact zero_mul (show ℚ from m)

theorem rightAct_P₂_E₁₂ : (ρ_ E₁₂).inv ≫ E₁₂ ◁ P₂ ≫ (ρ_ E₁₂).hom = 𝟙 E₁₂ :=
  AlgCat.Bimodules.hom_ext fun m => by
    rw [AlgCat.Bimodules.comp_apply, AlgCat.Bimodules.comp_apply,
      AlgCat.Bimodules.rightUnitor_inv_apply, AlgCat.Bimodules.whiskerLeft_tmul,
      AlgCat.Bimodules.rightUnitor_hom_tmul]
    show (show ℚ from m) * ((0, 1) * toA (ofA (k := ℚ) (1 : ℚ × ℚ))).2 = m
    simp only [toA_ofA, mul_one]
    exact mul_one (show ℚ from m)

theorem not_isZero_E₁₂ : ¬IsZero E₁₂ := fun h =>
  id_charBimodule_ne_zero (AlgHom.fst ℚ ℚ ℚ) (AlgHom.snd ℚ ℚ ℚ)
    (congrArg Bimod.Hom.hom (h.eq_of_src (𝟙 E₁₂) 0))

theorem E₁₂_mem : componentSubcategory P₁ P₂ E₁₂ :=
  mem_of_acts isPrimitiveIdempotentElem_P₁.isIdempotentElem.eq
    isPrimitiveIdempotentElem_P₂.isIdempotentElem.eq leftAct_P₁_E₁₂ rightAct_P₂_E₁₂

theorem E₁₂_not_mem : ¬componentSubcategory P₂ P₁ E₁₂ := fun h => by
  have h1 := leftAct_eq_id_of_mem isPrimitiveIdempotentElem_P₂.isIdempotentElem.eq h
  rw [leftAct_P₂_E₁₂] at h1
  exact not_isZero_E₁₂ ((IsZero.iff_id_eq_zero _).2 h1.symm)

theorem E₁₂_not_mem_of_left_P₂ (q : 𝟙_ Mat2 ⟶ 𝟙_ Mat2) : ¬componentSubcategory P₂ q E₁₂ :=
  fun h => by
    have h1 := leftAct_eq_id_of_mem isPrimitiveIdempotentElem_P₂.isIdempotentElem.eq h
    rw [leftAct_P₂_E₁₂] at h1
    exact not_isZero_E₁₂ ((IsZero.iff_id_eq_zero _).2 h1.symm)

theorem exists_mem_C₁₂_not_mem_C₂₁ :
    P₁ ≠ P₂ ∧ ∃ X : Mat2, ¬IsZero X ∧ componentSubcategory P₁ P₂ X ∧
      ¬componentSubcategory P₂ P₁ X :=
  ⟨P₁_ne_P₂, E₁₂, not_isZero_E₁₂, E₁₂_mem, E₁₂_not_mem⟩

end Example

end CategoryTheory.MonoidalCategory.MatrixUnitExample
