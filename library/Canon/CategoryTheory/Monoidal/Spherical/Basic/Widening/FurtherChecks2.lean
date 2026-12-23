import Canon.CategoryTheory.Monoidal.Spherical.Basic


namespace CategoryTheory

open MonoidalCategory

namespace PivotalCategory

universe w v u

section ScalarAction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]

theorem smul_eq_leftUnitor_action (c : k) {X Y : C} (f : X ⟶ Y) :
    c • f = ((λ_ X).inv ≫ (c • 𝟙 (𝟙_ C)) ▷ X ≫ (λ_ X).hom) ≫ f := by
  rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight]
  simp

theorem smul_eq_rightUnitor_action (c : k) {X Y : C} (f : X ⟶ Y) :
    c • f = ((ρ_ X).inv ≫ X ◁ (c • 𝟙 (𝟙_ C)) ≫ (ρ_ X).hom) ≫ f := by
  rw [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id]
  simp

end ScalarAction

section AdditiveSpherical

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  [PivotalCategory C] (k : Type w) [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

theorem exists_ringEquiv_unitEnd [IsAdditiveSpherical C k] :
    ∃ e : k ≃+* End (𝟙_ C), ∀ c : k, e c = c • 𝟙 (𝟙_ C) := by
  have hb : Function.Bijective (algebraMap k (End (𝟙_ C))) := by
    have heq : ⇑(algebraMap k (End (𝟙_ C))) = fun c : k => c • 𝟙 (𝟙_ C) :=
      funext fun c => Algebra.algebraMap_eq_smul_one c
    rw [heq]
    exact IsAdditiveSpherical.bijective_smul_id (C := C) (k := k)
  exact ⟨RingEquiv.ofBijective _ hb, fun c => Algebra.algebraMap_eq_smul_one c⟩

theorem exists_ringEquiv_unitEnd_action [IsAdditiveSpherical C k] :
    ∃ e : k ≃+* End (𝟙_ C), (∀ c : k, e c = c • 𝟙 (𝟙_ C)) ∧
      ∀ (φ : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (f : X ⟶ Y),
        ((λ_ X).inv ≫ φ ▷ X ≫ (λ_ X).hom) ≫ f = e.symm φ • f ∧
        ((ρ_ X).inv ≫ X ◁ φ ≫ (ρ_ X).hom) ≫ f = e.symm φ • f := by
  obtain ⟨e, he⟩ := exists_ringEquiv_unitEnd (C := C) k
  refine ⟨e, he, fun φ X Y f => ?_⟩
  have hφ : φ = e.symm φ • 𝟙 (𝟙_ C) := by
    rw [← he]
    exact (e.apply_symm_apply φ).symm
  constructor
  · conv_lhs => rw [hφ]
    exact (smul_eq_leftUnitor_action k _ f).symm
  · conv_lhs => rw [hφ]
    exact (smul_eq_rightUnitor_action k _ f).symm

end AdditiveSpherical

section Converse

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]

theorem exists_linear_unitEnd
    (h : ∀ (φ : 𝟙_ C ⟶ 𝟙_ C) (X : C),
      (λ_ X).inv ≫ φ ▷ X ≫ (λ_ X).hom = (ρ_ X).inv ≫ X ◁ φ ≫ (ρ_ X).hom) :
    ∃ _ : Linear (End (𝟙_ C)) C, MonoidalLinear (End (𝟙_ C)) C ∧
      ∀ (φ : End (𝟙_ C)) {X Y : C} (f : X ⟶ Y),
        φ • f = ((λ_ X).inv ≫ (φ : 𝟙_ C ⟶ 𝟙_ C) ▷ X ≫ (λ_ X).hom) ≫ f := by
  let l : (𝟙_ C ⟶ 𝟙_ C) → ∀ X : C, X ⟶ X := fun φ X => (λ_ X).inv ≫ φ ▷ X ≫ (λ_ X).hom
  have nat : ∀ (φ : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (g : X ⟶ Y), l φ X ≫ g = g ≫ l φ Y := by
    intro φ X Y g
    simp only [l, Category.assoc]
    rw [← leftUnitor_naturality, ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]
  have comp : ∀ (φ ψ : 𝟙_ C ⟶ 𝟙_ C) (X : C), l (ψ ≫ φ) X = l ψ X ≫ l φ X := by
    intro φ ψ X
    simp [l]
  have lR : ∀ (φ : 𝟙_ C ⟶ 𝟙_ C) (X Y : C), l φ X ▷ Y = l φ (X ⊗ Y) := by
    intro φ X Y
    simp only [l]
    monoidal
  have rL : ∀ (φ : 𝟙_ C ⟶ 𝟙_ C) (X Y : C),
      X ◁ ((ρ_ Y).inv ≫ Y ◁ φ ≫ (ρ_ Y).hom) =
        (ρ_ (X ⊗ Y)).inv ≫ (X ⊗ Y) ◁ φ ≫ (ρ_ (X ⊗ Y)).hom := by
    intro φ X Y
    monoidal
  let M : ∀ X Y : C, Module (End (𝟙_ C)) (X ⟶ Y) := fun X Y =>
    { smul := fun φ f => l φ X ≫ f
      one_smul := fun f => by
        change l (𝟙 _) X ≫ f = f
        simp [l]
      mul_smul := fun φ ψ f => by
        change l (ψ ≫ φ) X ≫ f = l φ X ≫ l ψ X ≫ f
        rw [comp, ← nat φ (l ψ X), Category.assoc]
      smul_zero := fun φ => Limits.comp_zero
      smul_add := fun φ f g => Preadditive.comp_add _ _ _ _ _ _
      add_smul := fun φ ψ f => by
        change l (φ + ψ) X ≫ f = l φ X ≫ f + l ψ X ≫ f
        have hadd : l (φ + ψ) X = l φ X + l ψ X := by
          have hw : (φ + ψ) ▷ X = φ ▷ X + ψ ▷ X :=
            MonoidalPreadditive.add_whiskerRight φ ψ
          simp only [l]
          rw [hw, Preadditive.add_comp, Preadditive.comp_add]
        rw [hadd, Preadditive.add_comp]
      zero_smul := fun f => by
        change l 0 X ≫ f = 0
        simp [l] }
  let L : Linear (End (𝟙_ C)) C :=
    { homModule := M
      smul_comp := fun X Y Z φ f g => Category.assoc (l φ X) f g
      comp_smul := fun X Y Z f φ g => by
        change f ≫ l φ Y ≫ g = l φ X ≫ f ≫ g
        rw [← Category.assoc, ← nat, Category.assoc] }
  refine ⟨L, ⟨fun X Y Z φ f => ?_, fun φ Y Z f X => ?_⟩, fun φ X Y f => rfl⟩
  · change X ◁ (l φ Y ≫ f) = l φ (X ⊗ Y) ≫ X ◁ f
    rw [whiskerLeft_comp]
    congr 1
    simp only [l]
    rw [h φ Y, h φ (X ⊗ Y), rL]
  · change (l φ Y ≫ f) ▷ X = l φ (Y ⊗ X) ≫ f ▷ X
    rw [comp_whiskerRight, lR]

theorem exists_isAdditiveSpherical_unitEnd [LeftRigidCategory C] [PivotalCategory C]
    [IsSpherical C] (hF : IsField (End (𝟙_ C)))
    (h : ∀ (φ : 𝟙_ C ⟶ 𝟙_ C) (X : C),
      (λ_ X).inv ≫ φ ▷ X ≫ (λ_ X).hom = (ρ_ X).inv ≫ X ◁ φ ≫ (ρ_ X).hom) :
    (letI := hF.toField
    ∃ _ : Linear (End (𝟙_ C)) C, ∃ _ : MonoidalLinear (End (𝟙_ C)) C,
      (∀ (φ : End (𝟙_ C)) {X Y : C} (f : X ⟶ Y),
        φ • f = ((λ_ X).inv ≫ (φ : 𝟙_ C ⟶ 𝟙_ C) ▷ X ≫ (λ_ X).hom) ≫ f) ∧
      ((∀ X Y : C, FiniteDimensional (End (𝟙_ C)) (X ⟶ Y)) →
        IsAdditiveSpherical C (End (𝟙_ C)))) := by
  let := hF.toField
  obtain ⟨L, hM, hs⟩ := exists_linear_unitEnd h
  refine ⟨L, hM, hs, fun hfd => ?_⟩
  have hc : ∀ c : End (𝟙_ C), ((λ_ _).inv ≫ c ▷ 𝟙_ C ≫ (λ_ _).hom) ≫ 𝟙 (𝟙_ C) = c := by
    intro c
    rw [Category.comp_id, unitors_inv_equal, unitors_equal, whiskerRight_id]
    simp
  exact ⟨⟨fun a b hab =>
      ((hc a).symm.trans (hs a (𝟙 (𝟙_ C))).symm).trans
        (hab.trans ((hs b (𝟙 (𝟙_ C))).trans (hc b))),
      fun b => ⟨b, (hs b (𝟙 (𝟙_ C))).trans (hc b)⟩⟩,
    hfd⟩

end Converse

end PivotalCategory

end CategoryTheory
