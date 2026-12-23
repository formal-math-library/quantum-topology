import Canon.CategoryTheory.Monoidal.Fusion.Multiplicity

namespace CategoryTheory.MonoidalCategory

namespace PivotalDualEvaluation

open PivotalCategory

universe v u

noncomputable section

attribute [-instance] hasLeftDualUnit

section Rigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Auxiliary: a composite through the unit, `f ≫ g`, is the tensor of `g` and `f` read through
unitors.
Catalogue: qt-con-composition-map-on-multiplicity-spaces. -/
theorem comp_through_unit {X Y : C} (f : X ⟶ 𝟙_ C) (g : 𝟙_ C ⟶ Y) :
    f ≫ g = (λ_ X).inv ≫ g ▷ X ≫ Y ◁ f ≫ (ρ_ Y).hom := by
  rw [← whisker_exchange_assoc]
  simp only [id_whiskerLeft, whiskerRight_id, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id_assoc, unitors_inv_equal]

/-- Auxiliary: a morphism into the first object of an exact pairing `(P, Y)` is determined by its
pairing with `Y`: `Y ◁ g ≫ ε` determines `g`.
Catalogue: qt-con-composition-map-on-multiplicity-spaces. -/
theorem eq_of_whisker_comp_ev {Z P Y : C} [ExactPairing P Y] {g h : Z ⟶ P}
    (e : Y ◁ g ≫ ε_ P Y = Y ◁ h ≫ ε_ P Y) : g = h := by
  have key : ∀ k : Z ⟶ P, k = (λ_ _).inv ≫ η_ P Y ▷ _ ≫ (α_ _ _ _).hom ≫
      _ ◁ (Y ◁ k ≫ ε_ P Y) ≫ (ρ_ _).hom := by
    intro k
    have z := ExactPairing.evaluation_coevaluation P Y
    calc k = k ≫ (λ_ _).inv ≫ (η_ P Y ▷ _ ≫ (α_ _ _ _).hom ≫
          _ ◁ ε_ P Y) ≫ (ρ_ _).hom := by
          rw [z]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = _ := by
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
          rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
          monoidal
  rw [key g, key h, e]

variable [LeftRigidCategory C]

/-- Auxiliary: `(X ⊗ Y) ◁ hom` of `leftDualTensorIso` carries the nested counit to the rigid counit
of `X ⊗ Y`.
Catalogue: qt-con-composition-map-on-multiplicity-spaces. -/
theorem whisker_leftDualTensorIso_hom (X Y : C) :
    (X ⊗ Y) ◁ (leftDualTensorIso X Y).hom ≫ ε_ ((ᘁY : C) ⊗ (ᘁX : C)) (X ⊗ Y) =
      ε_ (ᘁ(X ⊗ Y) : C) (X ⊗ Y) := by
  have h := @leftAdjointMate_comp_evaluation C _ _ (X ⊗ Y) (X ⊗ Y)
    ⟨(ᘁY : C) ⊗ (ᘁX : C)⟩ (LeftRigidCategory.leftDual (X ⊗ Y)) (𝟙 _)
  rw [id_whiskerRight, Category.id_comp] at h
  exact h

/-- Auxiliary: the inverse of `leftDualTensorIso` carries the rigid counit to the nested counit.
Catalogue: qt-con-composition-map-on-multiplicity-spaces. -/
theorem whisker_leftDualTensorIso_inv (X Y : C) :
    (X ⊗ Y) ◁ (leftDualTensorIso X Y).inv ≫ ε_ (ᘁ(X ⊗ Y) : C) (X ⊗ Y) =
      𝟙 _ ⊗≫ X ◁ (ε_ (ᘁY : C) Y ▷ (ᘁX : C)) ⊗≫ ε_ (ᘁX : C) X := by
  have h := @leftAdjointMate_comp_evaluation C _ _ (X ⊗ Y) (X ⊗ Y)
    (LeftRigidCategory.leftDual (X ⊗ Y)) ⟨(ᘁY : C) ⊗ (ᘁX : C)⟩ (𝟙 _)
  rw [id_whiskerRight, Category.id_comp] at h
  exact h

/-- Auxiliary: the counit of the tensor pairing, written out.
Catalogue: qt-con-composition-map-on-multiplicity-spaces. -/
theorem ev_tensor (X Y : C) : ε_ ((ᘁY : C) ⊗ (ᘁX : C)) (X ⊗ Y) =
    𝟙 _ ⊗≫ X ◁ (ε_ (ᘁY : C) Y ▷ (ᘁX : C)) ⊗≫ ε_ (ᘁX : C) X := rfl

variable (C) in
/-- Auxiliary: the canonical `ᘁ𝟙 ≅ 𝟙` of the rigid dual of the unit, `λ⁻¹ ≫ ε` with inverse
`η ≫ ρ`.
Catalogue: qt-con-composition-map-on-multiplicity-spaces. -/
def unitDualIso : (ᘁ(𝟙_ C) : C) ≅ 𝟙_ C where
  hom := (λ_ _).inv ≫ ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C)
  inv := η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (ρ_ _).hom
  hom_inv_id := by
    calc ((λ_ _).inv ≫ ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C)) ≫ η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (ρ_ _).hom
        = 𝟙 _ ⊗≫ (η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ▷ (ᘁ(𝟙_ C) : C) ≫ (α_ _ _ _).hom ≫
            (ᘁ(𝟙_ C) : C) ◁ ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C)) ⊗≫ 𝟙 _ := by
          rw [Category.assoc, ← Category.assoc (ε_ _ _), comp_through_unit]
          monoidal
      _ = 𝟙 _ := by rw [ExactPairing.evaluation_coevaluation]; monoidal
  inv_hom_id := by
    calc (η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (ρ_ _).hom) ≫ (λ_ _).inv ≫ ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C)
        = 𝟙 _ ⊗≫ ((𝟙_ C) ◁ η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (α_ _ _ _).inv ≫
            ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ := by rw [ExactPairing.coevaluation_evaluation]; monoidal

/-- Auxiliary: the mate of a counit, through `leftDualTensorIso`, is the coevaluation of the next
pairing: `ᘁε_A ≫ L.hom = φ ≫ η_{ᘁA}`.
Catalogue: qt-con-composition-map-on-multiplicity-spaces. -/
theorem leftAdjointMate_ev_comp (A : C) :
    (ᘁ(ε_ (ᘁA : C) A)) ≫ (leftDualTensorIso A (ᘁA : C)).hom =
      (unitDualIso C).hom ≫ η_ (ᘁ(ᘁA) : C) (ᘁA : C) := by
  apply eq_of_whisker_comp_ev (P := (ᘁ(ᘁA) : C) ⊗ (ᘁA : C)) (Y := A ⊗ (ᘁA : C))
  rw [MonoidalCategory.whiskerLeft_comp_assoc, whisker_leftDualTensorIso_hom,
    leftAdjointMate_comp_evaluation, ev_tensor]
  calc ε_ (ᘁA : C) A ▷ _ ≫ ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C)
      = ε_ (ᘁA : C) A ▷ _ ≫ 𝟙_ C ◁ (unitDualIso C).hom ≫ (λ_ _).hom := by
        simp only [unitDualIso, MonoidalCategory.whiskerLeft_comp, Category.assoc,
          id_whiskerLeft, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id,
          Category.comp_id]
    _ = (A ⊗ (ᘁA : C)) ◁ (unitDualIso C).hom ≫ ε_ (ᘁA : C) A ▷ _ ≫ (λ_ _).hom := by
        rw [whisker_exchange_assoc]
    _ = (A ⊗ (ᘁA : C)) ◁ (unitDualIso C).hom ≫ (𝟙 _ ⊗≫ A ◁ ((ᘁA : C) ◁
          η_ (ᘁ(ᘁA) : C) (ᘁA : C) ≫ (α_ _ _ _).inv ≫ ε_ (ᘁ(ᘁA) : C) (ᘁA : C) ▷ (ᘁA : C)) ⊗≫
            ε_ (ᘁA : C) A) := by
        rw [ExactPairing.coevaluation_evaluation]; monoidal
    _ = _ := by monoidal

end Rigid

section Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  [PivotalCategory C]

/-- The pivot-twisted evaluation `ẽ_Y = ε_{ᘁY} ∘ (1 ⊗ i_Y) : ᘁY ⊗ Y ⟶ 𝟙` of an object `Y`, for
the pivotal structure `i = PivotalCategory.pivot` of `C`.
Catalogue: qt-con-composition-map-on-multiplicity-spaces. -/
def pivotEv (Y : C) : (ᘁY : C) ⊗ Y ⟶ 𝟙_ C := (ᘁY : C) ◁ (pivot Y).hom ≫ ε_ (ᘁ(ᘁY) : C) (ᘁY : C)

/-- Auxiliary: dinaturality of `pivotEv` (from `pivot_naturality`).
Catalogue: qt-con-composition-map-on-multiplicity-spaces. -/
theorem pivotEv_dinat {X Y : C} (f : X ⟶ Y) :
    (ᘁY : C) ◁ f ≫ pivotEv Y = (ᘁf) ▷ X ≫ pivotEv X := by
  simp only [pivotEv]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, pivot_naturality,
    MonoidalCategory.whiskerLeft_comp_assoc, leftAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc]

/-- Auxiliary: monoidality of `pivotEv` (from `pivot_tensor`).
Catalogue: qt-con-composition-map-on-multiplicity-spaces. -/
theorem pivotEv_tensor (A B : C) :
    pivotEv (A ⊗ B) = (leftDualTensorIso A B).hom ▷ (A ⊗ B) ≫
      (𝟙 _ ⊗≫ (ᘁB : C) ◁ (pivotEv A ▷ B) ⊗≫ pivotEv B) := by
  simp only [pivotEv]
  rw [pivot_tensor]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [leftAdjointMate_comp_evaluation, whisker_exchange_assoc, whisker_exchange_assoc,
    whisker_leftDualTensorIso_inv]
  congr 1
  rw [tensorHom_def]
  calc _ = 𝟙 _ ⊗≫ (ᘁB : C) ◁ ((ᘁA : C) ◁ (pivot A).hom) ▷ B ⊗≫
        (ᘁB : C) ◁ (((ᘁA : C) ⊗ (ᘁ(ᘁA) : C)) ◁ (pivot B).hom ≫
          ε_ (ᘁ(ᘁA) : C) (ᘁA : C) ▷ (ᘁ(ᘁB) : C)) ⊗≫ ε_ (ᘁ(ᘁB) : C) (ᘁB : C) := by monoidal
    _ = 𝟙 _ ⊗≫ (ᘁB : C) ◁ ((ᘁA : C) ◁ (pivot A).hom) ▷ B ⊗≫
        (ᘁB : C) ◁ (ε_ (ᘁ(ᘁA) : C) (ᘁA : C) ▷ B ≫ 𝟙_ C ◁ (pivot B).hom) ⊗≫
          ε_ (ᘁ(ᘁB) : C) (ᘁB : C) := by rw [whisker_exchange]
    _ = _ := by monoidal

variable (C) in
/-- Auxiliary: the scalar `s = ẽ_𝟙 ∘ (φ⁻¹ ⊗ 1) ∘ λ⁻¹ : 𝟙 ⟶ 𝟙`, with `φ = unitDualIso C`.
Catalogue: qt-con-composition-map-on-multiplicity-spaces. -/
def unitScalar : 𝟙_ C ⟶ 𝟙_ C :=
  (λ_ (𝟙_ C)).inv ≫ (unitDualIso C).inv ▷ 𝟙_ C ≫ pivotEv (𝟙_ C)

/-- Auxiliary: `(i_A ⊗ 1) ≫ ẽ_{ᘁA} = ε_A ≫ s`, from `pivot_naturality` at `ε_A` and
`pivot_tensor` at `(A, ᘁA)`.
Catalogue: qt-con-composition-map-on-multiplicity-spaces. -/
theorem pivot_whiskerRight_pivotEv_scalar (A : C) :
    (pivot A).hom ▷ (ᘁA : C) ≫ pivotEv (ᘁA : C) = ε_ (ᘁA : C) A ≫ unitScalar C := by
  have h := pivotEv_dinat (ε_ (ᘁA : C) A)
  rw [pivotEv_tensor, ← comp_whiskerRight_assoc, leftAdjointMate_ev_comp] at h
  have hA : pivotEv A = (ᘁA : C) ◁ (pivot A).hom ≫ ε_ (ᘁ(ᘁA) : C) (ᘁA : C) := rfl
  calc (pivot A).hom ▷ (ᘁA : C) ≫ pivotEv (ᘁA : C)
      = 𝟙 _ ⊗≫ (pivot A).hom ▷ (ᘁA : C) ⊗≫ (η_ (ᘁ(ᘁA) : C) (ᘁA : C) ▷ (ᘁ(ᘁA) : C) ≫
          (α_ _ _ _).hom ≫ (ᘁ(ᘁA) : C) ◁ ε_ (ᘁ(ᘁA) : C) (ᘁA : C)) ▷ (ᘁA : C) ⊗≫
            pivotEv (ᘁA : C) := by
        rw [ExactPairing.evaluation_coevaluation]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (pivot A).hom ≫ η_ (ᘁ(ᘁA) : C) (ᘁA : C) ▷ (ᘁ(ᘁA) : C)) ▷ (ᘁA : C) ⊗≫
          ((ᘁ(ᘁA) : C) ◁ ε_ (ᘁ(ᘁA) : C) (ᘁA : C)) ▷ (ᘁA : C) ⊗≫ pivotEv (ᘁA : C) := by
        monoidal
    _ = 𝟙 _ ⊗≫ (η_ (ᘁ(ᘁA) : C) (ᘁA : C) ▷ A ≫ ((ᘁ(ᘁA) : C) ⊗ (ᘁA : C)) ◁ (pivot A).hom) ▷
          (ᘁA : C) ⊗≫ ((ᘁ(ᘁA) : C) ◁ ε_ (ᘁ(ᘁA) : C) (ᘁA : C)) ▷ (ᘁA : C) ⊗≫
            pivotEv (ᘁA : C) := by rw [whisker_exchange]
    _ = (λ_ _).inv ≫ (unitDualIso C).inv ▷ _ ≫ ((unitDualIso C).hom ≫
          η_ (ᘁ(ᘁA) : C) (ᘁA : C)) ▷ (A ⊗ (ᘁA : C)) ≫
            (𝟙 _ ⊗≫ (ᘁ(ᘁA) : C) ◁ (pivotEv A ▷ (ᘁA : C)) ⊗≫ pivotEv (ᘁA : C)) := by
        rw [← comp_whiskerRight_assoc, Iso.inv_hom_id_assoc, hA]
        monoidal
    _ = (λ_ _).inv ≫ (unitDualIso C).inv ▷ _ ≫ (ᘁ(𝟙_ C) : C) ◁ ε_ (ᘁA : C) A ≫
          pivotEv (𝟙_ C) := by
        rw [h]
    _ = ε_ (ᘁA : C) A ≫ unitScalar C := by
        rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
        rfl

variable (C) in
/-- Auxiliary: the canonical `𝟙 ≅ ᘁᘁ𝟙`, `φ⁻¹ ≫ ᘁφ` for `φ = unitDualIso C`.
Catalogue: qt-con-composition-map-on-multiplicity-spaces. -/
def unitDoubleDualIso : 𝟙_ C ≅ (ᘁ(ᘁ(𝟙_ C)) : C) where
  hom := (unitDualIso C).inv ≫ leftAdjointMate (unitDualIso C).hom
  inv := leftAdjointMate (unitDualIso C).inv ≫ (unitDualIso C).hom
  hom_inv_id := by
    rw [Category.assoc, ← comp_leftAdjointMate_assoc, Iso.inv_hom_id, leftAdjointMate_id,
      Category.id_comp, Iso.inv_hom_id]
  inv_hom_id := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← comp_leftAdjointMate, Iso.hom_inv_id,
      leftAdjointMate_id]

omit [PivotalCategory C] in
variable (C) in
/-- Auxiliary: the scalar `s` computed at the canonical `𝟙 ≅ ᘁᘁ𝟙` is `1`.
Catalogue: qt-con-composition-map-on-multiplicity-spaces. -/
theorem unit_canonical_trace :
    (λ_ (𝟙_ C)).inv ≫ (unitDualIso C).inv ▷ 𝟙_ C ≫
      (ᘁ(𝟙_ C) : C) ◁ (unitDoubleDualIso C).hom ≫
        ε_ (ᘁ(ᘁ(𝟙_ C)) : C) (ᘁ(𝟙_ C) : C) = 𝟙 _ := by
  simp only [unitDoubleDualIso, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [leftAdjointMate_comp_evaluation, whisker_exchange_assoc, ← comp_whiskerRight_assoc,
    Iso.inv_hom_id, id_whiskerRight, Category.id_comp, ← leftUnitor_inv_naturality_assoc]
  exact (unitDualIso C).inv_hom_id

variable (C) in
/-- Auxiliary: `s = 1`. From `pivot_naturality` at `φ` and the identity
`pivot_whiskerRight_pivotEv_scalar` at `A = 𝟙` (which carries `pivot_tensor`): `u ≫ s = s` for
`u = i_𝟙 ≫ j⁻¹`, and `s = u`, so `u` is an invertible idempotent.
Catalogue: qt-con-composition-map-on-multiplicity-spaces. -/
theorem unitScalar_eq_id : unitScalar C = 𝟙 _ := by
  obtain ⟨u, hu⟩ : ∃ u, u = (pivot (𝟙_ C)).hom ≫ (unitDoubleDualIso C).inv := ⟨_, rfl⟩
  have hi : (pivot (𝟙_ C)).hom = u ≫ (unitDoubleDualIso C).hom := by
    rw [hu, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have : IsIso u := by rw [hu]; infer_instance
  have hsu : unitScalar C = u := by
    simp only [unitScalar, pivotEv]
    rw [hi, MonoidalCategory.whiskerLeft_comp_assoc, ← whisker_exchange_assoc,
      ← leftUnitor_inv_naturality_assoc, unit_canonical_trace, Category.comp_id]
  have h3 : pivotEv (𝟙_ C) = (unitDualIso C).hom ▷ 𝟙_ C ≫ (λ_ _).hom ≫ unitScalar C := by
    simp only [unitScalar, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
  have hb : (λ_ _).hom ≫ (unitDualIso C).hom ≫ unitScalar C =
      (λ_ _).hom ≫ (unitDualIso C).hom ≫ u ≫ unitScalar C := by
    have h1 := pivot_whiskerRight_pivotEv_scalar (𝟙_ C)
    have h2 := pivotEv_dinat (unitDualIso C).hom
    calc (λ_ _).hom ≫ (unitDualIso C).hom ≫ unitScalar C
        = ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ unitScalar C := by
          simp only [unitDualIso, Category.assoc, Iso.hom_inv_id_assoc]
      _ = (u ≫ (unitDualIso C).inv) ▷ _ ≫ (ᘁ(𝟙_ C) : C) ◁ (unitDualIso C).hom ≫
            pivotEv (𝟙_ C) := by
          rw [← h1, hi]
          simp only [unitDoubleDualIso, comp_whiskerRight, Category.assoc]
          rw [h2]
      _ = u ▷ _ ≫ 𝟙_ C ◁ (unitDualIso C).hom ≫ (λ_ _).hom ≫ unitScalar C := by
          rw [h3, whisker_exchange_assoc, ← comp_whiskerRight_assoc, Category.assoc,
            Iso.inv_hom_id, Category.comp_id]
      _ = _ := by
          rw [← whisker_exchange_assoc, unitors_equal, rightUnitor_naturality_assoc,
            ← unitors_equal, leftUnitor_naturality_assoc]
  have hb' : u ≫ u = u ≫ 𝟙 _ := by
    have := (cancel_epi ((λ_ _).hom ≫ (unitDualIso C).hom)).1
      (by have h := hb.symm; simp only [Category.assoc] at h ⊢; exact h)
    rw [hsu] at this
    rw [Category.comp_id]; exact this
  exact hsu.trans ((cancel_epi u).1 hb')

/-- Auxiliary: the evaluation `ε_ (ᘁA) A : A ⊗ ᘁA ⟶ 𝟙` is the pivot-twisted evaluation of `ᘁA`
preceded by the pivotal isomorphism, `(i_A ⊗ 1) ≫ ẽ_{ᘁA} = ε_A` (Selinger, Lemma 4.11).
Catalogue: qt-con-composition-map-on-multiplicity-spaces. -/
theorem pivot_whiskerRight_pivotEv (A : C) :
    (pivot A).hom ▷ (ᘁA : C) ≫ pivotEv (ᘁA : C) = ε_ (ᘁA : C) A := by
  rw [pivot_whiskerRight_pivotEv_scalar, unitScalar_eq_id, Category.comp_id]

end Pivotal

end

end PivotalDualEvaluation

open PivotalCategory PivotalDualEvaluation

variable {C : Type*} [Category C] [MonoidalCategory C] [LeftRigidCategory C] [PivotalCategory C]

/-- For any right dual `Y` of `X` (an exact pairing `(X, Y)`), the canonical isomorphism
`ᘁX ≅ Y`, which is unique among right duals once the pivotal isomorphism `i_X` makes `ᘁX` a right
dual of `X`, carries the evaluation `ε_ (ᘁX) X : X ⊗ ᘁX ⟶ 𝟙` to the pivot-twisted evaluation
`ẽ_Y = ε_{ᘁY} ∘ (1 ⊗ i_Y)` of `Y`, read on `X ⊗ Y` through the canonical `ᘁY ≅ X`.
See more: kirillov-balsam-turaev-viro-extended-tqft, Equation (1.4).
Catalogue: qt-con-composition-map-on-multiplicity-spaces. -/
theorem whiskerLeft_pivotRightDualIso_inv_comp_ev (X Y : C) [ExactPairing X Y] :
    X ◁ (rightDualIso (exactPairingCongrLeft (Y := (ᘁX : C)) (pivot X))
        (inferInstance : ExactPairing X Y)).inv ≫ ε_ (ᘁX : C) X =
      (leftDualIso (inferInstance : ExactPairing (ᘁY : C) Y)
        (inferInstance : ExactPairing X Y)).inv ▷ Y ≫ pivotEv Y := by
  have hφ : (rightDualIso (exactPairingCongrLeft (Y := (ᘁX : C)) (pivot X))
      (inferInstance : ExactPairing X Y)).inv ▷ X ≫
        ((ᘁX : C) ◁ (pivot X).hom ≫ ε_ (ᘁ(ᘁX) : C) (ᘁX : C)) = ε_ X Y := by
    have h := @rightAdjointMate_comp_evaluation C _ _ X X
      (@HasRightDual.mk C _ _ X (ᘁX : C) (exactPairingCongrLeft (Y := (ᘁX : C)) (pivot X)))
      (@HasRightDual.mk C _ _ X Y inferInstance) (𝟙 X)
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
    exact h
  have hψ : Y ◁ (leftDualIso (inferInstance : ExactPairing (ᘁY : C) Y)
      (inferInstance : ExactPairing X Y)).inv ≫ ε_ (ᘁY : C) Y = ε_ X Y := by
    have h := @leftAdjointMate_comp_evaluation C _ _ Y Y inferInstance
      (@HasLeftDual.mk C _ _ Y X inferInstance) (𝟙 Y)
    rw [id_whiskerRight, Category.id_comp] at h
    exact h
  have hmate : (pivot X).hom ≫ (ᘁ(rightDualIso (exactPairingCongrLeft (Y := (ᘁX : C))
      (pivot X)) (inferInstance : ExactPairing X Y)).inv) =
        (leftDualIso (inferInstance : ExactPairing (ᘁY : C) Y)
          (inferInstance : ExactPairing X Y)).inv := by
    apply eq_of_whisker_comp_ev (P := (ᘁY : C)) (Y := Y)
    rw [hψ, MonoidalCategory.whiskerLeft_comp_assoc, leftAdjointMate_comp_evaluation,
      whisker_exchange_assoc]
    exact hφ
  rw [← pivot_whiskerRight_pivotEv X, whisker_exchange_assoc, pivotEv_dinat,
    ← comp_whiskerRight_assoc, hmate]

/-- Under `[PivotalCategory C]`, the canonical isomorphism `ᘁX ≅ Xᘁ` (uniqueness of right duals,
`ᘁX` being a right dual of `X` through the pivotal isomorphism `i_X`) carries the evaluation
`ε_ (ᘁX) X : X ⊗ ᘁX ⟶ 𝟙` of `compositionMap` to the pivot-twisted evaluation
`ẽ_{Xᘁ} = ε_{ᘁ(Xᘁ)} ∘ (1 ⊗ i_{Xᘁ})` of `Xᘁ`, read on `X ⊗ Xᘁ` through the canonical
`ᘁ(Xᘁ) ≅ X`. In the source's dictionary `X* = ᘁX` and `ev_X = ε_ (ᘁX) X : X ⊗ X* ⟶ 𝟙`; read with
the right dual `X* = Xᘁ`, the same `ev_X` is the pivot-twisted evaluation of `Xᘁ`.
See more: kirillov-balsam-turaev-viro-extended-tqft, Equation (1.4).
Catalogue: qt-con-composition-map-on-multiplicity-spaces. -/
theorem whiskerLeft_pivotRightDualIso_inv_comp_ev_rightDual (X : C) [HasRightDual X] :
    X ◁ (rightDualIso (exactPairingCongrLeft (Y := (ᘁX : C)) (pivot X))
        (HasRightDual.exact (X := X))).inv ≫ ε_ (ᘁX : C) X =
      (leftDualIso (@HasLeftDual.exact C _ _ (Xᘁ) (LeftRigidCategory.leftDual (Xᘁ)))
        (HasRightDual.exact (X := X))).inv ▷ (Xᘁ) ≫ pivotEv (Xᘁ) :=
  whiskerLeft_pivotRightDualIso_inv_comp_ev X (Xᘁ)

end CategoryTheory.MonoidalCategory
