import Canon.CategoryTheory.Monoidal.Fusion.Multiplicity.Widening.Agreement

namespace CategoryTheory.MonoidalCategory

namespace SphericalDimension

open PivotalCategory

universe w v u

noncomputable section

attribute [-instance] hasLeftDualUnit

section Rigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Auxiliary: a composite through the unit, `f ≫ g`, is the tensor of `g` and `f` read through
unitors.
Catalogue: qt-con-consistent-choice-of-square-roots-of-dimensions. -/
theorem comp_through_unit {X Y : C} (f : X ⟶ 𝟙_ C) (g : 𝟙_ C ⟶ Y) :
    f ≫ g = (λ_ X).inv ≫ g ▷ X ≫ Y ◁ f ≫ (ρ_ Y).hom := by
  rw [← whisker_exchange_assoc]
  simp only [id_whiskerLeft, whiskerRight_id, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id_assoc, unitors_inv_equal]

/-- Auxiliary: a morphism into the first object of an exact pairing `(P, Y)` is determined by its
pairing with `Y`: `Y ◁ g ≫ ε` determines `g`.
Catalogue: qt-con-consistent-choice-of-square-roots-of-dimensions. -/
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
Catalogue: qt-con-consistent-choice-of-square-roots-of-dimensions. -/
theorem whisker_leftDualTensorIso_hom (X Y : C) :
    (X ⊗ Y) ◁ (leftDualTensorIso X Y).hom ≫ ε_ ((ᘁY : C) ⊗ (ᘁX : C)) (X ⊗ Y) =
      ε_ (ᘁ(X ⊗ Y) : C) (X ⊗ Y) := by
  have h := @leftAdjointMate_comp_evaluation C _ _ (X ⊗ Y) (X ⊗ Y)
    ⟨(ᘁY : C) ⊗ (ᘁX : C)⟩ (LeftRigidCategory.leftDual (X ⊗ Y)) (𝟙 _)
  rw [id_whiskerRight, Category.id_comp] at h
  exact h

/-- Auxiliary: the inverse of `leftDualTensorIso` carries the rigid counit to the nested counit.
Catalogue: qt-con-consistent-choice-of-square-roots-of-dimensions. -/
theorem whisker_leftDualTensorIso_inv (X Y : C) :
    (X ⊗ Y) ◁ (leftDualTensorIso X Y).inv ≫ ε_ (ᘁ(X ⊗ Y) : C) (X ⊗ Y) =
      𝟙 _ ⊗≫ X ◁ (ε_ (ᘁY : C) Y ▷ (ᘁX : C)) ⊗≫ ε_ (ᘁX : C) X := by
  have h := @leftAdjointMate_comp_evaluation C _ _ (X ⊗ Y) (X ⊗ Y)
    (LeftRigidCategory.leftDual (X ⊗ Y)) ⟨(ᘁY : C) ⊗ (ᘁX : C)⟩ (𝟙 _)
  rw [id_whiskerRight, Category.id_comp] at h
  exact h

/-- Auxiliary: the counit of the tensor pairing, written out.
Catalogue: qt-con-consistent-choice-of-square-roots-of-dimensions. -/
theorem ev_tensor (X Y : C) : ε_ ((ᘁY : C) ⊗ (ᘁX : C)) (X ⊗ Y) =
    𝟙 _ ⊗≫ X ◁ (ε_ (ᘁY : C) Y ▷ (ᘁX : C)) ⊗≫ ε_ (ᘁX : C) X := rfl

variable (C) in
/-- Auxiliary: the canonical `ᘁ𝟙 ≅ 𝟙` of the rigid dual of the unit, `λ⁻¹ ≫ ε` with inverse
`η ≫ ρ`.
Catalogue: qt-con-consistent-choice-of-square-roots-of-dimensions. -/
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
Catalogue: qt-con-consistent-choice-of-square-roots-of-dimensions. -/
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
Catalogue: qt-con-consistent-choice-of-square-roots-of-dimensions. -/
def pivotEv (Y : C) : (ᘁY : C) ⊗ Y ⟶ 𝟙_ C := (ᘁY : C) ◁ (pivot Y).hom ≫ ε_ (ᘁ(ᘁY) : C) (ᘁY : C)

/-- Auxiliary: dinaturality of `pivotEv` (from `pivot_naturality`).
Catalogue: qt-con-consistent-choice-of-square-roots-of-dimensions. -/
theorem pivotEv_dinat {X Y : C} (f : X ⟶ Y) :
    (ᘁY : C) ◁ f ≫ pivotEv Y = (ᘁf) ▷ X ≫ pivotEv X := by
  simp only [pivotEv]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, pivot_naturality,
    MonoidalCategory.whiskerLeft_comp_assoc, leftAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc]

/-- Auxiliary: monoidality of `pivotEv` (from `pivot_tensor`).
Catalogue: qt-con-consistent-choice-of-square-roots-of-dimensions. -/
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
Catalogue: qt-con-consistent-choice-of-square-roots-of-dimensions. -/
def unitScalar : 𝟙_ C ⟶ 𝟙_ C :=
  (λ_ (𝟙_ C)).inv ≫ (unitDualIso C).inv ▷ 𝟙_ C ≫ pivotEv (𝟙_ C)

/-- Auxiliary: `(i_A ⊗ 1) ≫ ẽ_{ᘁA} = ε_A ≫ s`, from `pivot_naturality` at `ε_A` and
`pivot_tensor` at `(A, ᘁA)`.
Catalogue: qt-con-consistent-choice-of-square-roots-of-dimensions. -/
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
Catalogue: qt-con-consistent-choice-of-square-roots-of-dimensions. -/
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
Catalogue: qt-con-consistent-choice-of-square-roots-of-dimensions. -/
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
Catalogue: qt-con-consistent-choice-of-square-roots-of-dimensions. -/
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
Catalogue: qt-con-consistent-choice-of-square-roots-of-dimensions. -/
theorem pivot_whiskerRight_pivotEv (A : C) :
    (pivot A).hom ▷ (ᘁA : C) ≫ pivotEv (ᘁA : C) = ε_ (ᘁA : C) A := by
  rw [pivot_whiskerRight_pivotEv_scalar, unitScalar_eq_id, Category.comp_id]

omit [PivotalCategory C] in
/-- Auxiliary: the composite `(φ⁻¹ ⊗ 1) ∘ λ⁻¹ : 𝟙 ⟶ ᘁ𝟙 ⊗ 𝟙` that opens `unitScalar` is the
coevaluation of the pairing of the unit with its dual.
Catalogue: qt-con-consistent-choice-of-square-roots-of-dimensions. -/
theorem leftUnitor_inv_unitDualIso_inv :
    (λ_ (𝟙_ C)).inv ≫ (unitDualIso C).inv ▷ 𝟙_ C = η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) := by
  rw [unitors_inv_equal, ← rightUnitor_inv_naturality]
  simp [unitDualIso]

end Pivotal

end

end SphericalDimension

open PivotalCategory SphericalDimension

universe w v u

attribute [-instance] hasLeftDualUnit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [LeftRigidCategory C] [PivotalCategory C]

/-- For the pivotal structure of `C`, the left pivotal trace of the identity of `ᘁX` is the
dimension `d_X = (1_X, 1_{X*})` of `X`; no spherical axiom is used.
Catalogue: qt-con-consistent-choice-of-square-roots-of-dimensions. -/
theorem pivotalLeftTrace_id_leftDual (X : C) :
    pivotalLeftTrace (𝟙 (ᘁX : C)) = homPairing k (pivot X) (𝟙 X) (𝟙 (ᘁX : C)) := by
  have h' : pivotEv (ᘁX : C) = (pivot X).inv ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X := by
    rw [← pivot_whiskerRight_pivotEv X, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
      id_whiskerRight, Category.id_comp]
  rw [homPairing_id_id, pivotalLeftTrace, Category.id_comp]
  exact congrArg (η_ (ᘁ(ᘁX : C) : C) (ᘁX : C) ≫ ·) h'

/-- For a spherical pivotal structure (the left and right pivotal traces agree), the dimension of
the dual is the dimension: `d_{X*} = d_X`, read in `End(𝟙)`, for every object `X`.
Catalogue: qt-con-consistent-choice-of-square-roots-of-dimensions. -/
theorem homPairing_pivot_id_leftDual
    (hsph : ∀ {A : C} (f : A ⟶ A), pivotalLeftTrace f = pivotalRightTrace f) (X : C) :
    homPairing k (pivot (ᘁX : C)) (𝟙 (ᘁX : C)) (𝟙 (ᘁ(ᘁX : C) : C)) =
      homPairing k (pivot X) (𝟙 X) (𝟙 (ᘁX : C)) := by
  rw [homPairing_pivot_id_eq_rightTrace k, ← hsph, pivotalLeftTrace_id_leftDual k]

/-- For a spherical pivotal structure, the dimension of the unit is one: `d_𝟙 = 1`, read in
`End(𝟙)` (the dual of the unit is the rigid dual with which `pivot (𝟙_ C)` is formed).
Catalogue: qt-con-consistent-choice-of-square-roots-of-dimensions. -/
theorem homPairing_pivot_id_unit
    (hsph : ∀ {A : C} (f : A ⟶ A), pivotalLeftTrace f = pivotalRightTrace f) :
    homPairing k (pivot (𝟙_ C)) (𝟙 (𝟙_ C)) (𝟙 (ᘁ(𝟙_ C) : C)) = 𝟙 (𝟙_ C) := by
  rw [homPairing_pivot_id_eq_rightTrace k, ← hsph, pivotalLeftTrace, Category.id_comp,
    ← leftUnitor_inv_unitDualIso_inv, Category.assoc]
  exact unitScalar_eq_id C

/-- For a spherical pivotal structure with `End(𝟙) = k`, the scalar dimension of the unit is
`1`.
Catalogue: qt-con-consistent-choice-of-square-roots-of-dimensions. -/
theorem scalarDim_unit_eq_one (hk : Function.Bijective (fun c : k => c • 𝟙 (𝟙_ C)))
    (hsph : ∀ {A : C} (f : A ⟶ A), pivotalLeftTrace f = pivotalRightTrace f) :
    scalarDim k hk (𝟙_ C) = 1 := by
  apply hk.1
  simp only
  rw [← homPairing_pivot_id_eq_scalarDim_smul, one_smul, homPairing_pivot_id_unit k hsph]

/-- For a spherical pivotal structure with `End(𝟙) = k`, the scalar dimension of the dual is the
scalar dimension: `d_{X*} = d_X` for every object `X`.
Catalogue: qt-con-consistent-choice-of-square-roots-of-dimensions. -/
theorem scalarDim_leftDual_eq (hk : Function.Bijective (fun c : k => c • 𝟙 (𝟙_ C)))
    (hsph : ∀ {A : C} (f : A ⟶ A), pivotalLeftTrace f = pivotalRightTrace f) (X : C) :
    scalarDim k hk (ᘁX : C) = scalarDim k hk X := by
  simp only [scalarDim, homPairing_pivot_id_leftDual k hsph X]

end CategoryTheory.MonoidalCategory
