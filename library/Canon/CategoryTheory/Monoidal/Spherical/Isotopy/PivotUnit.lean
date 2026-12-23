import Canon.CategoryTheory.Monoidal.Graphical.Pivotal

noncomputable section

namespace CategoryTheory.PivotalUnit

open CategoryTheory MonoidalCategory PivotalCategory

attribute [-instance] hasLeftDualUnit

universe v u

section Rigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A composite through the unit, `f ≫ g`, is the tensor of `g` and `f` read through unitors. -/
theorem comp_through_unit {X Y : C} (f : X ⟶ 𝟙_ C) (g : 𝟙_ C ⟶ Y) :
    f ≫ g = (λ_ X).inv ≫ g ▷ X ≫ Y ◁ f ≫ (ρ_ Y).hom := by
  rw [← whisker_exchange_assoc]
  simp only [id_whiskerLeft, whiskerRight_id, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id_assoc, unitors_inv_equal]

/-- A morphism into the first object of an exact pairing `(P, Y)` is determined by its pairing
with `Y`: `Y ◁ g ≫ ε` determines `g`. -/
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

/-- The defining pairing of `leftDualTensorIso`: `(X ⊗ Y) ◁ hom` carries the nested counit to the
rigid counit of `X ⊗ Y`. -/
theorem whisker_leftDualTensorIso_hom (X Y : C) :
    (X ⊗ Y) ◁ (leftDualTensorIso X Y).hom ≫ ε_ ((ᘁY : C) ⊗ (ᘁX : C)) (X ⊗ Y) =
      ε_ (ᘁ(X ⊗ Y) : C) (X ⊗ Y) := by
  have h := @leftAdjointMate_comp_evaluation C _ _ (X ⊗ Y) (X ⊗ Y)
    ⟨(ᘁY : C) ⊗ (ᘁX : C)⟩ (LeftRigidCategory.leftDual (X ⊗ Y)) (𝟙 _)
  rw [id_whiskerRight, Category.id_comp] at h
  exact h

/-- The inverse of `leftDualTensorIso` carries the rigid counit to the nested counit. -/
theorem whisker_leftDualTensorIso_inv (X Y : C) :
    (X ⊗ Y) ◁ (leftDualTensorIso X Y).inv ≫ ε_ (ᘁ(X ⊗ Y) : C) (X ⊗ Y) =
      𝟙 _ ⊗≫ X ◁ (ε_ (ᘁY : C) Y ▷ (ᘁX : C)) ⊗≫ ε_ (ᘁX : C) X := by
  have h := @leftAdjointMate_comp_evaluation C _ _ (X ⊗ Y) (X ⊗ Y)
    (LeftRigidCategory.leftDual (X ⊗ Y)) ⟨(ᘁY : C) ⊗ (ᘁX : C)⟩ (𝟙 _)
  rw [id_whiskerRight, Category.id_comp] at h
  exact h

/-- The counit of the tensor pairing, written out (definitional). -/
theorem ev_tensor (X Y : C) : ε_ ((ᘁY : C) ⊗ (ᘁX : C)) (X ⊗ Y) =
    𝟙 _ ⊗≫ X ◁ (ε_ (ᘁY : C) Y ▷ (ᘁX : C)) ⊗≫ ε_ (ᘁX : C) X := rfl

variable (C) in
/-- The canonical `ᘁ𝟙 ≅ 𝟙` of the rigid dual of the unit: `λ⁻¹ ≫ ε` with inverse `η ≫ ρ`. -/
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

/-- The mate of a counit, through `leftDualTensorIso`, is the coevaluation of the next pairing:
`ᘁε_A ≫ L.hom = φ ≫ η_{ᘁA}`. -/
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

/-- The pivotal counit `ẽ_X = ε_{ᘁX} ∘ (1 ⊗ i_X) : ᘁX ⊗ X → 𝟙`. -/
def pe (X : C) : (ᘁX : C) ⊗ X ⟶ 𝟙_ C := (ᘁX : C) ◁ (pivot X).hom ≫ ε_ (ᘁ(ᘁX) : C) (ᘁX : C)

/-- Dinaturality of `ẽ` (from `pivot_naturality`). -/
theorem pe_dinat {X Y : C} (f : X ⟶ Y) :
    (ᘁY : C) ◁ f ≫ pe Y = (ᘁf) ▷ X ≫ pe X := by
  simp only [pe]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, pivot_naturality,
    MonoidalCategory.whiskerLeft_comp_assoc, leftAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc]

/-- Monoidality of `ẽ` (from `pivot_tensor`). -/
theorem pe_tensor (A B : C) :
    pe (A ⊗ B) = (leftDualTensorIso A B).hom ▷ (A ⊗ B) ≫
      (𝟙 _ ⊗≫ (ᘁB : C) ◁ (pe A ▷ B) ⊗≫ pe B) := by
  simp only [pe]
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
/-- U: the pivotal isomorphism at the unit is the canonical `𝟙 ≅ ᘁᘁ𝟙`, namely
`(unitDualIso C).inv ≫ ᘁ(unitDualIso C).hom`. -/
def PivotUnitProp : Prop :=
  (pivot (𝟙_ C)).hom = (unitDualIso C).inv ≫ leftAdjointMate (unitDualIso C).hom

variable (C) in
/-- H6: `i_{ᘁA} ≫ (i_A)^* = 𝟙`. -/
def PivotLeftDualProp : Prop :=
  ∀ A : C, (pivot (ᘁA)).hom ≫ leftAdjointMate (pivot A).hom = 𝟙 _

/-- H6 at `A` is the evaluation identity `(i_A ⊗ i_{ᘁA}) ≫ ε_{ᘁᘁA} = ε_A`. -/
theorem pivotLeftDual_iff_evaluation (A : C) :
    (pivot (ᘁA)).hom ≫ leftAdjointMate (pivot A).hom = 𝟙 _ ↔
      A ◁ (pivot (ᘁA)).hom ≫ (pivot A).hom ▷ _ ≫ ε_ (ᘁ(ᘁ(ᘁA)) : C) (ᘁ(ᘁA) : C) =
        ε_ (ᘁA : C) A := by
  constructor
  · intro h
    rw [← leftAdjointMate_comp_evaluation, ← MonoidalCategory.whiskerLeft_comp_assoc, h,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · intro h
    apply eq_of_whisker_comp_ev (Y := A)
    rw [MonoidalCategory.whiskerLeft_comp_assoc, leftAdjointMate_comp_evaluation, h,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]

variable (C) in
/-- The scalar `s = ẽ_𝟙 ∘ (φ⁻¹ ⊗ 1) ∘ λ⁻¹ : 𝟙 → 𝟙` (it is `1` exactly when U holds). -/
def unitScalar : 𝟙_ C ⟶ 𝟙_ C :=
  (λ_ (𝟙_ C)).inv ≫ (unitDualIso C).inv ▷ 𝟙_ C ≫ pe (𝟙_ C)

/-- The key identity `(i_A ⊗ 1) ≫ ẽ_{ᘁA} = ε_A ≫ s`, from `pivot_naturality` at `ε_A` and
`pivot_tensor` at `(A, ᘁA)`. -/
theorem pivot_whiskerRight_pe (A : C) :
    (pivot A).hom ▷ (ᘁA : C) ≫ pe (ᘁA : C) = ε_ (ᘁA : C) A ≫ unitScalar C := by
  have h := pe_dinat (ε_ (ᘁA : C) A)
  rw [pe_tensor, ← comp_whiskerRight_assoc, leftAdjointMate_ev_comp] at h
  have hA : pe A = (ᘁA : C) ◁ (pivot A).hom ≫ ε_ (ᘁ(ᘁA) : C) (ᘁA : C) := rfl
  calc (pivot A).hom ▷ (ᘁA : C) ≫ pe (ᘁA : C)
      = 𝟙 _ ⊗≫ (pivot A).hom ▷ (ᘁA : C) ⊗≫ (η_ (ᘁ(ᘁA) : C) (ᘁA : C) ▷ (ᘁ(ᘁA) : C) ≫
          (α_ _ _ _).hom ≫ (ᘁ(ᘁA) : C) ◁ ε_ (ᘁ(ᘁA) : C) (ᘁA : C)) ▷ (ᘁA : C) ⊗≫
            pe (ᘁA : C) := by
        rw [ExactPairing.evaluation_coevaluation]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (pivot A).hom ≫ η_ (ᘁ(ᘁA) : C) (ᘁA : C) ▷ (ᘁ(ᘁA) : C)) ▷ (ᘁA : C) ⊗≫
          ((ᘁ(ᘁA) : C) ◁ ε_ (ᘁ(ᘁA) : C) (ᘁA : C)) ▷ (ᘁA : C) ⊗≫ pe (ᘁA : C) := by monoidal
    _ = 𝟙 _ ⊗≫ (η_ (ᘁ(ᘁA) : C) (ᘁA : C) ▷ A ≫ ((ᘁ(ᘁA) : C) ⊗ (ᘁA : C)) ◁ (pivot A).hom) ▷
          (ᘁA : C) ⊗≫ ((ᘁ(ᘁA) : C) ◁ ε_ (ᘁ(ᘁA) : C) (ᘁA : C)) ▷ (ᘁA : C) ⊗≫
            pe (ᘁA : C) := by rw [whisker_exchange]
    _ = (λ_ _).inv ≫ (unitDualIso C).inv ▷ _ ≫ ((unitDualIso C).hom ≫
          η_ (ᘁ(ᘁA) : C) (ᘁA : C)) ▷ (A ⊗ (ᘁA : C)) ≫
            (𝟙 _ ⊗≫ (ᘁ(ᘁA) : C) ◁ (pe A ▷ (ᘁA : C)) ⊗≫ pe (ᘁA : C)) := by
        rw [← comp_whiskerRight_assoc, Iso.inv_hom_id_assoc, hA]
        monoidal
    _ = (λ_ _).inv ≫ (unitDualIso C).inv ▷ _ ≫ (ᘁ(𝟙_ C) : C) ◁ ε_ (ᘁA : C) A ≫ pe (𝟙_ C) := by
        rw [h]
    _ = ε_ (ᘁA : C) A ≫ unitScalar C := by
        rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
        rfl

/-- H6 follows from `s = 1`. -/
theorem pivotLeftDual_of_unitScalar (hs : unitScalar C = 𝟙 _) (A : C) :
    (pivot (ᘁA)).hom ≫ leftAdjointMate (pivot A).hom = 𝟙 _ := by
  rw [pivotLeftDual_iff_evaluation]
  have h := pivot_whiskerRight_pe A
  rw [hs, Category.comp_id] at h
  rw [← h, whisker_exchange_assoc]
  rfl

variable (C) in
/-- The canonical `𝟙 ≅ ᘁᘁ𝟙`: `φ⁻¹ ≫ ᘁφ` for `φ = unitDualIso C`. -/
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
/-- The scalar `s` computed at the canonical `𝟙 ≅ ᘁᘁ𝟙` is `1`. -/
theorem unit_canonical_trace :
    (λ_ (𝟙_ C)).inv ≫ (unitDualIso C).inv ▷ 𝟙_ C ≫
      (ᘁ(𝟙_ C) : C) ◁ (unitDoubleDualIso C).hom ≫
        ε_ (ᘁ(ᘁ(𝟙_ C)) : C) (ᘁ(𝟙_ C) : C) = 𝟙 _ := by
  simp only [unitDoubleDualIso, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [leftAdjointMate_comp_evaluation, whisker_exchange_assoc, ← comp_whiskerRight_assoc,
    Iso.inv_hom_id, id_whiskerRight, Category.id_comp, ← leftUnitor_inv_naturality_assoc]
  exact (unitDualIso C).inv_hom_id

/-- U and `s = 1`: the pivotal isomorphism at the unit is the canonical one. From
`pivot_naturality` at `φ` and the key identity at `A = 𝟙` (which carries `pivot_tensor`):
`u ≫ s = s` for `u = i_𝟙 ≫ j⁻¹`, and `s = u`, so `u` is an invertible idempotent. -/
theorem pivotUnit_and_unitScalar : PivotUnitProp C ∧ unitScalar C = 𝟙 _ := by
  obtain ⟨u, hu⟩ : ∃ u, u = (pivot (𝟙_ C)).hom ≫ (unitDoubleDualIso C).inv := ⟨_, rfl⟩
  have hi : (pivot (𝟙_ C)).hom = u ≫ (unitDoubleDualIso C).hom := by
    rw [hu, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have : IsIso u := by rw [hu]; infer_instance
  have hsu : unitScalar C = u := by
    simp only [unitScalar, pe]
    rw [hi, MonoidalCategory.whiskerLeft_comp_assoc, ← whisker_exchange_assoc,
      ← leftUnitor_inv_naturality_assoc, unit_canonical_trace, Category.comp_id]
  have h3 : pe (𝟙_ C) = (unitDualIso C).hom ▷ 𝟙_ C ≫ (λ_ _).hom ≫ unitScalar C := by
    simp only [unitScalar, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
  have hb : (λ_ _).hom ≫ (unitDualIso C).hom ≫ unitScalar C =
      (λ_ _).hom ≫ (unitDualIso C).hom ≫ u ≫ unitScalar C := by
    have h1 := pivot_whiskerRight_pe (𝟙_ C)
    have h2 := pe_dinat (unitDualIso C).hom
    calc (λ_ _).hom ≫ (unitDualIso C).hom ≫ unitScalar C
        = ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ unitScalar C := by
          simp only [unitDualIso, Category.assoc, Iso.hom_inv_id_assoc]
      _ = (u ≫ (unitDualIso C).inv) ▷ _ ≫ (ᘁ(𝟙_ C) : C) ◁ (unitDualIso C).hom ≫
            pe (𝟙_ C) := by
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
  have hu1 : u = 𝟙 _ := (cancel_epi u).1 hb'
  refine ⟨?_, hsu.trans hu1⟩
  unfold PivotUnitProp
  rw [hi, hu1, Category.id_comp]
  rfl

/-- U: `i_𝟙` is the canonical `𝟙 ≅ ᘁᘁ𝟙`. -/
theorem pivotUnit : PivotUnitProp C := pivotUnit_and_unitScalar.1

/-- H6 (Selinger, Lemma 4.11): `i_{ᘁA} ≫ (i_A)^* = 𝟙` in every pivotal category. -/
theorem pivotLeftDual : PivotLeftDualProp C :=
  pivotLeftDual_of_unitScalar pivotUnit_and_unitScalar.2

/-- The content of `PivotalCategory.pivot_leftDual` (Selinger, Lemma 4.11;
EGNO, Exercise 4.7.9), proved here under another name: `i_{ᘁV} = ᘁ(i_V⁻¹)` and
`i_{ᘁᘁV} = ᘁᘁ(i_V)`. -/
theorem pivot_leftDual' (V : C) :
    (pivot (ᘁV)).hom = leftAdjointMate (pivot V).inv ∧
      (pivot (ᘁ(ᘁV))).hom = leftAdjointMate (leftAdjointMate (pivot V).hom) := by
  constructor
  · have h := pivotLeftDual (C := C) V
    calc (pivot (ᘁV)).hom
        = (pivot (ᘁV)).hom ≫ leftAdjointMate ((pivot V).inv ≫ (pivot V).hom) := by
          rw [Iso.inv_hom_id, leftAdjointMate_id, Category.comp_id]
      _ = leftAdjointMate (pivot V).inv := by
          rw [comp_leftAdjointMate, reassoc_of% h]
  · have h := pivot_naturality (pivot V).hom
    rw [cancel_epi] at h
    exact h

end Pivotal

end CategoryTheory.PivotalUnit
