/-
Symmetric forms on objects of spherical fusion categories.
-/
import Canon.Lemmas.TensorCat.PivotalRotation
import Canon.Lemmas.TensorCat.SemisimpleSplitEpi
import Canon.Lemmas.TensorCat.SimpleUnit
import Canon.Lemmas.TensorCat.EndScalar
import Canon.TensorCat.SphericalFusion
import Canon.TensorCat.SymmetricFrobenius

/-!
# Symmetric forms

For a form `b : A ⊗ A ⟶ 𝟙` on an object of a pivotal category there are two maps `A ⟶ Aᘁ`, one
through each coevaluation; the form is symmetric when they agree.

* `DefectTQFT.Walls.hom_ext_unit_comp`: in a fusion category a nonzero morphism to the unit is
  detected by a morphism from the unit.
* `DefectTQFT.Walls.FormSymmetric.of_closed`: in a spherical fusion category a form is symmetric
  as soon as its two closures agree on every `g : Aᘁ ⟶ A`.
* `DefectTQFT.Walls.FormSymmetric.trace_swap`: with a copairing `c` of a symmetric form, an
  endomorphism may be put on either leg of the circle `c ≫ b` in a spherical category.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits PivotalCategoryB

attribute [local instance 2000] RightRigidCategory.rightDual

namespace DefectTQFT.Walls

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Detection

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [TensorCat.IsFusion k C]

include k in
/-- In a fusion category a morphism to the unit that kills every morphism from the unit is
zero. -/
theorem eq_zero_of_forall_unit_comp {P : C} (φ : P ⟶ 𝟙_ C)
    (h : ∀ v : 𝟙_ C ⟶ P, v ≫ φ = 0) : φ = 0 := by
  by_contra h0
  have := TensorCat.IsFusion.simple_unit k C
  obtain ⟨a, ha⟩ := TensorCat.IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have : Epi φ := epi_of_nonzero_to_simple h0
  obtain ⟨s, hs⟩ := CategoryTheory.Semisimple.exists_section_of_epi_simple
    (TensorCat.IsSemisimple.isSemisimpleObject P) φ
  exact id_nonzero (𝟙_ C) (hs.symm.trans (h s))

include k in
/-- In a fusion category two morphisms to the unit agree when they agree on every morphism from
the unit. -/
theorem hom_ext_unit_comp {P : C} {φ ψ : P ⟶ 𝟙_ C}
    (h : ∀ v : 𝟙_ C ⟶ P, v ≫ φ = v ≫ ψ) : φ = ψ := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_unit_comp k _ fun v => ?_
  rw [Preadditive.comp_sub, h v, sub_self]

end Detection

/-- A pairing is given by its map to the dual. -/
theorem whiskerRight_curry_evaluation [RightRigidCategory C] {A B : C} (b : A ⊗ B ⟶ 𝟙_ C) :
    ((ρ_ A).inv ≫ A ◁ η_ B (Bᘁ : C) ≫ (α_ A B (Bᘁ : C)).inv ≫ b ▷ (Bᘁ : C) ≫
      (λ_ (Bᘁ : C)).hom) ▷ B ≫ ε_ B (Bᘁ : C) = b := by
  calc
    _ = 𝟙 _ ⊗≫ A ◁ (η_ B (Bᘁ : C) ▷ B) ⊗≫ (b ▷ ((Bᘁ : C) ⊗ B) ≫
          𝟙_ C ◁ ε_ B (Bᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (η_ B (Bᘁ : C) ▷ B ⊗≫ B ◁ ε_ B (Bᘁ : C)) ⊗≫ b := by
      rw [← whisker_exchange]; monoidal
    _ = b := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- A map to the dual is determined by its pairing. -/
theorem curry_injective [RightRigidCategory C] {X A : C} {f g : X ⟶ (Aᘁ : C)}
    (h : f ▷ A ≫ ε_ A (Aᘁ : C) = g ▷ A ≫ ε_ A (Aᘁ : C)) : f = g := by
  have h2 := congrArg (fun f => tensorRightHomEquiv X A (Aᘁ : C) (𝟙_ C) f) h
  simpa [tensorRightHomEquiv_whiskerRight_comp_evaluation] using h2

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- The map `A ⟶ Aᘁ` of a form through the coevaluation of the right dual. -/
def formMapRight {A : C} (b : A ⊗ A ⟶ 𝟙_ C) : A ⟶ (Aᘁ : C) :=
  (ρ_ A).inv ≫ A ◁ η_ A (Aᘁ : C) ≫ (α_ A A (Aᘁ : C)).inv ≫ b ▷ (Aᘁ : C) ≫ (λ_ (Aᘁ : C)).hom

/-- The map `A ⟶ Aᘁ` of a form through the coevaluation of the pivotal structure. -/
def formMapPivotal {A : C} (b : A ⊗ A ⟶ 𝟙_ C) : A ⟶ (Aᘁ : C) :=
  (λ_ A).inv ≫ TensorCat.coevaluationPivotal A ▷ A ≫ (α_ (Aᘁ : C) A A).hom ≫
    (Aᘁ : C) ◁ b ≫ (ρ_ (Aᘁ : C)).hom

/-- The evaluation `A ⊗ Aᘁ ⟶ 𝟙` of the pivotal structure. -/
def evaluationPivotal (A : C) : A ⊗ (Aᘁ : C) ⟶ 𝟙_ C :=
  (pivotalIso A).hom ▷ (Aᘁ : C) ≫ ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C)

/-- A form is symmetric when its two maps to the dual agree. -/
def FormSymmetric {A : C} (b : A ⊗ A ⟶ 𝟙_ C) : Prop :=
  formMapRight b = formMapPivotal b

/-- A Frobenius algebra is symmetric in the sense of `TensorCat.IsDeltaSeparableSymmetric` exactly
when its pairing is a symmetric form. -/
theorem formSymmetric_counit_iff (A : C) [FrobeniusObj A] :
    FormSymmetric (MonObj.mul (X := A) ≫ ComonObj.counit) ↔
      TensorCat.pairingMapRight A (ComonObj.counit (X := A)) =
        TensorCat.pairingMapPivotal A (ComonObj.counit (X := A)) :=
  Iff.rfl

omit [PivotalCategoryB C] in
/-- A form is given by its first map to the dual. -/
theorem formMapRight_evaluation {A : C} (b : A ⊗ A ⟶ 𝟙_ C) :
    formMapRight b ▷ A ≫ ε_ A (Aᘁ : C) = b :=
  whiskerRight_curry_evaluation b

/-- A form is given by its second map to the dual. -/
theorem formMapPivotal_evaluation {A : C} (b : A ⊗ A ⟶ 𝟙_ C) :
    A ◁ formMapPivotal b ≫ evaluationPivotal A = b := by
  let _ := leftDualPairing A
  have hev : evaluationPivotal A = ε_ (Aᘁ : C) A := rfl
  have hco : TensorCat.coevaluationPivotal A = η_ (Aᘁ : C) A := rfl
  simp only [formMapPivotal, hev, hco]
  calc
    _ = 𝟙 _ ⊗≫ (A ◁ η_ (Aᘁ : C) A) ▷ A ⊗≫ ((A ⊗ (Aᘁ : C)) ◁ b ≫
          ε_ (Aᘁ : C) A ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ η_ (Aᘁ : C) A ⊗≫ ε_ (Aᘁ : C) A ▷ A) ▷ A ⊗≫ b := by
      rw [whisker_exchange]; monoidal
    _ = b := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- Every morphism `𝟙 ⟶ V ⊗ A` is the coevaluation of the pivotal structure with a morphism on
its first leg. -/
theorem exists_coevaluationPivotal_comp {A V : C} (v : 𝟙_ C ⟶ V ⊗ A) :
    ∃ g : (Aᘁ : C) ⟶ V, TensorCat.coevaluationPivotal A ≫ g ▷ A = v := by
  let _ := leftDualPairing A
  refine ⟨(λ_ _).inv ≫ (tensorRightHomEquiv (𝟙_ C) (Aᘁ : C) A V).symm v, ?_⟩
  apply (tensorRightHomEquiv (𝟙_ C) (Aᘁ : C) A V).symm.injective
  change (tensorRightHomEquiv (𝟙_ C) (Aᘁ : C) A V).symm (η_ (Aᘁ : C) A ≫ _) = _
  rw [tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight]
  simp

/-- Every endomorphism of a right dual is a mate. -/
theorem exists_rightAdjointMate_eq {A : C} (Q : (Aᘁ : C) ⟶ (Aᘁ : C)) :
    ∃ q : A ⟶ A, rightAdjointMate q = Q := by
  refine ⟨(pivotalIso A).hom ≫ rightAdjointMate Q ≫ (pivotalIso A).inv, ?_⟩
  rw [comp_rightAdjointMate, comp_rightAdjointMate, ← pivotalIso_rightDual_hom_eq,
    Category.assoc, ← Category.assoc, ← pivotalIso_naturality, Category.assoc,
    pivotalIso_rightDual_hom_comp, Category.comp_id]

/-- In a spherical category the two ways of closing an endomorphism of `Aᘁ` against `A`
agree. -/
theorem closure_swap [IsSpherical C] {A : C} (Q : (Aᘁ : C) ⟶ (Aᘁ : C)) :
    η_ A (Aᘁ : C) ≫ A ◁ Q ≫ evaluationPivotal A =
      TensorCat.coevaluationPivotal A ≫ Q ▷ A ≫ ε_ A (Aᘁ : C) := by
  obtain ⟨q, rfl⟩ := exists_rightAdjointMate_eq Q
  rw [coevaluation_comp_rightAdjointMate_assoc, rightAdjointMate_comp_evaluation]
  have h := IsSpherical.leftTrace_eq_rightTrace q
  simp only [leftTrace, rightTrace, comp_whiskerRight, Category.assoc,
    MonoidalCategory.whiskerLeft_comp] at h
  simp only [evaluationPivotal, TensorCat.coevaluationPivotal, Category.assoc]
  exact h.symm

/-- A symmetric form closes in the same way on both sides. -/
theorem FormSymmetric.closed [IsSpherical C] {A : C} {b : A ⊗ A ⟶ 𝟙_ C} (hb : FormSymmetric b)
    (g : (Aᘁ : C) ⟶ A) :
    η_ A (Aᘁ : C) ≫ A ◁ g ≫ b = TensorCat.coevaluationPivotal A ≫ g ▷ A ≫ b := by
  conv_lhs => rw [← formMapPivotal_evaluation b, ← MonoidalCategory.whiskerLeft_comp_assoc,
    closure_swap, ← hb]
  rw [comp_whiskerRight_assoc, formMapRight_evaluation]

/-- In a spherical fusion category a form is symmetric when its two closures agree. -/
theorem FormSymmetric.of_closed (k : Type w) [Field k] [Preadditive C] [Linear k C]
    [TensorCat.IsFusion k C] [IsSpherical C] {A : C} {b : A ⊗ A ⟶ 𝟙_ C}
    (h : ∀ g : (Aᘁ : C) ⟶ A,
      η_ A (Aᘁ : C) ≫ A ◁ g ≫ b = TensorCat.coevaluationPivotal A ≫ g ▷ A ≫ b) :
    FormSymmetric b := by
  change formMapRight b = formMapPivotal b
  suffices hb : formMapRight b ▷ A ≫ ε_ A (Aᘁ : C) = formMapPivotal b ▷ A ≫ ε_ A (Aᘁ : C) by
    exact curry_injective hb
  refine hom_ext_unit_comp k fun v => ?_
  obtain ⟨g, rfl⟩ := exists_coevaluationPivotal_comp v
  rw [formMapRight_evaluation]
  simp only [Category.assoc]
  rw [← h g]
  conv_lhs => rw [← formMapPivotal_evaluation b, ← MonoidalCategory.whiskerLeft_comp_assoc,
    closure_swap, comp_whiskerRight_assoc]

section Copairing

variable {A : C} {b : A ⊗ A ⟶ 𝟙_ C} {c : 𝟙_ C ⟶ A ⊗ A}

omit [PivotalCategoryB C] in
/-- A copairing carried along the first map of its form is the coevaluation of the dual. -/
theorem copairing_comp_formMapRight
    (hl : (λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ b ≫ (ρ_ A).hom = 𝟙 A) :
    c ≫ A ◁ formMapRight b = η_ A (Aᘁ : C) := by
  calc
    _ = 𝟙 _ ⊗≫ (c ▷ 𝟙_ C ≫ (A ⊗ A) ◁ η_ A (Aᘁ : C)) ⊗≫
          A ◁ (b ▷ (Aᘁ : C)) ⊗≫ 𝟙 _ := by
      simp only [formMapRight]; monoidal
    _ = η_ A (Aᘁ : C) ⊗≫ ((λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ b ≫ (ρ_ A).hom) ▷
          (Aᘁ : C) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [hl]; monoidal

/-- A copairing carried along the second map of its form is the coevaluation of the pivotal
structure. -/
theorem copairing_comp_formMapPivotal
    (hr : (ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ b ▷ A ≫ (λ_ A).hom = 𝟙 A) :
    c ≫ formMapPivotal b ▷ A = TensorCat.coevaluationPivotal A := by
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ c ≫ TensorCat.coevaluationPivotal A ▷ (A ⊗ A)) ⊗≫
          ((Aᘁ : C) ◁ b) ▷ A ⊗≫ 𝟙 _ := by
      simp only [formMapPivotal]; monoidal
    _ = TensorCat.coevaluationPivotal A ⊗≫ (Aᘁ : C) ◁
          ((ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ b ▷ A ≫ (λ_ A).hom) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [hr]; monoidal

/-- In a spherical category an endomorphism may be moved from one leg of the circle of a
symmetric form and its copairing to the other. -/
theorem FormSymmetric.trace_swap [IsSpherical C] (hb : FormSymmetric b)
    (hr : (ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ b ▷ A ≫ (λ_ A).hom = 𝟙 A)
    (hl : (λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ b ≫ (ρ_ A).hom = 𝟙 A) (φ : A ⟶ A) :
    c ≫ φ ▷ A ≫ b = c ≫ A ◁ φ ≫ b := by
  have h1 : c ≫ φ ▷ A ≫ b = rightTrace φ := by
    conv_lhs => rw [← formMapPivotal_evaluation b, ← hb, ← whisker_exchange_assoc,
      ← Category.assoc c, copairing_comp_formMapRight hl]
    simp only [rightTrace, evaluationPivotal, comp_whiskerRight, Category.assoc]
  have h2 : c ≫ A ◁ φ ≫ b = leftTrace φ := by
    conv_lhs => rw [← formMapRight_evaluation b, hb, whisker_exchange_assoc,
      ← Category.assoc c, copairing_comp_formMapPivotal hr]
    simp only [leftTrace, TensorCat.coevaluationPivotal, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
  rw [h1, h2, IsSpherical.leftTrace_eq_rightTrace]

end Copairing

end DefectTQFT.Walls
