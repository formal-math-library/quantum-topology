/-
Strict monoidal categories with duals are dagger pivotal categories.
-/
import Canon.CategoryTheory.Monoidal.SemistrictDuals
import Canon.Lemmas.CategoryTheory.Dagger.UnitaryPairing

/-!
# Strict monoidal categories with duals are dagger pivotal categories

In a strict monoidal category with duals the dual of an object is its left dual, and every object is
the dual of its dual.  So the category is dagger pivotal.  If it is braided with unitary braiding
and balancing, then its twist is unitary too: the balancing is the right curl of an object, and the
adjoint of the right curl is inverse to the twist.

## Main definitions

* `CategoryTheory.MonoidalCategoryWithDuals.leftRigidCategory`,
  `CategoryTheory.MonoidalCategoryWithDuals.pivotalCategory`: the duals and the pivotal structure.

## Main results

* `CategoryTheory.MonoidalCategoryWithDuals.isDaggerPivotal`: the category is dagger pivotal.
* `CategoryTheory.MonoidalCategoryWithDuals.pivot_hom`: the isomorphism of an object with the dual
  of its dual is the identification of equal objects.
* `CategoryTheory.MonoidalCategoryWithDuals.IsBraidedWithDuals.isUnitary_braidedTwist`: in a braided
  category with duals the twist is unitary.
-/

universe v u

open CategoryTheory MonoidalCategory ExactPairing PivotalCategory TensorCat

namespace CategoryTheory

section Curl

open Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
  [LeftRigidCategory C] [PivotalCategory C] [BraidedCategory C] [IsDaggerBraidedPivotal C]

attribute [local instance] PivotalCategory.pairing

/-- In a dagger braided pivotal category the adjoint of the right curl is inverse to the twist. -/
theorem PivotalCategory.braidedTwist_comp_dagger_rightPartialTrace (X : C) :
    braidedTwist X ≫ (rightPartialTrace X (ᘁX : C) (β_ X X).hom)† = 𝟙 X := by
  rw [dagger_rightPartialTrace, (IsDaggerBraided.isUnitary_braiding X X).dagger_hom,
    braidedTwist_eq_leftPartialTrace]
  exact leftPartialTrace_comp_rightPartialTrace X (ᘁX : C)

/-- In a dagger braided pivotal category the twist is unitary if and only if the right curl is. -/
theorem PivotalCategory.isUnitary_braidedTwist_iff (X : C) :
    IsUnitary (braidedTwist X) ↔ IsUnitary (rightPartialTrace X (ᘁX : C) (β_ X X).hom) := by
  have h := braidedTwist_comp_dagger_rightPartialTrace X
  constructor <;> intro h'
  · have e : (rightPartialTrace X (ᘁX : C) (β_ X X).hom)† = (braidedTwist X)† := by
      rw [← Category.comp_id (braidedTwist X)†, ← h, reassoc_of% h'.dagger_hom_id]
    rwa [← DaggerCategory.dagger_dagger (rightPartialTrace _ _ _), e,
      DaggerCategory.dagger_dagger]
  · rwa [← Category.comp_id (braidedTwist X), ← h'.dagger_hom_id, reassoc_of% h]

end Curl

namespace MonoidalCategoryWithDuals

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (D : MonoidalCategoryWithDuals C)

/-- The adjoints of a monoidal category with duals. -/
@[instance_reducible]
def daggerCategory : DaggerCategory C where
  dagger := D.dagger
  dagger_id X := by
    have h := D.dagger_comp (D.dagger (𝟙 X)) (𝟙 X)
    rw [D.dagger_dagger, Category.comp_id, D.dagger_dagger] at h
    exact h.symm
  dagger_comp := D.dagger_comp
  dagger_dagger := D.dagger_dagger

/-- The unit and the counit of an object pair it with its dual. -/
@[instance_reducible]
def pairing (X : C) : ExactPairing X (D.star X) where
  coevaluation' := D.unit X
  evaluation' := D.counit X
  coevaluation_evaluation' := by
    have h := D.triangle_right X
    rw [Iso.inv_comp_eq, Category.comp_id] at h
    rw [← cancel_mono (λ_ (D.star X)).hom]
    simpa using h
  evaluation_coevaluation' := by
    have h := D.triangle_left X
    rw [Iso.inv_comp_eq, Category.comp_id] at h
    rw [← cancel_mono (ρ_ X).hom]
    simpa using h

/-- The unit of a tensor product is that of the tensor product of the pairings. -/
theorem unit_tensor_eq (X Y : C) :
    letI := D.pairing X
    letI := D.pairing Y
    D.unit (X ⊗ Y) = η_ (X ⊗ Y) (D.star Y ⊗ D.star X) ≫
      (X ⊗ Y) ◁ eqToHom (D.star_tensor X Y).symm := by
  let _ := D.pairing X
  let _ := D.pairing Y
  rw [D.unit_tensor, ExactPairing.tensor_coevaluation]
  have h {A B Z : C} (h : A = B) (h' : Z ⊗ A = Z ⊗ B) : eqToHom h' = Z ◁ eqToHom h := by
    subst h
    simp
  rw [h (D.star_tensor X Y).symm]
  change D.unit X ≫ _ = (D.unit X ⊗≫ (X ◁ D.unit Y) ▷ D.star X ⊗≫ 𝟙 _) ≫ _
  simp [monoidalComp]

variable [IsStrictMonoidal C]

/-- A strict monoidal category with duals is a dagger monoidal category. -/
theorem isDaggerMonoidal :
    letI := D.daggerCategory
    IsDaggerMonoidal C :=
  letI := D.daggerCategory
  { dagger_tensorHom := D.dagger_tensor
    isUnitary_associator X Y Z := by
      rw [IsStrictMonoidal.associator_eq]
      exact .eqToHom _
    isUnitary_leftUnitor X := by
      rw [IsStrictMonoidal.unitor_unit_tensor_eq]
      exact .eqToHom _
    isUnitary_rightUnitor X := by
      rw [IsStrictMonoidal.unitor_tensor_unit_eq]
      exact .eqToHom _ }

/-- The dual of an object is its left dual. -/
@[instance_reducible]
def leftRigidCategory : LeftRigidCategory C where
  leftDual X :=
    { leftDual := D.star X
      exact :=
        letI := D.daggerCategory
        letI := D.isDaggerMonoidal
        letI := D.pairing X
        ExactPairing.dagger X (D.star X) }

/-- The adjoint of the dual of a morphism is the dual of its adjoint. -/
theorem dagger_leftAdjointMate {X Y : C} (f : X ⟶ Y) :
    letI := D.leftRigidCategory
    D.dagger (ᘁf) = ᘁ(D.dagger f) := by
  let _ := D.daggerCategory
  let _ := D.isDaggerMonoidal
  let _ := D.leftRigidCategory
  obtain ⟨g, h₁, h₂⟩ := D.unit_natural f
  have e₁ : AreMates (X₁ := (ᘁY : C)) (X₂ := (ᘁX : C)) g f := h₂.symm
  have e₂ : AreMates (X₁ := (ᘁX : C)) (X₂ := (ᘁY : C)) (D.dagger g) (D.dagger f) := by
    have h := congrArg D.dagger h₁
    rw [D.dagger_comp, D.dagger_comp] at h
    refine (congrArg (· ≫ _) (IsDaggerMonoidal.dagger_whiskerLeft Y g)).symm.trans (h.symm.trans
      (congrArg (· ≫ _) (IsDaggerMonoidal.dagger_whiskerRight f (D.star X))))
  rw [← e₁.ext (areMates_leftAdjointMate f) rfl]
  exact e₂.ext (areMates_leftAdjointMate (D.dagger f)) rfl

/-- The isomorphism between the dual of a tensor product and the tensor product of the duals is the
identification of equal objects. -/
theorem leftDualTensorIso_hom (X Y : C) :
    letI := D.leftRigidCategory
    (leftDualTensorIso X Y).hom = eqToHom (D.star_tensor X Y) := by
  let _ := D.daggerCategory
  let _ := D.isDaggerMonoidal
  let _ := D.leftRigidCategory
  let _ := D.pairing X
  let _ := D.pairing Y
  let p := D.pairing (X ⊗ Y)
  have h₁ : @AreMates C _ _ (D.star (X ⊗ Y)) (X ⊗ Y) (D.star Y ⊗ D.star X) (X ⊗ Y)
      (@ExactPairing.dagger _ _ _ _ _ _ _ p) (ExactPairing.dagger (X ⊗ Y) (D.star Y ⊗ D.star X))
      (eqToHom (D.star_tensor X Y)) (𝟙 _) := by
    have h := congrArg D.dagger (D.unit_tensor_eq X Y)
    rw [D.dagger_comp] at h
    refine Eq.trans ?_ ((h.symm.trans (Category.id_comp _).symm).trans
      (congrArg (· ≫ _) (id_whiskerRight _ _).symm))
    refine congrArg (· ≫ _) (Eq.trans ?_ (IsDaggerMonoidal.dagger_whiskerLeft (X ⊗ Y)
      (eqToHom (D.star_tensor X Y).symm)).symm)
    exact congrArg _ (IsUnitary.dagger_inv (e := eqToIso (D.star_tensor X Y))
      (.eqToHom (D.star_tensor X Y))).symm
  have h₂ := ComplementaryLemmas.DaggerDuals.areMates_dagger_tensor X (D.star X) Y (D.star Y)
  have h₃ := @AreMates.inv C _ _ _ _ _ _ (@ExactPairing.tensor C _ _ _ _ _ _
    (ExactPairing.dagger Y (D.star Y)) (ExactPairing.dagger X (D.star X)))
    (ExactPairing.dagger (X ⊗ Y) (D.star Y ⊗ D.star X)) (Iso.refl _) (Iso.refl _) h₂
  have h₄ := @AreMates.comp C _ _ _ _ _ _ _ _ (@ExactPairing.dagger _ _ _ _ _ _ _ p)
    (ExactPairing.dagger (X ⊗ Y) (D.star Y ⊗ D.star X)) (@ExactPairing.tensor C _ _ _ _ _ _
    (ExactPairing.dagger Y (D.star Y)) (ExactPairing.dagger X (D.star X))) _ _ _ _ h₁ h₃
  refine ((areMates_leftDualTensorIso_hom X Y).ext h₄ (Category.comp_id _).symm).trans
    (Category.comp_id _)

/-- Every object is the dual of its dual. -/
@[instance_reducible]
def pivotalCategory :
    letI := D.leftRigidCategory
    PivotalCategory C :=
  letI := D.daggerCategory
  letI := D.isDaggerMonoidal
  letI := D.leftRigidCategory
  ComplementaryLemmas.DaggerDuals.pivotalCategory D.dagger_leftAdjointMate fun X Y => by
    rw [D.leftDualTensorIso_hom]
    exact .eqToHom _

/-- The isomorphism of an object with the dual of its dual is the identification of equal
objects. -/
theorem pivot_hom (X : C) :
    letI := D.leftRigidCategory
    letI := D.pivotalCategory
    (pivot X).hom = eqToHom (D.star_star X).symm := by
  let _ := D.daggerCategory
  let _ := D.isDaggerMonoidal
  let _ := D.leftRigidCategory
  let _ := D.pivotalCategory
  let _ := ComplementaryLemmas.DaggerDuals.adjointPairing X
  have h : AreMates (X₁ := X) (Y₁ := ᘁX) (X₂ := (ᘁ(ᘁX) : C)) (Y₂ := ᘁX)
      (eqToHom (D.star_star X).symm) (𝟙 _) := by
    have h := congrArg D.dagger (D.dagger_counit X)
    rw [D.dagger_comp] at h
    refine Eq.trans ?_ (h.symm.trans ((Category.id_comp _).symm.trans
      (congrArg (· ≫ _) (id_whiskerRight _ _).symm)))
    refine congrArg (· ≫ _) ?_
    have h' {A B : C} (h : A = B) (h' : D.star X ⊗ B = D.star X ⊗ A) :
        D.star X ◁ eqToHom h = D.dagger (eqToHom h') := by
      subst h
      rw [eqToHom_refl, eqToHom_refl, MonoidalCategory.whiskerLeft_id]
      exact (D.daggerCategory.dagger_id _).symm
    exact h' _ _
  exact (areMates_leftDualIso_hom (ComplementaryLemmas.DaggerDuals.adjointPairing X)
    HasLeftDual.exact).ext h rfl

/-- A strict monoidal category with duals is a dagger pivotal category. -/
theorem isDaggerPivotal :
    letI := D.daggerCategory
    letI := D.leftRigidCategory
    letI := D.pivotalCategory
    IsDaggerPivotal C :=
  letI := D.daggerCategory
  letI := D.isDaggerMonoidal
  letI := D.leftRigidCategory
  letI := D.pivotalCategory
  { dagger_coevaluation := ComplementaryLemmas.DaggerDuals.dagger_coevaluation }

variable [BraidedCategory C]

/-- The balancing of an object is its right curl. -/
theorem balancing_eq_rightPartialTrace (X : C) :
    letI := D.leftRigidCategory
    letI := D.pivotalCategory
    letI := PivotalCategory.pairing X
    D.balancing X = Pivotal.rightPartialTrace X (ᘁX : C) (β_ X X).hom := by
  let _ := D.daggerCategory
  let _ := D.leftRigidCategory
  let _ := D.pivotalCategory
  have := D.isDaggerPivotal
  let _ := PivotalCategory.pairing X
  have e : η_ X (ᘁX : C) = D.unit X :=
    (PivotalCategory.dagger_evaluation X).symm.trans (D.dagger_dagger _)
  rw [Pivotal.rightPartialTrace, e]
  rfl

variable {D}

/-- A strict braided monoidal category with duals is a dagger braided pivotal category. -/
theorem IsBraidedWithDuals.isDaggerBraidedPivotal (h : D.IsBraidedWithDuals) :
    letI := D.daggerCategory
    letI := D.leftRigidCategory
    letI := D.pivotalCategory
    IsDaggerBraidedPivotal C :=
  letI := D.daggerCategory
  letI := D.leftRigidCategory
  letI := D.pivotalCategory
  { D.isDaggerPivotal with
    isUnitary_braiding X Y := ⟨(h.1 X Y).1, (h.1 X Y).2⟩ }

/-- The twist of a strict braided monoidal category with duals is unitary. -/
theorem IsBraidedWithDuals.isUnitary_braidedTwist (h : D.IsBraidedWithDuals) (X : C) :
    letI := D.daggerCategory
    letI := D.leftRigidCategory
    letI := D.pivotalCategory
    CategoryTheory.IsUnitary (braidedTwist X) := by
  let _ := D.daggerCategory
  let _ := D.leftRigidCategory
  let _ := D.pivotalCategory
  have := h.isDaggerBraidedPivotal
  rw [PivotalCategory.isUnitary_braidedTwist_iff, ← D.balancing_eq_rightPartialTrace]
  exact ⟨(h.2 X).1, (h.2 X).2⟩

end MonoidalCategoryWithDuals

end CategoryTheory
