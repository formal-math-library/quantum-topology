/-
Pivotal structures as isomorphisms of monoidal functors, and the traces of a pivotal category.
-/
import Canon.Lemmas.TensorCat.PivotalOfDuals
import Canon.Lemmas.TensorCat.SignedPointed
import Canon.TensorCat.QuadrupleDual

/-!
# Pivotal categories and their traces

`CategoryTheory.PivotalCategoryB` asks for natural isomorphisms `X ≅ Xᘁᘁ` that are compatible with
tensor products.  A pivotal structure is usually an isomorphism of monoidal functors from the
identity to the double dual (Etingof–Gelaki–Nikshych–Ostrik, Definition 4.7.7), which is also
compatible with the unit object, or a second duality between each object and its dual such that the
left and the right dual functor agree as monoidal functors (Geer–Patureau-Mirand–Virelizier, 1.1).
The three notions agree, and so do the traces.

Barrett and Westbury write the traces of a pivotal category with the coevaluations alone: each
evaluation is the dual of a coevaluation, through the canonical isomorphisms that identify the
double dual of an object with the object and the dual of a product with the product of the duals in
the opposite order.  These are the traces of the library.

## Main results

* `Checks.PivotalCategory.equivMonoidalIso`: the pivotal structures are the isomorphisms of monoidal
  functors from the identity functor to the double dual functor.
* `Checks.PivotalCategory.equivTwoSidedDuals`: they are the second dualities between the objects and
  their duals for which the two dual functors agree.
* `Checks.PivotalCategory.leftTrace_equivTwoSidedDuals_symm` and
  `Checks.PivotalCategory.rightTrace_equivTwoSidedDuals_symm`: the traces through the two dualities.
* `Checks.PivotalCategory.leftTrace_eq` and `Checks.PivotalCategory.rightTrace_eq`: the traces of
  Barrett and Westbury, Definition 2.4.
-/

universe v u

namespace Checks.PivotalCategory

open CategoryTheory MonoidalCategory PivotalCategoryB TensorCat

attribute [local instance 2000] RightRigidCategory.rightDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section MonoidalIso

/-- A natural isomorphism from the identity functor to the double dual functor is one of monoidal
functors when it is compatible with tensor products and with the unit object. -/
def IsMonoidalIso (a : 𝟭 C ≅ doubleDualFunctor C) : Prop :=
  letI : (doubleDualFunctor C).Monoidal := (doubleRightDualCore C).toMonoidal
  NatTrans.IsMonoidal a.hom

/-- The components of an isomorphism of monoidal functors to the double dual are compatible with
the comparison of the double dual of a tensor product. -/
theorem IsMonoidalIso.tensor {a : 𝟭 C ≅ doubleDualFunctor C} (h : IsMonoidalIso a) (X Y : C) :
    a.hom.app (X ⊗ Y) ≫ doubleDualTensorHom X Y = a.hom.app X ⊗ₘ a.hom.app Y := by
  have h' : 𝟙 (X ⊗ Y) ≫ a.hom.app (X ⊗ Y) =
    (a.hom.app X ⊗ₘ a.hom.app Y) ≫ (asIso (doubleDualTensorHom X Y)).inv :=
    NatTrans.IsMonoidal.tensor (self := h) X Y
  rw [Category.id_comp] at h'
  exact (Iso.eq_comp_inv _).1 h'

/-- The isomorphism to the double dual of a pivotal category is one of monoidal functors. -/
theorem isMonoidalIso_pivotalIso [PivotalCategoryB C] :
    IsMonoidalIso (NatIso.ofComponents (pivotalIso (C := C)) pivotalIso_naturality) := by
  let : (doubleDualFunctor C).Monoidal := (doubleRightDualCore C).toMonoidal
  refine { unit := ?_, tensor := fun X Y => ?_ }
  · change 𝟙 _ ≫ (pivotalIso (𝟙_ C)).hom = (doubleDualUnitIso C).inv
    rw [Category.id_comp, ← cancel_mono (doubleDualUnitIso C).hom, pivotalIso_unit_hom_comp,
      Iso.inv_hom_id]
  · change 𝟙 _ ≫ (pivotalIso (X ⊗ Y)).hom =
      ((pivotalIso X).hom ⊗ₘ (pivotalIso Y).hom) ≫ inv (doubleDualTensorHom X Y)
    rw [Category.id_comp, IsIso.eq_comp_inv, pivotalIso_tensor]

variable (C) in
/-- The pivotal structures of a right rigid monoidal category are the isomorphisms of monoidal
functors from the identity functor to the double dual functor. -/
def equivMonoidalIso :
    PivotalCategoryB C ≃ {a : 𝟭 C ≅ doubleDualFunctor C // IsMonoidalIso a} where
  toFun _ := ⟨NatIso.ofComponents pivotalIso pivotalIso_naturality, isMonoidalIso_pivotalIso⟩
  invFun a :=
    { pivotalIso := fun X => a.1.app X
      pivotalIso_naturality := fun f => a.1.hom.naturality f
      pivotalIso_tensor := a.2.tensor }
  left_inv _ := rfl
  right_inv _ := rfl

end MonoidalIso

section TwoSidedDuals

variable (C) in
/-- Two-sided duals in a right rigid monoidal category: evaluations `X ⊗ Xᘁ ⟶ 𝟙` and coevaluations
`𝟙 ⟶ Xᘁ ⊗ X` beside those of the right duals `Xᘁ`, such that the left dual of each morphism is its
right dual and the left duality of a tensor product is that of its factors, through the canonical
isomorphism of the right duals. -/
structure TwoSidedDuals where
  /-- The second duality between `X` and `Xᘁ`. -/
  pairing (X : C) : ExactPairing (Xᘁ : C) X
  /-- The left dual of a morphism is its right dual. -/
  evaluation_natural {X Y : C} (f : X ⟶ Y) :
    f ▷ (Yᘁ : C) ≫ (pairing Y).evaluation' = X ◁ fᘁ ≫ (pairing X).evaluation'
  /-- The two dualities of a tensor product are those of its factors. -/
  evaluation_tensor (X Y : C) :
    (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫ (pairing (X ⊗ Y)).evaluation' =
      (@ExactPairing.tensor _ _ _ (Yᘁ : C) (Xᘁ : C) Y X (pairing Y) (pairing X)).evaluation'

omit [RightRigidCategory C] in
/-- Two dualities between two objects with the same evaluation are equal. -/
theorem exactPairing_ext {X Y : C} {p q : ExactPairing X Y} (h : p.evaluation' = q.evaluation') :
    p = q := by
  have h1 : (rightDualIso p q).hom = 𝟙 Y := by
    apply @eq_of_whiskerRight_comp_evaluation_eq C _ _ Y X Y q
    rw [rightDualIso_hom_whiskerRight_evaluation, id_whiskerRight, Category.id_comp]
    exact h
  have h2 : (rightDualIso p q).inv = 𝟙 Y := by
    have h' := (rightDualIso p q).hom_inv_id
    rwa [h1, Category.id_comp] at h'
  have h3 := coevaluation_comp_whiskerLeft_rightDualIso_inv p q
  rw [h2, MonoidalCategory.whiskerLeft_id, Category.comp_id] at h3
  cases p
  cases q
  congr 1
  exact h3.symm

/-- Two-sided duals are determined by their evaluations. -/
theorem TwoSidedDuals.ext {D E : TwoSidedDuals C}
    (h : ∀ X, (D.pairing X).evaluation' = (E.pairing X).evaluation') : D = E := by
  cases D
  cases E
  congr 1
  exact funext fun X => exactPairing_ext (h X)

/-- A pivotal structure is determined by its isomorphisms. -/
theorem pivotal_ext {P Q : PivotalCategoryB C}
    (h : ∀ X, (P.pivotalIso X).hom = (Q.pivotalIso X).hom) : P = Q := by
  cases P
  cases Q
  congr 1
  exact funext fun X => Iso.ext (h X)

/-- The evaluation of the second duality of a pivotal category is natural. -/
theorem whiskerRight_comp_evaluation [PivotalCategoryB C] {X Y : C} (f : X ⟶ Y) :
    f ▷ (Yᘁ : C) ≫ (pivotalIso Y).hom ▷ (Yᘁ : C) ≫ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) =
      X ◁ fᘁ ≫ (pivotalIso X).hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
  rw [← comp_whiskerRight_assoc, pivotalIso_naturality, comp_whiskerRight_assoc,
    rightAdjointMate_comp_evaluation, whisker_exchange_assoc]

/-- The second duality of a pivotal category. -/
def twoSidedDuals [PivotalCategoryB C] : TwoSidedDuals C where
  pairing X := exactPairingCongrRight (pivotalIso X)
  evaluation_natural f := whiskerRight_comp_evaluation f
  evaluation_tensor := Pivotal.RigidDuals.tensor_evaluation_congrRight (fun X : C => pivotalIso X)
    fun X Y => pivotalIso_tensor X Y

variable (C) in
/-- The pivotal structures of a right rigid monoidal category are the two-sided duals. -/
def equivTwoSidedDuals : PivotalCategoryB C ≃ TwoSidedDuals C where
  toFun _ := twoSidedDuals
  invFun D := ofLeftDualPairings D.pairing D.evaluation_natural D.evaluation_tensor
  left_inv P := pivotal_ext fun X => eq_of_whiskerRight_comp_evaluation_eq
    (isoOfLeftDualPairing_hom_evaluation (exactPairingCongrRight (P.pivotalIso X)))
  right_inv D := TwoSidedDuals.ext fun X => isoOfLeftDualPairing_hom_evaluation (D.pairing X)

/-- The left trace of `f` closes the loop with the coevaluation of the second duality and the
evaluation of the first. -/
theorem leftTrace_equivTwoSidedDuals_symm (D : TwoSidedDuals C) {X : C} (f : X ⟶ X) :
    @leftTrace C _ _ _ ((equivTwoSidedDuals C).symm D) X f =
      (D.pairing X).coevaluation' ≫ (Xᘁ : C) ◁ f ≫ ε_ X (Xᘁ : C) :=
  leftTrace_ofLeftDualPairings D.pairing D.evaluation_natural D.evaluation_tensor f

/-- The right trace of `f` closes the loop with the coevaluation of the first duality and the
evaluation of the second. -/
theorem rightTrace_equivTwoSidedDuals_symm (D : TwoSidedDuals C) {X : C} (f : X ⟶ X) :
    @rightTrace C _ _ _ ((equivTwoSidedDuals C).symm D) X f =
      η_ X (Xᘁ : C) ≫ f ▷ (Xᘁ : C) ≫ (D.pairing X).evaluation' :=
  rightTrace_ofLeftDualPairings D.pairing D.evaluation_natural D.evaluation_tensor f

end TwoSidedDuals

section Traces

variable [PivotalCategoryB C] {X : C}

/-- The right trace of Barrett and Westbury: the coevaluation of `X`, the endomorphism, and the
dual of the coevaluation, after `X ⊗ Xᘁ ≅ Xᘁᘁ ⊗ Xᘁ ≅ (X ⊗ Xᘁ)ᘁ`. -/
theorem rightTrace_eq (f : X ⟶ X) :
    rightTrace f = η_ X (Xᘁ : C) ≫ f ▷ (Xᘁ : C) ≫
      ((pivotalIso X).hom ▷ (Xᘁ : C) ≫ (rightDualTensorIso X (Xᘁ : C)).inv) ≫
        (η_ X (Xᘁ : C))ᘁ ≫ (unitIsoRightDual (C := C)).inv := by
  rw [Category.assoc, reassoc_of% rightDualTensorIso_inv_comp_rightAdjointMate_coevaluation X,
    Iso.hom_inv_id, Category.comp_id, ← comp_whiskerRight_assoc]
  rfl

/-- The left trace of Barrett and Westbury: the coevaluation of `Xᘁ`, the endomorphism, and the
dual of the coevaluation, after `Xᘁᘁ ≅ X` and `Xᘁ ⊗ X ≅ Xᘁᘁᘁ ⊗ Xᘁᘁ ≅ (Xᘁ ⊗ Xᘁᘁ)ᘁ`. -/
theorem leftTrace_eq (f : X ⟶ X) :
    leftTrace f = η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ (pivotalIso X).inv ≫ (Xᘁ : C) ◁ f ≫
      (((pivotalIso (Xᘁ : C)).hom ⊗ₘ (pivotalIso X).hom) ≫
        (rightDualTensorIso (Xᘁ : C) ((Xᘁ : C)ᘁ : C)).inv) ≫
          (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C))ᘁ ≫ (unitIsoRightDual (C := C)).inv := by
  have h : ((pivotalIso (Xᘁ : C)).hom ⊗ₘ (pivotalIso X).hom) ≫
      ε_ ((Xᘁ : C)ᘁ : C) (((Xᘁ : C)ᘁ : C)ᘁ : C) = ε_ X (Xᘁ : C) := by
    have h1 : (pivotalIso (Xᘁ : C)).inv = ((pivotalIso X).hom)ᘁ :=
      Pivotal.RigidDuals.inv_rightDual (fun X : C => pivotalIso X)
        (fun f => pivotalIso_naturality f) (fun X Y => pivotalIso_tensor X Y) X
    rw [MonoidalCategory.tensorHom_def, Category.assoc, ← rightAdjointMate_comp_evaluation, ← h1,
      ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
  rw [Category.assoc,
    reassoc_of% rightDualTensorIso_inv_comp_rightAdjointMate_coevaluation (Xᘁ : C),
    Iso.hom_inv_id, Category.comp_id, h, ← MonoidalCategory.whiskerLeft_comp_assoc]
  rfl

end Traces

end Checks.PivotalCategory
