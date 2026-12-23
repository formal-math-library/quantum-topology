/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.Orbifold.UnitScalars
import Canon.Lemmas.TensorCat.PivotalCyclic
import Canon.TensorCat.AdditiveSpherical
import Mathlib.Algebra.Field.Equiv
import Mathlib.Algebra.Field.IsField
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Additive spherical categories over the endomorphisms of the unit object

Barrett and Westbury (page 6 of their paper) have no ground field given beforehand: an additive
spherical category is a spherical category with additive composition and tensor product for which
the commutative ring `F` of endomorphisms of the unit object is a field, the category is linear
over `F` and every morphism space is finite-dimensional over `F`.  The class
`CategoryTheory.IsAdditiveSpherical` has a ground field `k` as a parameter.

* `exists_isAdditiveSpherical_iff`: the class holds for some ground field exactly when the
  conditions of the source hold, an endomorphism `a` of the unit object acting on a morphism by
  the tensor product with `a`.  Linearity over `F` has one content: `a` acts alike from the left
  and from the right.
* `act_eq_of_isNonDegenerate`: in a non-degenerate spherical category this is automatic, by the
  equality of the two traces, so that there the conditions are those that the source spells out
  (`exists_isAdditiveSpherical_iff_of_isNonDegenerate`).
-/

universe v u

namespace Checks.AdditiveSphericalScalars

open CategoryTheory MonoidalCategory FurtherTheory.UnitScalars

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Right

/-- The right action of an endomorphism of the unit object is natural. -/
theorem right_naturality (a : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (f : X ⟶ Y) :
    ((ρ_ X).inv ≫ X ◁ a ≫ (ρ_ X).hom) ≫ f = f ≫ (ρ_ Y).inv ≫ Y ◁ a ≫ (ρ_ Y).hom := by
  simp only [Category.assoc]
  rw [← rightUnitor_naturality, whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]

/-- The right action of an endomorphism of the unit object is compatible with a factor on the
left. -/
theorem whiskerLeft_right (a : 𝟙_ C ⟶ 𝟙_ C) (X Y : C) :
    X ◁ ((ρ_ Y).inv ≫ Y ◁ a ≫ (ρ_ Y).hom) =
      (ρ_ (X ⊗ Y)).inv ≫ (X ⊗ Y) ◁ a ≫ (ρ_ (X ⊗ Y)).hom := by
  monoidal

/-- On the unit object itself the right action is the endomorphism. -/
theorem right_unit (a : 𝟙_ C ⟶ 𝟙_ C) : (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ a ≫ (ρ_ (𝟙_ C)).hom = a := by
  rw [← unitors_inv_equal, ← unitors_equal, id_whiskerLeft]
  simp

end Right

section Pivotal

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- An endomorphism of the unit object that acts from the left comes out of the right trace. -/
theorem rightTrace_act_comp (a : 𝟙_ C ⟶ 𝟙_ C) {X : C} (f : X ⟶ X) :
    PivotalCategoryB.rightTrace (act a X ≫ f) = a ≫ PivotalCategoryB.rightTrace f := by
  unfold PivotalCategoryB.rightTrace
  rw [Category.assoc, comp_whiskerRight, act_whiskerRight, Category.assoc, ← Category.assoc,
    ← act_naturality, act_unit, Category.assoc]

/-- An endomorphism of the unit object that acts from the right comes out of the left trace. -/
theorem leftTrace_right_comp (a : 𝟙_ C ⟶ 𝟙_ C) {X : C} (f : X ⟶ X) :
    PivotalCategoryB.leftTrace (((ρ_ X).inv ≫ X ◁ a ≫ (ρ_ X).hom) ≫ f) =
      a ≫ PivotalCategoryB.leftTrace f := by
  unfold PivotalCategoryB.leftTrace
  rw [← Category.assoc (PivotalCategoryB.pivotalIso X).inv, ← right_naturality, Category.assoc,
    MonoidalCategory.whiskerLeft_comp, whiskerLeft_right, Category.assoc, ← Category.assoc,
    ← right_naturality, right_unit, Category.assoc]

variable [Preadditive C] [MonoidalPreadditive C]

/-- **The scalars act alike from both sides.**  In a non-degenerate spherical category an
endomorphism of the unit object acts on every object alike from the left and from the right: the
two actions have the same trace against every endomorphism. -/
theorem act_eq_of_isNonDegenerate [IsSpherical C] (h : IsNonDegenerate C) (a : 𝟙_ C ⟶ 𝟙_ C)
    (X : C) : act a X = (ρ_ X).inv ≫ X ◁ a ≫ (ρ_ X).hom := by
  refine sub_eq_zero.1 ((h X X).1 _ fun g => ?_)
  have hsub : ∀ f f' : X ⟶ X, PivotalCategoryB.leftTrace (f - f') =
      PivotalCategoryB.leftTrace f - PivotalCategoryB.leftTrace f' := fun f f' =>
    eq_sub_of_add_eq (by rw [← PivotalCategoryB.leftTrace_add, sub_add_cancel])
  rw [Preadditive.sub_comp, hsub, leftTrace_right_comp, IsSpherical.leftTrace_eq_rightTrace,
    rightTrace_act_comp, IsSpherical.leftTrace_eq_rightTrace, sub_self]

/-- **The definition of the source.**  A spherical category with additive composition and tensor
product is an additive spherical category over some field exactly when the endomorphisms of the
unit object form a field `F`, an endomorphism of the unit object acts alike from the left and
from the right, so that the category is linear over `F`, and every morphism space is
finite-dimensional over `F`: every morphism is a linear combination, with coefficients in `F`, of
the members of some finite set. -/
theorem exists_isAdditiveSpherical_iff [IsSpherical C] :
    (∃ (k : Type v) (_ : Field k) (_ : Linear k C) (_ : MonoidalLinear k C),
        IsAdditiveSpherical k C) ↔
      IsField (End (𝟙_ C)) ∧
        (∀ (a : 𝟙_ C ⟶ 𝟙_ C) (X : C), act a X = (ρ_ X).inv ≫ X ◁ a ≫ (ρ_ X).hom) ∧
        ∀ X Y : C, ∃ s : Finset (X ⟶ Y), ∀ f : X ⟶ Y, ∃ c : (X ⟶ Y) → (𝟙_ C ⟶ 𝟙_ C),
          f = ∑ g ∈ s, act (c g) X ≫ g := by
  constructor
  · rintro ⟨k, _, _, _, h⟩
    have hact : ∀ (c : k) (X : C), act (c • 𝟙 (𝟙_ C)) X = c • 𝟙 X := fun c X => by
      rw [act, MonoidalLinear.smul_whiskerRight, id_whiskerRight]
      simp
    have hright : ∀ (c : k) (X : C),
        (ρ_ X).inv ≫ X ◁ (c • 𝟙 (𝟙_ C)) ≫ (ρ_ X).hom = c • 𝟙 X := fun c X => by
      rw [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id]
      simp
    have hsurj : ∀ a : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, c • 𝟙 (𝟙_ C) = a := fun a => by
      obtain ⟨c, hc⟩ := h.algebraMap_bijective.2 a
      exact ⟨c, (Algebra.algebraMap_eq_smul_one c).symm.trans hc⟩
    refine ⟨?_, fun a X => ?_, fun X Y => ?_⟩
    · exact MulEquiv.isField (Field.toIsField k)
        (RingEquiv.ofBijective _ h.algebraMap_bijective).symm.toMulEquiv
    · obtain ⟨c, rfl⟩ := hsurj a
      rw [hact, hright]
    · obtain ⟨s, hs⟩ := (h.finite_hom X Y).fg_top
      refine ⟨s, fun f => ?_⟩
      obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 (hs.ge (Submodule.mem_top (x := f)))
      refine ⟨fun g => c g • 𝟙 (𝟙_ C), hc.symm.trans (Finset.sum_congr rfl fun g _ => ?_)⟩
      rw [hact, Linear.smul_comp, Category.id_comp]
  · rintro ⟨hF, hact, hfin⟩
    let F : Field (End (𝟙_ C)) := hF.toField
    let L : Linear (End (𝟙_ C)) C := linear
    have hsmul : ∀ (a : End (𝟙_ C)) {X Y : C} (f : X ⟶ Y), a • f = act a X ≫ f :=
      fun _ _ _ _ => rfl
    have M : MonoidalLinear (End (𝟙_ C)) C :=
      { whiskerLeft_smul := fun X Y Z a f => by
          rw [hsmul, hsmul, MonoidalCategory.whiskerLeft_comp, hact, hact, whiskerLeft_right]
        smul_whiskerRight := fun a Y Z f X => by
          rw [hsmul, hsmul, comp_whiskerRight, act_whiskerRight] }
    refine ⟨End (𝟙_ C), F, L, M, ⟨?_, fun X Y => ?_⟩⟩
    · have hid : ∀ a : End (𝟙_ C), @algebraMap (End (𝟙_ C)) (End (𝟙_ C)) _ _
          (Linear.instAlgebraEnd (𝟙_ C)) a = a := fun a => by
        change act a (𝟙_ C) ≫ 𝟙 _ = a
        rw [Category.comp_id, act_unit]
      exact ⟨fun a b hab => (hid a).symm.trans (hab.trans (hid b)), fun a => ⟨a, hid a⟩⟩
    · obtain ⟨s, hs⟩ := hfin X Y
      refine ⟨⟨s, eq_top_iff.2 fun f _ => ?_⟩⟩
      obtain ⟨c, hc⟩ := hs f
      rw [hc]
      refine Submodule.sum_mem _ fun g hg => ?_
      rw [← hsmul (c g) g]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hg)

/-- **The definition of the source, for non-degenerate categories.**  A non-degenerate spherical
category with additive composition and tensor product is an additive spherical category over some
field exactly when the endomorphisms of the unit object form a field and every morphism space is
finite-dimensional over it. -/
theorem exists_isAdditiveSpherical_iff_of_isNonDegenerate [IsSpherical C]
    (h : IsNonDegenerate C) :
    (∃ (k : Type v) (_ : Field k) (_ : Linear k C) (_ : MonoidalLinear k C),
        IsAdditiveSpherical k C) ↔
      IsField (End (𝟙_ C)) ∧
        ∀ X Y : C, ∃ s : Finset (X ⟶ Y), ∀ f : X ⟶ Y, ∃ c : (X ⟶ Y) → (𝟙_ C ⟶ 𝟙_ C),
          f = ∑ g ∈ s, act (c g) X ≫ g := by
  rw [exists_isAdditiveSpherical_iff]
  exact and_congr_right fun _ => and_iff_right (act_eq_of_isNonDegenerate h)

end Pivotal

end Checks.AdditiveSphericalScalars
