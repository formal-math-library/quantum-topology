/-
Unitary modular models across the two parts of the library.
-/
import Canon.Bridge.Proofs.TensorCat.Fusion
import Canon.Lemmas.TensorCat.Unitarise.CStarOfPositive
import Canon.Other.Proofs.Category.Modular.Basic
import Canon.Other.Proofs.Category.Unitary
import Canon.Other.Proofs.Lemmas.Category.Modular.MuegerCriterion

/-!
# Unitary modular categories in the two parts of the library

A dagger and a proof of `TensorCat.IsUnitaryModular` are data and axioms on a `ℂ`-linear braided
category, while `Canon.IsUnitary` asserts that some proper monoidal dagger exists for which the
braiding is unitary.  Multiplied by signs of source and target it becomes positive.  A modular
category that is unitary in the latter sense is therefore a unitary modular category, and a category
that it maps onto by a braided linear equivalence has a unitary modular model.

## Main definitions

* `TensorCat.DaggerCategory.ofOther`: the dagger of a unitary structure.

## Main results

* `TensorCat.isUnitary_other`: the dagger of a unitary braided fusion category is a unitary
  structure.
* `TensorCat.exists_isUnitaryBraidedFusion_of_other`,
  `TensorCat.exists_isUnitaryModular_of_other`: a braided fusion category, or a modular category,
  with a unitary structure.
* `TensorCat.exists_unitaryModular_model_of_other`: a braided linear equivalence out of a unitary
  modular category gives a unitary modular model of its target.
-/

universe v u v' u'

namespace TensorCat

open CategoryTheory MonoidalCategory

section Structure

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]

/-- The dagger of a unitary structure, as a conjugate-linear involution of the morphisms. -/
@[reducible]
def DaggerCategory.ofOther (U : Canon.MonoidalUnitaryStructure C) : DaggerCategory C where
  dagger :=
    { toFun := U.dagger
      map_add' := U.dagger_add
      map_smul' := U.dagger_smul }
  dagger_comp := U.dagger_comp
  dagger_dagger := U.dagger_dagger

end Structure

section Existence

/-- The unitary structure given by the dagger of a unitary braided fusion category. -/
theorem isUnitary_other (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C]
    [IsUnitaryBraidedFusion C] : Canon.IsUnitary C :=
  ⟨{ dagger := fun f => DaggerCategory.dagger f
     dagger_comp := DaggerCategory.dagger_comp
     dagger_dagger := DaggerCategory.dagger_dagger
     dagger_add := fun f g => map_add DaggerCategory.dagger f g
     dagger_smul := fun z f => map_smulₛₗ DaggerCategory.dagger z f
     eq_zero_of_dagger_comp_self := fun f h =>
       IsUnitaryFusion.eq_zero_of_dagger_comp_self f h
     dagger_tensorHom := IsUnitaryFusion.dagger_tensorHom
     dagger_associator := IsUnitaryFusion.dagger_associator
     dagger_leftUnitor := IsUnitaryFusion.dagger_leftUnitor
     dagger_rightUnitor := IsUnitaryFusion.dagger_rightUnitor
     dagger_braiding := IsUnitaryBraidedFusion.dagger_braiding }⟩

end Existence

/-- A braided fusion category with a unitary structure is a unitary braided fusion category, with
the dagger of that structure multiplied by signs. -/
theorem exists_isUnitaryBraidedFusion_of_other {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [IsFusion ℂ C]
    (U : Canon.UnitaryStructure C) : ∃ _ : DaggerCategory C, IsUnitaryBraidedFusion C := by
  let d := DaggerCategory.ofOther U.toMonoidalUnitaryStructure
  have : FurtherNotions.IsProperMonoidalDagger C :=
    { eq_zero_of_dagger_comp_self := U.eq_zero_of_dagger_comp_self
      dagger_tensorHom := U.dagger_tensorHom
      dagger_associator := U.dagger_associator
      dagger_leftUnitor := U.dagger_leftUnitor
      dagger_rightUnitor := U.dagger_rightUnitor }
  obtain ⟨t, h₁, h₂, h₃⟩ := exists_resign_isPositiveDagger (C := C)
  have := FurtherNotions.isProperMonoidalDagger_resign t h₁ h₂
  let _ := d.resign t
  exact ⟨inferInstance,
    { FurtherNotions.isUnitaryFusion_of_isPositiveDagger h₃ with
      dagger_braiding := fun X Y =>
        FurtherNotions.resign_dagger_braiding (d := d) t h₂ (U.dagger_braiding X Y) }⟩

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] [Canon.IsModularCategory ℂ C]

/-- A modular category with a unitary structure is a unitary modular category, with the dagger of
that structure multiplied by signs: its Müger centre is trivial because its S-matrix is
invertible. -/
theorem exists_isUnitaryModular_of_other (U : Canon.UnitaryStructure C) :
    letI := IsFusion.of_otherFusionCategory ℂ C
    ∃ _ : DaggerCategory C, IsUnitaryModular C := by
  let _ := IsFusion.of_otherFusionCategory ℂ C
  have := Canon.IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := C)
  obtain ⟨_, h⟩ := exists_isUnitaryBraidedFusion_of_other U
  exact ⟨inferInstance,
    { h with
      hasTrivialMugerCenter := Canon.hasTrivialMuegerCentre_of_isUnit_sMatrix ℂ
        (Canon.IsModularCategory.isUnit_sMatrix (k := ℂ) (C := C)) }⟩

/-- A braided linear equivalence from a unitary modular category makes its source a unitary modular
model of its target. -/
theorem exists_unitaryModular_model_of_other (hC : Canon.IsUnitary C) {Q : Type u'}
    [Category.{v'} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q] [BraidedCategory Q]
    (F : C ⥤ Q) [F.Braided] [F.IsEquivalence] [F.Additive] [F.Linear ℂ] :
    ∃ (U : Type u) (_ : Category.{v} U) (_ : Preadditive U) (_ : Linear ℂ U)
      (_ : MonoidalCategory U) (_ : BraidedCategory U) (_ : IsFusion ℂ U)
      (_ : DaggerCategory U) (G : U ⥤ Q) (_ : G.Braided),
      IsUnitaryModular U ∧ G.IsEquivalence ∧ G.Additive ∧ G.Linear ℂ := by
  obtain ⟨U⟩ := hC
  obtain ⟨d, hd⟩ := exists_isUnitaryModular_of_other U
  exact ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    IsFusion.of_otherFusionCategory ℂ C, d, F, inferInstance, hd, inferInstance, inferInstance,
    inferInstance⟩

end TensorCat
