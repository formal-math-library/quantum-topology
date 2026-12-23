/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.GModular.Neutral
import Canon.Lemmas.Pivotal.RigidDuals
import Canon.Lemmas.TensorCat.PivotalDim

/-!
# Traces in the neutral component

The scalar of a closed diagram in the neutral component of a `G`-modular category is the scalar
trace in the category itself, and the scalar trace of a tensor product is the product of the
scalar traces.

## Main results

* `DefectTQFT.GModular.endScalar_ribbonTrace_neutral`: the ribbon trace of the neutral component.
* `DefectTQFT.GModular.scalarTrace_tensorHom`: the trace of a tensor product.
-/

open CategoryTheory MonoidalCategory TensorCat
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality pivotalIso_tensor leftTrace
  leftTrace_smul scalarTrace)

universe w w' v u

noncomputable section

namespace DefectTQFT.GModular

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- **The trace of a tensor product** is the product of the traces. -/
theorem scalarTrace_tensorHom (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) {X Y : C}
    (f : X ⟶ X) (g : Y ⟶ Y) :
    scalarTrace k (f ⊗ₘ g) = scalarTrace k f * scalarTrace k g := by
  have h : leftTrace (f ⊗ₘ g) = leftTrace ((λ_ Y).inv ≫ leftTrace f ▷ Y ≫ (λ_ Y).hom ≫ g) :=
    Pivotal.RigidDuals.loop_left_tensorHom (fun X : C => pivotalIso X)
      (fun X Y => pivotalIso_tensor X Y) f g
  rw [scalarTrace, scalarTrace, scalarTrace, h]
  conv_lhs => rw [← endScalar_smul_id_eq hunit (leftTrace f)]
  rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Iso.inv_hom_id_assoc, leftTrace_smul, endScalar_smul hunit]

variable {G : Type w'} [Group G] {S : BraidedGCrossed k G C}

omit [MonoidalLinear k C] in
/-- **The ribbon trace of the neutral component** is the scalar trace of the category. -/
theorem endScalar_ribbonTrace_neutral (hS : S.IsGModular)
    {X : (S.grading.component 1).FullSubcategory} (f : X ⟶ X) :
    letI := neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    endScalar k (ribbonTrace (pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso
      pivotalIso_naturality) f) = scalarTrace k f.hom := by
  obtain ⟨hγ, hsph, -, -⟩ := hS
  let P := S.grading.component 1
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ := P.pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  have : IsSpherical P.FullSubcategory :=
    P.isSpherical_fullSubcategory fun _ hX => S.grading.rightDual_mem hX
  rw [ribbonTrace, pivotalTwist_hom_app_comp_drinfeldMorphism]
  change endScalar k (PivotalCategoryB.rightTrace f) = _
  rw [← IsSpherical.leftTrace_eq_rightTrace]
  exact endScalar_hom hγ.unit_end _

end DefectTQFT.GModular

end
