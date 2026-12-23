/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.RT.Existence
import Canon.Lemmas.DefectTQFT.GModular.Anomaly
import Canon.Lemmas.DefectTQFT.HQFT.NeutralRank
import Canon.Lemmas.TensorCat.ModularityCriterion
import Canon.Lemmas.TensorCat.RevBraided

/-!
# The theory of the neutral component with reversed braiding

The neutral component of a `G`-modular category with the reversed braiding and the inverse twist is
modular of the same dimension, and its Gauss sums are the neutral Gauss sums with the signs
exchanged.  Hence it has a Reshetikhin–Turaev theory, and the anomaly of that theory is the
inverse of the anomaly of the category.

## Main results

* `ShortProofs.SurgeryHQFT.isModular_revBraided`: the reverse of a modular category is modular.
* `ShortProofs.SurgeryHQFT.isModular_revNeutral`: the reversed neutral component is modular.
* `ShortProofs.SurgeryHQFT.premodularDim_revNeutral`: its dimension.
* `ShortProofs.SurgeryHQFT.gaussSum_revNeutral`: its negative Gauss sum.
* `ShortProofs.SurgeryHQFT.div_neutralGaussSum`: its anomaly is the inverse anomaly.
* `ShortProofs.SurgeryHQFT.exists_revNeutralTheory`: its theory, with finite-dimensional spaces.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.GModular
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w w' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

/-- The reverse of a modular category, with the inverse twist, is modular. -/
theorem isModular_revBraided {k : Type w} [Field k] [IsAlgClosed k] {M : Type u} [Category.{v} M]
    [Preadditive M] [Linear k M] [MonoidalCategory M] [BraidedCategory M] [RightRigidCategory M]
    {θ : 𝟭 M ≅ 𝟭 M} (h : IsModular k θ) : IsModular k (RevBraided.twist θ) := by
  have : IsFusion k M := h.1.1
  have hsplit : ∀ X : M, Simple X → Function.Bijective (algebraMap k (End X)) := fun X _ =>
    IsLocallyFinite.bijective_algebraMap_end k X
  obtain ⟨hd, hm⟩ :=
    (isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ h.1 hsplit).1 h
  refine (isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k _
    (RevBraided.isPremodular_twist_iff.2 h.1) fun X _ =>
      IsLocallyFinite.bijective_algebraMap_end (C := RevBraided M) k X).2 ⟨?_, ?_⟩
  · rwa [RevBraided.premodularDim_twist]
  · exact RevBraided.hasTrivialMugerCenter_iff.2 hm

section

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C}

/-- The reversed neutral component of a `G`-modular category is modular. -/
theorem isModular_revNeutral [IsAlgClosed k] (hS : S.IsGModular) :
    letI := neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    IsModular k (RevBraided.twist (pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso
      pivotalIso_naturality)) := by
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  exact isModular_revBraided (isModular_neutral hS)

/-- The dimension of the reversed neutral component is the square of a rank. -/
theorem premodularDim_revNeutral (hS : S.IsGModular) {D : k} (hD : IsNeutralRank S D) :
    letI := neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    D ^ 2 = premodularDim k (RevBraided.twist (pivotalTwist
      (S.grading.component 1).FullSubcategory pivotalIso pivotalIso_naturality)) := by
  let P := S.grading.component 1
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ := P.pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  obtain ⟨n, I, hI⟩ := hS.1.exists_simples 1
  have hM := isModular_neutral hS
  obtain ⟨e, he⟩ := exists_neutral_scalars hS hI
  have : IsFusion k P.FullSubcategory := hM.1.1
  let _ : Fintype (TensorCat.SimpleClass P.FullSubcategory) := Fintype.ofEquiv _ e
  rw [RevBraided.premodularDim_twist, (isNeutralRank_iff_sum_sq hS.2.1 S D).1 hD n I hI,
    hM.1.premodularDim_eq_sum]
  exact Fintype.sum_equiv e _ _ fun i => by rw [(he i).1]

/-- The negative Gauss sum of the reversed neutral component is the positive neutral Gauss sum of
the category. -/
theorem gaussSum_revNeutral (hS : S.IsGModular) {n : ℕ} {I : Fin n → C}
    (hI : S.grading.IsRepresentativeSimples k 1 I) :
    letI := neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    gaussSum k (RevBraided.twist (pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso
      pivotalIso_naturality)) (-1) = neutralGaussSum S I hI.mem true := by
  let P := S.grading.component 1
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ := P.pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  have hM := isModular_neutral hS
  have := hS.2.1
  obtain ⟨e, he⟩ := exists_neutral_scalars hS hI
  have : IsFusion k P.FullSubcategory := hM.1.1
  let _ : Fintype (TensorCat.SimpleClass P.FullSubcategory) := Fintype.ofEquiv _ e
  rw [RevBraided.gaussSum_twist, neg_neg, hM.1.gaussSum_eq_sum]
  refine (Fintype.sum_equiv e _ _ fun i => ?_).symm
  simp only [cond_true, Units.val_one, zpow_one]
  rw [(he i).1, (he i).2, scalarTrace_trivialBraiding_self hS.1.unit_end _ (hI.end_scalar i)]
  ring

/-- The quotient of a rank by the positive neutral Gauss sum is the inverse of its quotient by
the negative one. -/
theorem div_neutralGaussSum [IsAlgClosed k] (hS : S.IsGModular) {D : k}
    (hD : IsNeutralRank S D) {n : ℕ} {I : Fin n → C}
    (hI : S.grading.IsRepresentativeSimples k 1 I) :
    D / neutralGaussSum S I hI.mem true = (D / neutralGaussSum S I hI.mem false)⁻¹ := by
  obtain ⟨hmul, hne⟩ := sum_mul_sum_curl hS hI
  rw [← (isNeutralRank_iff_sum_sq hS.2.1 S D).1 hD n I hI] at hmul hne
  have h : neutralGaussSum S I hI.mem true * neutralGaussSum S I hI.mem false = D ^ 2 := hmul
  have hD0 : D ≠ 0 := pow_ne_zero_iff two_ne_zero |>.1 hne
  rw [inv_div, div_eq_div_iff (left_ne_zero_of_mul (h.trans_ne hne)) hD0,
    mul_comm _ (neutralGaussSum S I hI.mem true), h, pow_two]

end

/-- The Reshetikhin–Turaev theory of the reversed neutral component of a `G`-modular category,
with finite-dimensional spaces. -/
theorem exists_revNeutralTheory {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'} [Group G]
    {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
    {S : BraidedGCrossed k G C} (hS : S.IsGModular) {D : k} (hD : IsNeutralRank S D) :
    letI := neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    letI : RigidCategory (RevBraided (S.grading.component 1).FullSubcategory) :=
      S.grading.componentRigid
    ∃ Z : RTTheory k (RevBraided.twist (pivotalTwist (S.grading.component 1).FullSubcategory
      pivotalIso pivotalIso_naturality)) D, ∀ T, Module.Finite k (Z.obj T) := by
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  let _ : RigidCategory (RevBraided (S.grading.component 1).FullSubcategory) :=
    S.grading.componentRigid
  exact RT.exists_rtTheory (isModular_revNeutral hS) (premodularDim_revNeutral hS hD)

end ShortProofs.SurgeryHQFT

end
