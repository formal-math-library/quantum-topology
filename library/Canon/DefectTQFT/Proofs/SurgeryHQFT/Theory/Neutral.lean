/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.SurgeryInvariant
import Canon.DefectTQFT.Proofs.RT.Existence
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.WeightFactor
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Spaces
import Canon.Lemmas.DefectTQFT.HQFT.NeutralRank
import Canon.Lemmas.DefectTQFT.GModular.Anomaly

/-!
# The theory of the neutral component

A square root of the dimension of the neutral component of a `G`-modular category gives a
Reshetikhin–Turaev theory of that component, whose anomaly is read off the neutral Gauss sum.

## Main results

* `DefectTQFT.SurgeryHQFT.premodularDim_neutral`: the dimension of the neutral component.
* `DefectTQFT.SurgeryHQFT.gaussSum_neutral`: its negative Gauss sum.
* `DefectTQFT.SurgeryHQFT.exists_neutralTheory`: the theory, with finite-dimensional spaces; it
  ignores weights when the negative Gauss sum is the square root.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.GModular
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w w' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C}

/-- The dimension of the neutral component is the sum of the squares of the dimensions of its
simple objects. -/
theorem premodularDim_neutral (hS : S.IsGModular) {D : k} (hD : IsNeutralRank S D) :
    letI := neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    D ^ 2 = premodularDim k (pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso
      pivotalIso_naturality) := by
  let P := S.grading.component 1
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ := P.pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  obtain ⟨n, I, hI⟩ := hS.1.exists_simples 1
  have hM := isModular_neutral hS
  obtain ⟨e, he⟩ := exists_neutral_scalars hS hI
  have : IsFusion k P.FullSubcategory := hM.1.1
  let _ : Fintype (TensorCat.SimpleClass P.FullSubcategory) := Fintype.ofEquiv _ e
  rw [(isNeutralRank_iff_sum_sq hS.2.1 S D).1 hD n I hI, hM.1.premodularDim_eq_sum]
  exact Fintype.sum_equiv e _ _ fun i => by rw [(he i).1]

/-- The negative Gauss sum of the neutral component is the neutral Gauss sum of the category. -/
theorem gaussSum_neutral (hS : S.IsGModular) {n : ℕ} {I : Fin n → C}
    (hI : S.grading.IsRepresentativeSimples k 1 I) :
    letI := neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    gaussSum k (pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso
      pivotalIso_naturality) (-1) = neutralGaussSum S I hI.mem false := by
  let P := S.grading.component 1
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ := P.pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  have hM := isModular_neutral hS
  obtain ⟨e, he⟩ := exists_neutral_scalars hS hI
  have : IsFusion k P.FullSubcategory := hM.1.1
  let _ : Fintype (TensorCat.SimpleClass P.FullSubcategory) := Fintype.ofEquiv _ e
  rw [hM.1.gaussSum_eq_sum]
  refine (Fintype.sum_equiv e _ _ fun i => ?_).symm
  simp only [cond_false, Units.val_neg, Units.val_one, zpow_neg, zpow_one]
  rw [(he i).1, (he i).2, scalarTrace_trivialBraiding_self_inv hS.1.unit_end _ (hI.end_scalar i)]
  ring

section

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C}

/-- The theory of the neutral component. -/
theorem exists_neutralTheory (hS : S.IsGModular) {D : k} (hD : IsNeutralRank S D) :
    letI := neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    ∃ Z : RTTheory k (pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso
        pivotalIso_naturality) D,
      (∀ T, Module.Finite k (Z.obj T)) ∧
        ∀ (n : ℕ) (I : Fin n → C) (hI : S.grading.IsRepresentativeSimples k 1 I),
          neutralGaussSum S I hI.mem false = D → IgnoresWeights Z.map := by
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  have hM := isModular_neutral hS
  have hD' := premodularDim_neutral hS hD
  obtain ⟨Z, hfin⟩ := RT.exists_rtTheory hM hD'
  exact ⟨Z, hfin, fun n I hI hΔ => fun M j =>
    RT.map_reweight_of_anomalyFree hM hD' ((gaussSum_neutral hS hI).trans hΔ) Z M j⟩

end

end DefectTQFT.SurgeryHQFT

end
