/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.CentreRank
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.TensorCat.GCentre.Modular
import Canon.Lemmas.TensorCat.TwistScalar

/-!
# The Gauss sums of the centre of a graded fusion category

In degree `1` the braiding of the centre of a `G`-fusion category is the reverse of the braiding
of the Drinfeld centre of the neutral component, so both Gauss sums of its neutral component are
Gauss sums of that centre, and hence equal to the dimension of the neutral component of the
category: the centre has no anomaly.

## Main results

* `DefectTQFT.SurgeryHQFT.scalarTrace_braiding_self`: the traces of a self-braiding and of its
  inverse are the twist and its inverse times the dimension.
* `DefectTQFT.SurgeryHQFT.neutralGaussSum_gCentre`: both Gauss sums are the sum of the squared
  dimensions of the simple objects of degree `1`.
-/

open CategoryTheory MonoidalCategory TensorCat
open CategoryTheory.PivotalCategoryB (scalarDim pivotalIso pivotalIso_naturality)

universe w w' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT

section Braiding

variable {k : Type w} [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [BraidedCategory D]
  [RightRigidCategory D] [PivotalCategoryB D] [IsSpherical D]

/-- The traces of the self-braiding of an object with scalar endomorphisms and of its inverse. -/
theorem scalarTrace_braiding_self (hunit : Function.Bijective (algebraMap k (End (𝟙_ D)))) {X : D}
    (hend : Function.Bijective (algebraMap k (End X))) :
    PivotalCategoryB.scalarTrace k (β_ X X).hom =
        twistScalar k (pivotalTwist D pivotalIso pivotalIso_naturality) X * scalarDim k X ∧
      PivotalCategoryB.scalarTrace k (β_ X X).inv =
        (twistScalar k (pivotalTwist D pivotalIso pivotalIso_naturality) X)⁻¹ * scalarDim k X := by
  let _ := PivotalCategoryB.leftDualPairing X
  let θ := pivotalTwist D pivotalIso pivotalIso_naturality
  have h1 : θ.hom.app X = twistScalar k θ X • 𝟙 X := (endScalar_smul_id_eq hend _).symm
  have h3 : twistScalar k θ X • θ.inv.app X = 𝟙 X := by
    have h : θ.hom.app X ≫ θ.inv.app X = 𝟙 X := θ.hom_inv_id_app X
    rw [h1, Linear.smul_comp] at h
    exact (congrArg (twistScalar k θ X • ·) (Category.id_comp _)).symm.trans h
  have h0 : twistScalar k θ X ≠ 0 := fun h => by
    rw [h, zero_smul] at h3
    exact id_ne_zero_of_bijective_algebraMap hend h3.symm
  refine ⟨?_, ?_⟩
  · rw [PivotalCategoryB.scalarTrace, IsSpherical.leftTrace_eq_rightTrace,
      PivotalCategoryB.rightTrace_tensor, ← pivotalTwist_hom_app_eq_rightPartialTrace, h1,
      ← IsSpherical.leftTrace_eq_rightTrace, PivotalCategoryB.leftTrace_smul, endScalar_smul hunit]
    rfl
  · rw [PivotalCategoryB.scalarTrace, PivotalCategoryB.leftTrace_tensor,
      ← pivotalTwist_inv_app_eq_leftPartialTrace, (eq_inv_smul_iff₀ h0).2 h3,
      PivotalCategoryB.leftTrace_smul, endScalar_smul hunit]
    rfl

end Braiding

variable {k : Type w} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C]
  {γ : Grading G C}

/-- **The centre has no anomaly**: both Gauss sums of the neutral component of the centre of a
`G`-fusion category are the dimension of the neutral component of the category. -/
theorem neutralGaussSum_gCentre [IsIdempotentComplete C] (hγ : γ.IsGFusion k) {n : ℕ}
    {I : Fin n → C} (hI : γ.IsRepresentativeSimples k 1 I)
    (hdim : ∑ i, scalarDim k (I i) ^ 2 ≠ 0)
    (cr : ∀ (g : G) (A : γ.GCentre), Grading.Crossing γ g A) {N : ℕ} {J : Fin N → γ.GCentre}
    (hJ : (Grading.Crossing.structure' hγ.anchor cr).grading.IsRepresentativeSimples k 1 J)
    (positive : Bool) :
    letI := Grading.GCentre.rightRigid γ
    letI := Grading.GCentre.pivotal γ
    neutralGaussSum (Grading.Crossing.structure' hγ.anchor cr) J hJ.mem positive =
      ∑ i, scalarDim k (I i) ^ 2 := by
  let _ := Grading.GCentre.rightRigid γ
  let _ := Grading.GCentre.pivotal γ
  let P := γ.component 1
  let _ : RigidCategory P.FullSubcategory := γ.componentRigid
  let _ : PivotalCategoryB P.FullSubcategory :=
    P.pivotalFullSubcategory fun _ hX => γ.rightDual_mem hX
  have : IsSpherical P.FullSubcategory :=
    P.isSpherical_fullSubcategory fun _ hX => γ.rightDual_mem hX
  have hN : IsFusion k P.FullSubcategory := hγ.isFusion_component_one
  have hcd : PivotalCategoryB.categoryDim k
      (fun a : TensorCat.SimpleClass P.FullSubcategory => a.out) ≠ 0 := by
    rw [hγ.categoryDim_component_one hI]; exact hdim
  have : IsFusion k (DrinfeldCenter P.FullSubcategory) :=
    DrinfeldCenter.isFusion_of_isFusion k hN hcd
  have hmem : ∀ i, γ.component 1 (J i).1 := hJ.mem
  let K : Fin N → DrinfeldCenter P.FullSubcategory := fun i =>
    Grading.GCentre.toCenter (J i) (hmem i)
  obtain ⟨hs, e, he⟩ := exists_equiv_simpleClass_component hmem
    (Grading.Crossing.structure' hγ.anchor cr) (fun _ _ => Iff.rfl) hJ
  let Z := Grading.Crossing.structure' hγ.anchor cr
  let θ := pivotalTwist (DrinfeldCenter P.FullSubcategory) pivotalIso pivotalIso_naturality
  -- the braiding of the centre is the inverse of that of the centre of the neutral component
  have hforget : ∀ i, (DrinfeldCenter.forget _).mapIso (β_ (K i) (K i)) =
      DrinfeldCenter.halfBraiding (K i) ((DrinfeldCenter.forget _).obj (K i)) := fun i =>
    Iso.ext (DrinfeldCenter.forget_map_braiding_hom (K i) (K i))
  have hinv : ∀ i, (Z.trivialBraiding (J i) (hmem i) (J i)).hom.f =
      ((DrinfeldCenter.forget _).map (β_ (K i) (K i)).inv).hom := fun i =>
    (Grading.Crossing.trivialBraiding_hom_f hγ.anchor cr (J i) (J i) (hmem i)).trans
      (congrArg (fun x => x.inv.hom) (hforget i)).symm
  have hhom : ∀ i, (Z.trivialBraiding (J i) (hmem i) (J i)).inv.f =
      ((DrinfeldCenter.forget _).map (β_ (K i) (K i)).hom).hom := fun i => by
    let t := Z.trivialBraiding (J i) (hmem i) (J i)
    have h₁ : t.hom.f ≫ t.inv.f = 𝟙 _ := congrArg (fun g => g.f) t.hom_inv_id
    have h₂ : ((DrinfeldCenter.forget _).map (β_ (K i) (K i)).hom).hom ≫ t.hom.f = 𝟙 _ :=
      (congrArg (_ ≫ ·) (hinv i)).trans (congrArg (fun g => g.hom)
        ((DrinfeldCenter.forget _).mapIso (β_ (K i) (K i))).hom_inv_id)
    exact (((congrArg (_ ≫ ·) h₁).trans (Category.comp_id _)).symm.trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans (Category.id_comp _)))).symm
  have htr : ∀ i, PivotalCategoryB.scalarTrace k
      (bif positive then (Z.trivialBraiding (J i) (hmem i) (J i)).hom
        else (Z.trivialBraiding (J i) (hmem i) (J i)).inv) =
      (bif positive then (twistScalar k θ (K i))⁻¹ else twistScalar k θ (K i)) *
        scalarDim k (K i) := fun i => by
    obtain ⟨hp, hn⟩ := scalarTrace_braiding_self IsTensor.unit_end (hs i)
    cases positive
    · refine Eq.trans (hγ.unit_end.1 ?_) hp
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      exact ((smul_scalarTrace_gCentre hγ _).trans
        (congrArg PivotalCategoryB.leftTrace (hhom i))).trans (smul_scalarTrace_center hγ _).symm
    · refine Eq.trans (hγ.unit_end.1 ?_) hn
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      exact ((smul_scalarTrace_gCentre hγ _).trans
        (congrArg PivotalCategoryB.leftTrace (hinv i))).trans (smul_scalarTrace_center hγ _).symm
  have hterm : ∀ i, scalarDim k (J i) * PivotalCategoryB.scalarTrace k
      (bif positive then (Z.trivialBraiding (J i) (hmem i) (J i)).hom
        else (Z.trivialBraiding (J i) (hmem i) (J i)).inv) =
      (bif positive then (twistScalar k θ (e i).out)⁻¹ else twistScalar k θ (e i).out) *
        scalarDim k (e i).out ^ 2 := fun i => by
    rw [htr, scalarDim_gCentre hγ (J i) (hmem i), twistScalar_eq_of_iso k θ (he i).some,
      PivotalCategoryB.scalarDim_eq_of_iso k (he i).some]
    ring
  have hM := (DrinfeldCenter.isModular_pivotalTwist k hN hcd).1
  rw [← hγ.categoryDim_component_one hI, neutralGaussSum, Finset.sum_congr rfl fun i _ => hterm i,
    ← finsum_eq_sum_of_fintype]
  cases positive
  · rw [← DrinfeldCenter.gaussSum_pivotalTwist_one k hN hcd, TensorCat.gaussSum, if_pos hM, gaussSumAux]
    refine finsum_eq_of_bijective e e.bijective fun i => ?_
    rw [ribbonScalarDim_pivotalTwist, Units.val_one, zpow_one]
    rfl
  · rw [← DrinfeldCenter.gaussSum_pivotalTwist_neg_one k hN hcd, TensorCat.gaussSum, if_pos hM, gaussSumAux]
    refine finsum_eq_of_bijective e e.bijective fun i => ?_
    rw [ribbonScalarDim_pivotalTwist, Units.val_neg, Units.val_one, zpow_neg_one]
    rfl

end DefectTQFT.SurgeryHQFT

end
