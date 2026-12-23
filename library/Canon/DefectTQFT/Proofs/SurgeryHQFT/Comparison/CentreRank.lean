/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.SurgeryInvariant
import Canon.TensorCat.GCentre.Proofs

/-!
# The rank of the centre of a graded fusion category

The neutral component of the `G`-centre is the centre of the neutral component, so its dimension
is the square of the dimension of the neutral component of the category.

## Main results

* `DefectTQFT.SurgeryHQFT.isNeutralRank_gCentre`: the sum of the squared dimensions of the simple
  objects of degree `1` is a rank of the neutral component of the centre.
* `DefectTQFT.SurgeryHQFT.isGModular_gCentre`: the centre is modular.
-/

open CategoryTheory MonoidalCategory TensorCat
open CategoryTheory.PivotalCategoryB (scalarDim)

universe w w' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {k : Type w} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] {γ : Grading G C}

omit [IsAlgClosed k] in
/-- The scalar of a trace in the centre is that of the trace of the underlying morphism. -/
theorem smul_scalarTrace_gCentre [IsSpherical C] (hγ : γ.IsGFusion k) {A : γ.GCentre}
    (T : A ⟶ A) :
    letI := Grading.GCentre.rightRigid γ
    letI := Grading.GCentre.pivotal γ
    PivotalCategoryB.scalarTrace k T • 𝟙 (𝟙_ C) = PivotalCategoryB.leftTrace T.f := by
  let _ := Grading.GCentre.rightRigid γ
  let _ := Grading.GCentre.pivotal γ
  exact congrArg (fun g => g.f) (endScalar_smul_id_eq
    (Grading.GCentre.algebraMap_end_unit_bijective hγ.unit_end) (PivotalCategoryB.leftTrace T))

omit [IsAlgClosed k] in
/-- The scalar of a trace in the centre of the neutral component is that of the trace of the
underlying morphism. -/
theorem smul_scalarTrace_center [IsSpherical C] (hγ : γ.IsGFusion k)
    {B : DrinfeldCenter (γ.component 1).FullSubcategory} (M : B ⟶ B) :
    letI := γ.componentRigid
    letI := (γ.component 1).pivotalFullSubcategory fun _ hX => γ.rightDual_mem hX
    PivotalCategoryB.scalarTrace k M • 𝟙 (𝟙_ C) =
      PivotalCategoryB.leftTrace ((DrinfeldCenter.forget _).map M).hom := by
  let P := γ.component 1
  let _ : RigidCategory P.FullSubcategory := γ.componentRigid
  let _ : PivotalCategoryB P.FullSubcategory :=
    P.pivotalFullSubcategory fun _ hX => γ.rightDual_mem hX
  have hN : IsFusion k P.FullSubcategory := hγ.isFusion_component_one
  have hunit := DrinfeldCenter.algebraMap_end_unit_bijective (C := P.FullSubcategory) (k := k) hN.unit_end
  refine (congrArg (fun g : 𝟙_ (DrinfeldCenter P.FullSubcategory) ⟶ 𝟙_ _ =>
    ((DrinfeldCenter.forget _).map g).hom)
    (endScalar_smul_id_eq hunit (PivotalCategoryB.leftTrace M))).trans ?_
  exact congrArg (fun g => g.hom) (DrinfeldCenter.forget_map_leftTrace M)

omit [IsAlgClosed k] in
/-- The dimension of an object of degree `1` of the centre is its dimension in the centre of the
neutral component. -/
theorem scalarDim_gCentre [IsSpherical C] (hγ : γ.IsGFusion k) (A : γ.GCentre)
    (hA : γ.component 1 A.1) :
    letI := Grading.GCentre.rightRigid γ
    letI := Grading.GCentre.pivotal γ
    letI := γ.componentRigid
    letI := (γ.component 1).pivotalFullSubcategory fun _ hX => γ.rightDual_mem hX
    scalarDim k A = scalarDim k (Grading.GCentre.toCenter A hA) := by
  let _ := Grading.GCentre.rightRigid γ
  let _ := Grading.GCentre.pivotal γ
  let _ := γ.componentRigid
  let _ := (γ.component 1).pivotalFullSubcategory fun _ hX => γ.rightDual_mem hX
  refine hγ.unit_end.1 ?_
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  exact ((smul_scalarTrace_gCentre hγ (𝟙 A)).trans (congrArg PivotalCategoryB.leftTrace
    (congrArg (fun g => g.hom)
      ((DrinfeldCenter.forget _).map_id (Grading.GCentre.toCenter A hA))).symm)).trans
        (smul_scalarTrace_center hγ (𝟙 (Grading.GCentre.toCenter A hA))).symm

omit [RightRigidCategory C] [PivotalCategoryB C] [IsAlgClosed k] in
/-- Representatives of degree `1` of the centre are representatives of the simple objects of the
centre of the neutral component. -/
theorem exists_equiv_simpleClass_component {N : ℕ} {J : Fin N → γ.GCentre}
    (hmem : ∀ i, γ.component 1 (J i).1) (Z : BraidedGCrossed k G γ.GCentre)
    (hZ : ∀ g A, Z.grading.component g A ↔ γ.component g A.1)
    (hJ : Z.grading.IsRepresentativeSimples k 1 J) :
    (∀ i, Function.Bijective (algebraMap k (End (Grading.GCentre.toCenter (J i) (hmem i))))) ∧
      ∃ e : Fin N ≃ TensorCat.SimpleClass (DrinfeldCenter (γ.component 1).FullSubcategory),
        ∀ i, Nonempty (Grading.GCentre.toCenter (J i) (hmem i) ≅ (e i).out) := by
  let P := γ.component 1
  have := (DrinfeldCenter.forget_additive : (DrinfeldCenter.forget P.FullSubcategory).Additive)
  let K : Fin N → DrinfeldCenter P.FullSubcategory := fun i =>
    Grading.GCentre.toCenter (J i) (hmem i)
  have hs : ∀ i, Function.Bijective (algebraMap k (End (K i))) := fun i => by
    refine ⟨fun a b hab => (hJ.end_scalar i).1 ?_, fun f => ?_⟩
    · rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at hab
      exact Grading.GCentre.hom_ext
        (congrArg (fun g : K i ⟶ K i => ((DrinfeldCenter.forget _).map g).hom) hab)
    · obtain ⟨a, ha⟩ := (hJ.end_scalar i).2 (Grading.GCentre.ofCenterHom f)
      rw [Algebra.algebraMap_eq_smul_one] at ha
      refine ⟨a, ?_⟩
      rw [Algebra.algebraMap_eq_smul_one]
      exact DrinfeldCenter.hom_ext (ObjectProperty.hom_ext _ (congrArg (fun g => g.f) ha))
  refine ⟨hs, Splitting.exists_equiv_simpleClass_self hs
    (fun i j hij f => DrinfeldCenter.hom_ext (ObjectProperty.hom_ext _
      (congrArg (fun g => g.f) (hJ.eq_zero i j hij (Grading.GCentre.ofCenterHom f))))) fun X => by
      obtain ⟨D⟩ := hJ.nonempty_decomposition
        (X := Grading.GCentre.ofCenter X) ((hZ _ _).2 ((DrinfeldCenter.forget _).obj X).property)
      refine ⟨D.n, fun a => ⟨D.idx a, Grading.GCentre.toCenterHom _ (hmem _) (D.π a),
        Grading.GCentre.toCenterHom (hmem _) _ (D.ι a)⟩,
        DrinfeldCenter.hom_ext (ObjectProperty.hom_ext _ ?_)⟩
      rw [Functor.map_sum]
      change P.ι.map (∑ a, _) = _
      rw [Functor.map_sum]
      exact (Grading.GCentre.sum_f _ _).symm.trans (congrArg (fun g => g.f) D.total)⟩

/-- **The sum of the squared dimensions in degree `1` is a rank of the neutral component of the
centre.** -/
theorem isNeutralRank_gCentre [IsSpherical C] (hγ : γ.IsGFusion k) {n : ℕ} {I : Fin n → C}
    (hI : γ.IsRepresentativeSimples k 1 I) (hdim : ∑ i, scalarDim k (I i) ^ 2 ≠ 0)
    (Z : BraidedGCrossed k G γ.GCentre)
    (hZ : ∀ g A, Z.grading.component g A ↔ γ.component g A.1) :
    letI := Grading.GCentre.rightRigid γ
    letI := Grading.GCentre.pivotal γ
    IsNeutralRank Z (∑ i, scalarDim k (I i) ^ 2) := by
  intro N J hJ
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
  have hZC : IsFusion k (DrinfeldCenter P.FullSubcategory) :=
    DrinfeldCenter.isFusion_of_isFusion k hN hcd
  have hmem : ∀ i, γ.component 1 (J i).1 := fun i => (hZ _ _).1 (hJ.mem i)
  let K : Fin N → DrinfeldCenter P.FullSubcategory := fun i =>
    Grading.GCentre.toCenter (J i) (hmem i)
  obtain ⟨-, e, he⟩ := exists_equiv_simpleClass_component hmem Z hZ hJ
  -- the dimensions are those of the underlying objects
  have hleft : ∀ i, scalarDim k (J i) = scalarDim k (K i) := fun i =>
    scalarDim_gCentre hγ (J i) (hmem i)
  have hright : ∀ i, endScalar k (PivotalCategoryB.rightTrace (𝟙 (J i))) = scalarDim k (J i) :=
    fun i => congrArg (endScalar k)
      ((Grading.GCentre.isSpherical γ).leftTrace_eq_rightTrace (𝟙 (J i))).symm
  rw [← hγ.categoryDim_component_one hI, ← DrinfeldCenter.categoryDim_eq_sq k hN hcd,
    PivotalCategoryB.categoryDim, ← finsum_eq_sum_of_fintype]
  exact (finsum_eq_of_bijective e e.bijective fun i => by
    rw [hright, ← pow_two, hleft, PivotalCategoryB.scalarDim_eq_of_iso k (he i).some]).symm

/-- **The centre is modular**: the constructed crossing and braiding make the centre of a spherical
`G`-fusion category with nonzero dimension in degree `1` a `G`-modular category, with the duals and
the pivotal structure of the category. -/
theorem isGModular_gCentre [IsSpherical C] [IsIdempotentComplete C] (hγ : γ.IsGFusion k) {n : ℕ}
    {I : Fin n → C} (hI : γ.IsRepresentativeSimples k 1 I) (hdim : ∑ i, scalarDim k (I i) ^ 2 ≠ 0)
    (cr : ∀ (g : G) (A : γ.GCentre), Grading.Crossing γ g A) :
    letI := Grading.GCentre.rightRigid γ
    letI := Grading.GCentre.pivotal γ
    (Grading.Crossing.structure' hγ.anchor cr).IsGModular := by
  have hd : ∀ (m : ℕ) (J : Fin m → C), γ.IsRepresentativeSimples k 1 J →
      ∑ i, (PivotalCategoryB.dim (J i) ≫ PivotalCategoryB.dim (J i)) ≠ 0 := fun m J hJ h => by
    refine hdim ?_
    rw [← hγ.categoryDim_component_one hI, hγ.categoryDim_component_one hJ]
    refine hγ.unit_end.1 ?_
    rw [map_zero, ← h, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.algebraMap_eq_smul_one]
    conv_rhs => rw [← endScalar_smul_id_eq hγ.unit_end (PivotalCategoryB.dim (J i))]
    simp [smul_smul, pow_two, scalarDim, End.one_def]
  exact ⟨hγ.centre_isGFusion hd, Grading.GCentre.isSpherical γ, hγ.centre_isGRibbon hd cr,
    fun n I h => hγ.centre_isUnit_det hd cr n I h⟩

end DefectTQFT.SurgeryHQFT

end
