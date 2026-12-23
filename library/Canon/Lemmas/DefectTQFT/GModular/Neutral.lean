import Canon.Lemmas.DefectTQFT.GModular.KirbyColour
import Canon.Lemmas.TensorCat.GCentre.Neutral
import Canon.Lemmas.TensorCat.GCrossed.TwistDual
import Canon.Lemmas.TensorCat.ModularGaussSum
import Canon.Lemmas.TensorCat.PivotalTwistPremodular
import Canon.Lemmas.TensorCat.TwistKink
import Canon.TensorCat.GRibbon

/-!
# The neutral component of a `G`-modular category

The component of degree `1` of a `G`-modular category, with the crossed braiding followed by the
unit isomorphism of the action and with the restricted pivotal structure, is a modular category
in the sense of `TensorCat.IsModular`.

* `DefectTQFT.GModular.neutralBraided`: the braiding of the neutral component.
* `DefectTQFT.GModular.pivotalTwist_neutral_hom`: its twist is the crossed twist of degree `1`.
* `DefectTQFT.GModular.isModular_neutral`: the neutral component is modular.
* `DefectTQFT.GModular.exists_neutral_scalars`: its dimensions and twist scalars, read on a
  representative family of the category itself.
* `DefectTQFT.GModular.gaussSum_mul_gaussSum`: the product of the two Gauss sums is the sum of
  the squares of the dimensions, and neither is zero.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w w' v u

noncomputable section

namespace DefectTQFT.GModular

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)

/-- The braiding of the neutral component of a braided `G`-crossed category: the crossed
braiding followed by the unit isomorphism of the action. -/
@[implicit_reducible]
def neutralBraided : BraidedCategory (S.grading.component 1).FullSubcategory where
  braiding X Y := (S.grading.component 1).isoMk (S.trivialBraiding X.obj X.property Y.obj)
  braiding_naturality_right X _ _ f :=
    ObjectProperty.hom_ext _ (S.trivialBraiding_naturality_right X.obj X.property f.hom)
  braiding_naturality_left f Z :=
    ObjectProperty.hom_ext _
      (S.trivialBraiding_naturality_left _ _ f.hom Z.obj)
  hexagon_forward X Y Z := ObjectProperty.hom_ext _
    (S.trivialBraiding_hexagon_forward X.obj X.property Y.obj Z.obj)
  hexagon_reverse X Y Z := ObjectProperty.hom_ext _
    (S.trivialBraiding_hexagon_reverse X.obj Y.obj X.property Y.property (X ⊗ Y).property Z.obj)

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- The twist of an object of degree `1`, as a scalar: that of the crossed twist followed by the
unit isomorphism of the action. -/
def neutralTwistScalar (X : C) (hX : S.grading.component 1 X) : k :=
  endScalar k (S.crossedTwist 1 X hX ≫ S.action.unitIso.hom.app X)

variable [MonoidalPreadditive C] [MonoidalLinear k C]

omit [MonoidalLinear k C] in
/-- In the neutral component the twist of the pivotal structure is the crossed twist followed by
the unit isomorphism of the action. -/
theorem pivotalTwist_neutral_hom (X : (S.grading.component 1).FullSubcategory) :
    letI := neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    ((pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso
        pivotalIso_naturality).hom.app X).hom =
      S.crossedTwist 1 X.obj X.property ≫ S.action.unitIso.hom.app X.obj := by
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  let _ := PivotalCategoryB.leftDualPairing X.obj
  rw [pivotalTwist_hom_app_eq_rightPartialTrace, BraidedGCrossed.crossedTwist_eq_rightPartialTrace,
    ← Pivotal.rightPartialTrace_comp_right, ← BraidedGCrossed.trivialBraiding_hom]
  rfl

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A representative family of degree `1` splits the neutral component and corresponds to its
classes of simple objects. -/
theorem exists_equiv_simpleClass_neutral {n : ℕ} {I : Fin n → C}
    (hI : S.grading.IsRepresentativeSimples k 1 I) :
    (∀ X : (S.grading.component 1).FullSubcategory, Simple X →
        Function.Bijective (algebraMap k (End X))) ∧
      ∃ e : Fin n ≃ TensorCat.SimpleClass (S.grading.component 1).FullSubcategory,
        ∀ i, Nonempty ((⟨I i, hI.mem i⟩ : (S.grading.component 1).FullSubcategory) ≅
          (e i).out) := by
  let P := S.grading.component 1
  let J : Fin n → P.FullSubcategory := fun i => ⟨I i, hI.mem i⟩
  have hs : ∀ i, Function.Bijective (algebraMap k (End (J i))) := fun i =>
    SemisimpleAbelian.bijective_algebraMap_end_fullSubcategory k P (J i) (hI.end_scalar i)
  have ho : ∀ i j, i ≠ j → ∀ f : J i ⟶ J j, f = 0 := fun i j h f =>
    ObjectProperty.hom_ext _ (hI.eq_zero i j h f.hom)
  have hd : ∀ X : P.FullSubcategory, ∃ (m : ℕ) (a : Fin m → Σ j, (X ⟶ J j) × (J j ⟶ X)),
      ∑ i, (a i).2.1 ≫ (a i).2.2 = 𝟙 X := fun X => by
    obtain ⟨m, s, p, q, htot, -, -⟩ := KirbyColour.exists_splitting hI X.property
    refine ⟨m, fun a => ⟨s a, ObjectProperty.homMk (p a), ObjectProperty.homMk (q a)⟩,
      ObjectProperty.hom_ext _ ?_⟩
    change P.ι.map (∑ a, _) = _
    rw [Functor.map_sum]
    exact htot
  exact ⟨fun X _ => Splitting.bijective_algebraMap_end_of_simple hs ho hd X,
    Splitting.exists_equiv_simpleClass_self hs ho hd⟩

variable {S}

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The scalar of an endomorphism in the neutral component is its scalar in the category. -/
theorem endScalar_hom {X : (S.grading.component 1).FullSubcategory}
    (hX : Function.Bijective (algebraMap k (End X.obj))) (f : X ⟶ X) :
    endScalar k f = endScalar k f.hom := by
  obtain ⟨c, hc⟩ := exists_smul_id_eq hX f.hom
  have hf : f = c • 𝟙 X := ObjectProperty.hom_ext _ hc.symm
  have h0 : 𝟙 X ≠ 0 := fun h => id_ne_zero_of_bijective_algebraMap hX
    (congrArg (fun g => g.hom) h)
  rw [← hc, hf, endScalar_smul_id k h0,
    endScalar_smul_id k (id_ne_zero_of_bijective_algebraMap hX)]

variable (hS : S.IsGModular)

include hS

/-- The neutral component of a `G`-modular category is modular. -/
theorem isModular_neutral :
    letI := neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    IsModular k (pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso
      pivotalIso_naturality) := by
  classical
  obtain ⟨hγ, hsph, -, hdet⟩ := hS
  let P := S.grading.component 1
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ := P.pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  have : IsSpherical P.FullSubcategory :=
    P.isSpherical_fullSubcategory fun _ hX => S.grading.rightDual_mem hX
  have : IsFusion k P.FullSubcategory := hγ.isFusion_component_one
  obtain ⟨n, I, hI⟩ := hγ.exists_simples 1
  obtain ⟨hsplit, e, he⟩ := exists_equiv_simpleClass_neutral S hI
  refine ⟨isPremodular_pivotalTwist_of_surjective_algebraMap k fun X hX => (hsplit X hX).2,
    Finite.of_equiv _ e, ?_⟩
  let _ : Fintype (TensorCat.SimpleClass P.FullSubcategory) := Fintype.ofEquiv _ e
  refine Matrix.nondegenerate_of_det_ne_zero ?_
  rw [← Matrix.det_submatrix_equiv_self e]
  convert (hdet n I hI).ne_zero using 3
  ext i j
  rw [Matrix.submatrix_apply, Matrix.of_apply, sMatrix, ← sPairing_congr _ (he i).some (he j).some,
    sPairing, ribbonTrace, pivotalTwist_hom_app_comp_drinfeldMorphism,
    PivotalCategoryB.scalarTrace]
  let A : P.FullSubcategory := ⟨I i, hI.mem i⟩
  let B : P.FullSubcategory := ⟨I j, hI.mem j⟩
  change endScalar k (PivotalCategoryB.rightTrace ((β_ A B).hom ≫ (β_ B A).hom)) = _
  rw [← IsSpherical.leftTrace_eq_rightTrace]
  exact endScalar_hom hγ.unit_end _

/-- The dimensions and the twists of the simple objects of the neutral component, read on a
representative family of degree `1` of the category. -/
theorem exists_neutral_scalars {n : ℕ} {I : Fin n → C}
    (hI : S.grading.IsRepresentativeSimples k 1 I) :
    letI := neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    ∃ e : Fin n ≃ TensorCat.SimpleClass (S.grading.component 1).FullSubcategory, ∀ i,
      ribbonScalarDim k (pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso
          pivotalIso_naturality) (e i).out = PivotalCategoryB.scalarDim k (I i) ∧
        twistScalar k (pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso
          pivotalIso_naturality) (e i).out = neutralTwistScalar S (I i) (hI.mem i) := by
  obtain ⟨hγ, hsph, -, -⟩ := hS
  let P := S.grading.component 1
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ := P.pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  have : IsSpherical P.FullSubcategory :=
    P.isSpherical_fullSubcategory fun _ hX => S.grading.rightDual_mem hX
  have : IsFusion k P.FullSubcategory := hγ.isFusion_component_one
  obtain ⟨-, e, he⟩ := exists_equiv_simpleClass_neutral S hI
  refine ⟨e, fun i => ⟨?_, ?_⟩⟩
  · rw [← ribbonScalarDim_eq_of_iso k _ (he i).some, ribbonScalarDim_pivotalTwist]
    exact endScalar_hom hγ.unit_end _
  · rw [← twistScalar_eq_of_iso k _ (he i).some, twistScalar,
      endScalar_hom (hI.end_scalar i), pivotalTwist_neutral_hom]
    rfl

/-- The product of the two Gauss sums of the neutral component of a `G`-modular category is the
sum of the squares of the dimensions of its simple objects, and neither Gauss sum is zero. -/
theorem gaussSum_mul_gaussSum [IsAlgClosed k] {n : ℕ} {I : Fin n → C}
    (hI : S.grading.IsRepresentativeSimples k 1 I) :
    (∑ i, neutralTwistScalar S (I i) (hI.mem i) * PivotalCategoryB.scalarDim k (I i) ^ 2) *
        (∑ i, (neutralTwistScalar S (I i) (hI.mem i))⁻¹ *
          PivotalCategoryB.scalarDim k (I i) ^ 2) =
      ∑ i, PivotalCategoryB.scalarDim k (I i) ^ 2 ∧
    ∑ i, PivotalCategoryB.scalarDim k (I i) ^ 2 ≠ 0 := by
  classical
  let P := S.grading.component 1
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ := P.pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  have hM := isModular_neutral hS
  obtain ⟨e, he⟩ := exists_neutral_scalars hS hI
  have : IsFusion k P.FullSubcategory := hM.1.1
  let _ : Fintype (TensorCat.SimpleClass P.FullSubcategory) := Fintype.ofEquiv _ e
  have key : ∀ f : k → k → k,
      ∑ a : TensorCat.SimpleClass P.FullSubcategory,
          f (twistScalar k (pivotalTwist P.FullSubcategory pivotalIso pivotalIso_naturality) a.out)
            (ribbonScalarDim k (pivotalTwist P.FullSubcategory pivotalIso pivotalIso_naturality)
              a.out) =
        ∑ i, f (neutralTwistScalar S (I i) (hI.mem i)) (PivotalCategoryB.scalarDim k (I i)) :=
    fun f => (Fintype.sum_equiv e _ _ fun i => by rw [(he i).1, (he i).2]).symm
  have h := hM.gaussSum_mul_gaussSum k
  rw [hM.1.gaussSum_eq_sum, hM.1.gaussSum_eq_sum, hM.1.premodularDim_eq_sum] at h
  simp only [Units.val_one, zpow_one, Units.val_neg, zpow_neg] at h
  refine ⟨?_, fun h0 => ?_⟩
  · rw [← key fun t d => t * d ^ 2, ← key fun t d => t⁻¹ * d ^ 2, ← key fun _ d => d ^ 2]
    exact h
  · have hne := hM.isUnit_det_sMatrix k
    have h4 := congrArg Matrix.det (hM.sMatrix_pow_four k)
    have hn : Fintype.card (TensorCat.SimpleClass P.FullSubcategory) ≠ 0 := by
      rw [← Fintype.card_congr e, Fintype.card_fin]
      exact hI.nonempty.ne'
    rw [Matrix.det_pow, Matrix.det_smul, Matrix.det_one, mul_one, hM.1.premodularDim_eq_sum,
      key fun _ d => d ^ 2, h0, zero_pow two_ne_zero, zero_pow hn] at h4
    exact hne.ne_zero (pow_eq_zero_iff (by norm_num) |>.mp h4)

end DefectTQFT.GModular
