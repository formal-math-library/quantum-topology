import Canon.Lemmas.DefectTQFT.GModular.Neutral
import Canon.Lemmas.FurtherTheory.DefectTQFT.TYThree
import Canon.Lemmas.FurtherTheory.GFusion.RepresentativeSet
import Canon.Lemmas.HQFT.StateSum.Closed.TrivialGroup
import Canon.Lemmas.FurtherTheorems.GraphHQFT.SimpleSum
import Canon.Lemmas.TensorCat.GradingCoarsen
import Canon.FurtherTheorems.GraphHQFT.NeutralDimension

/-!
# Tests for the dimension of the neutral component

* The dimension is the sum of the products of the left and the right dimensions over any
  representative set of the simple objects of degree `1`.
* In a spherical `G`-fusion category it is the dimension of the neutral component as a fusion
  category, and the sum of the squares of the dimensions of the simple objects of any one degree;
  for a finite group `G` the dimension of the whole category is `|G|` times as large.
* In a `G`-modular category it is `Δ₊ Δ₋`, which is not zero.
* For `Vec_G^ω` graded along a surjection it is the order of the kernel, whatever the pivotal
  structure: `1` for the grading by `G`. It is zero in a characteristic that divides the order.
* For the Tambara–Yamagami category of the group with three elements it is `3`, and `6` when the
  degrees are forgotten, although there are only four simple objects.
-/

namespace FurtherTheorems.GraphHQFT.NeutralDimensionSanity

open CategoryTheory MonoidalCategory PivotalCategoryB TensorCat

universe w w' v u

section General

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {γ : Grading G C} {n : ℕ} {I : Fin n → C}

/-- The dimension as a sum over a representative set of the simple objects of degree `1`. -/
theorem neutralDim_eq_sum (hI : γ.IsRepresentativeSimples k 1 I) :
    neutralDim k γ =
      ∑ i, endScalar k (leftTrace (𝟙 (I i))) * endScalar k (rightTrace (𝟙 (I i))) := by
  refine finsum_simple_eq_sum hI
    (fun X => endScalar k (leftTrace (𝟙 X)) * endScalar k (rightTrace (𝟙 X))) ?_
  rintro X Y ⟨e⟩
  rw [← e.hom_inv_id, leftTrace_comp_comm, rightTrace_comp_comm, e.inv_hom_id]

/-- The source's formula, in the endomorphisms of the unit object. -/
theorem neutralDim_smul_id (hI : γ.IsRepresentativeSimples k 1 I) :
    neutralDim k γ • 𝟙 (𝟙_ C) = ∑ i, leftTrace (𝟙 (I i)) ≫ rightTrace (𝟙 (I i)) := by
  obtain ⟨j, hj⟩ := hI.unit_mem rfl
  have h1 : Function.Bijective (algebraMap k (End (𝟙_ C))) := hj ▸ hI.end_scalar j
  rw [neutralDim_eq_sum hI, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← endScalar_comp h1, endScalar_smul_id_eq h1]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- In a spherical `G`-fusion category the dimension is the sum of the squares of the dimensions of
the simple objects, those of degree `1` or of any other degree. -/
theorem neutralDim_eq_sum_sq [IsSpherical C] (hγ : γ.IsGFusion k) {g : G}
    (hI : γ.IsRepresentativeSimples k g I) : neutralDim k γ = ∑ i, scalarDim k (I i) ^ 2 := by
  obtain ⟨m, S, hS⟩ := hγ.exists_simples 1
  rw [DefectTQFT.KirbyColour.sum_scalarDim_sq_eq hγ hI hS, neutralDim_eq_sum hS]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← IsSpherical.leftTrace_eq_rightTrace, ← sq]
  rfl

/-- In a spherical `G`-fusion category the dimension is that of the neutral component as a fusion
category of its own. -/
theorem neutralDim_eq_categoryDim_component [IsSpherical C] (hγ : γ.IsGFusion k) :
    letI := γ.componentRigid
    letI := (γ.component 1).pivotalFullSubcategory fun _ h => γ.rightDual_mem h
    neutralDim k γ = PivotalCategoryB.categoryDim k
      fun a : TensorCat.SimpleClass (γ.component 1).FullSubcategory => a.out := by
  obtain ⟨m, S, hS⟩ := hγ.exists_simples 1
  exact (neutralDim_eq_sum_sq hγ hS).trans (hγ.categoryDim_component_one hS).symm

/-- For a finite group `G` the dimension of a spherical `G`-fusion category is `|G|` times that of
its neutral component. -/
theorem card_mul_neutralDim [Finite G] [IsAdditiveSpherical k C] (hγ : γ.IsGFusion k) :
    Nat.card G * neutralDim k γ = IsAdditiveSpherical.categoryDim k C := by
  have := Fintype.ofFinite G
  obtain ⟨n, I, hI⟩ := hγ.exists_representativeSet
  rw [IsAdditiveSpherical.categoryDim_eq_finsum (S := fun p : Σ g, Fin (n g) => I p.1 p.2)
    (fun p => hI.end_scalar p.1 p.2)
    (fun p q h => (FurtherTheory.existsUnique_iso_of_isRepresentativeSet hI
      (hI.end_scalar q.1 q.2)).unique h ⟨Iso.refl _⟩)
    fun X hX => (FurtherTheory.existsUnique_iso_of_isRepresentativeSet hI hX).exists.imp
      fun _ h => h.map Iso.symm,
    finsum_eq_sum_of_fintype, Fintype.sum_sigma,
    Finset.sum_congr rfl fun g _ => (neutralDim_eq_sum_sq hγ (hI.isRepresentativeSimples g)).symm,
    Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul]

/-- Over the trivial group the dimension is that of the whole category. -/
theorem neutralDim_eq_categoryDim [Subsingleton G] [IsAdditiveSpherical k C] (γ : Grading G C) :
    neutralDim k γ = IsAdditiveSpherical.categoryDim k C := by
  have h (X : C) : γ.component 1 X ∧ IsSimpleObject k X ↔ IsSimpleObject k X :=
    and_iff_right (HQFT.StateSum.Reps.component_one X)
  simp only [neutralDim, h, IsAdditiveSpherical.categoryDim_eq_finsum_mem]
  refine finsum_congr fun c => finsum_congr fun _ => ?_
  rw [← IsSpherical.leftTrace_eq_rightTrace, ← sq]
  rfl

/-- The source's formula `dim C₁ = Δ₊ Δ₋` for a `G`-modular category, where `Δ₊` and `Δ₋` are the
sums of the squares of the dimensions weighted by the twists and by their inverses. This number is
not zero. -/
theorem neutralDim_eq_mul [IsAlgClosed k] {S : BraidedGCrossed k G C} (hS : S.IsGModular)
    (hI : S.grading.IsRepresentativeSimples k 1 I) :
    neutralDim k S.grading =
        (∑ i, DefectTQFT.GModular.neutralTwistScalar S (I i) (hI.mem i) * scalarDim k (I i) ^ 2) *
        ∑ i, (DefectTQFT.GModular.neutralTwistScalar S (I i) (hI.mem i))⁻¹ *
          scalarDim k (I i) ^ 2 ∧
      neutralDim k S.grading ≠ 0 := by
  have := hS.2.1
  rw [neutralDim_eq_sum_sq hS.1 hI]
  exact (DefectTQFT.GModular.gaussSum_mul_gaussSum hS hI).imp Eq.symm id

end General

section GroupGraded

variable {k : Type u} [Field k] {G : Type v} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The dimension of the neutral component of `Vec_G^ω`, graded along a surjection, is the order of
the kernel. The pivotal structure, that of any character `χ`, does not matter: the left and the
right dimension of a line are `χ⁻¹` and `χ`. -/
theorem neutralDim_gradingOfHom {Z : Type w} [Group Z] (χ : G →* kˣ) {φ : G →* Z}
    (hφ : Function.Surjective φ) :
    letI := VecG.characterPivotal (ω := ω) χ
    neutralDim k (VecG.gradingOfHom (ω := ω) φ) = Nat.card φ.ker := by
  have := Fintype.ofFinite φ.ker
  refine (finsum_simple_gradingOfHom χ hφ (· * ·)).trans ?_
  simp only [Units.inv_mul, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_one,
    Nat.card_eq_fintype_card]

/-- Graded by the group itself, `Vec_G^ω` has one simple object of degree `1`, the unit. -/
theorem neutralDim_gradingOfHom_id (χ : G →* kˣ) :
    letI := VecG.characterPivotal (ω := ω) χ
    neutralDim k (VecG.gradingOfHom (ω := ω) (MonoidHom.id G)) = 1 := by
  rw [neutralDim_gradingOfHom χ Function.surjective_id, MonoidHom.ker_id]
  simp

/-- The dimension can be zero: in a characteristic that divides the order of the group, with all
objects in one degree. -/
theorem neutralDim_gradingOfHom_eq_zero_iff (χ : G →* kˣ) (p : ℕ) [CharP k p] :
    letI := VecG.characterPivotal (ω := ω) χ
    neutralDim k (VecG.gradingOfHom (ω := ω) (1 : G →* Unit)) = 0 ↔ p ∣ Nat.card G := by
  rw [neutralDim_gradingOfHom χ fun _ => ⟨1, rfl⟩, MonoidHom.ker_one, CharP.cast_eq_zero_iff k p]
  simp

end GroupGraded

section TambaraYamagami

open FurtherTheory

/-- The Tambara–Yamagami category of the group with three elements has dimension `6` and four simple
objects. It is graded by the group with two elements, with three invertible objects in degree `1`;
with all objects in one degree the fourth, of dimension `√3`, is counted too. -/
theorem exists_neutralDim_tYThree :
    ∃ γ : Grading (Multiplicative (ZMod 2)) TYThree, γ.IsGFusion ℂ ∧ neutralDim ℂ γ = 3 ∧
      neutralDim ℂ (γ.coarsen (1 : _ →* Unit)) = 6 := by
  let γ : Grading (Multiplicative (ZMod 2)) TYThree :=
    _root_.TambaraYamagami.grading TYThree.datum
  have hγ : γ.IsGFusion ℂ := ⟨inferInstance, γ.dual_mem,
    inferInstanceAs (Limits.HasFiniteBiproducts (_root_.TambaraYamagami.TY TYThree.datum).1), _, _,
    TambaraYamagami.isRepresentativeSet_simples TYThree.datum⟩
  refine ⟨γ, hγ, ?_, (neutralDim_eq_categoryDim _).trans TYThree.categoryDim⟩
  have h := (card_mul_neutralDim hγ).trans TYThree.categoryDim
  rw [Nat.card_eq_fintype_card, show Fintype.card (Multiplicative (ZMod 2)) = 2 by decide] at h
  linear_combination h / 2

end TambaraYamagami

end FurtherTheorems.GraphHQFT.NeutralDimensionSanity
