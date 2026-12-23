import Canon.Lemmas.DefectTQFT.GModular.Neutral

/-!
# Curls of degree one and the anomaly of a `G`-modular category

* `DefectTQFT.GModular.scalarTrace_trivialBraiding_self`,
  `DefectTQFT.GModular.scalarTrace_trivialBraiding_self_inv`: the closed curl of a simple object
  of degree `1` is its twist, or the inverse twist, times its dimension.
* `DefectTQFT.GModular.sum_mul_sum_curl`: the product of the two sums of curls weighted by the
  dimensions is the sum of the squares of the dimensions.
* `DefectTQFT.GModular.anomaly_normalisation`: when both sums are equal to the square root `D` of
  that sum of squares, the normalising factor of a surgery presentation depends only on the
  number of its components.
* `DefectTQFT.GModular.stabilisation_normalisation`: the normalising factor absorbs an unknotted
  component of framing `±1`.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w w' v u

noncomputable section

namespace DefectTQFT.GModular

open CategoryTheory MonoidalCategory TensorCat

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C}

omit [MonoidalLinear k C] in
/-- The twist of a simple object of degree `1` is a scalar, and so is its inverse, which is the
left partial trace of the inverse braiding. -/
theorem neutralTwistScalar_spec {X : C} (hX : S.grading.component 1 X)
    (hend : Function.Bijective (algebraMap k (End X))) :
    letI := PivotalCategoryB.leftDualPairing X
    Pivotal.rightPartialTrace X (Xᘁ : C) (S.trivialBraiding X hX X).hom =
        neutralTwistScalar S X hX • 𝟙 X ∧
      Pivotal.leftPartialTrace X (Xᘁ : C) (S.trivialBraiding X hX X).inv =
        (neutralTwistScalar S X hX)⁻¹ • 𝟙 X ∧
      neutralTwistScalar S X hX ≠ 0 := by
  let _ := PivotalCategoryB.leftDualPairing X
  let P := S.grading.component 1
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ := P.pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  let A : P.FullSubcategory := ⟨X, hX⟩
  let θ := pivotalTwist P.FullSubcategory pivotalIso pivotalIso_naturality
  have h1 : (θ.hom.app A).hom = neutralTwistScalar S X hX • 𝟙 X :=
    (pivotalTwist_neutral_hom S A).trans (endScalar_smul_id_eq hend _).symm
  have h2 : (θ.inv.app A).hom =
      Pivotal.leftPartialTrace X (Xᘁ : C) (S.trivialBraiding X hX X).inv :=
    (congrArg (fun f => f.hom) (pivotalTwist_inv_app_eq_leftPartialTrace A)).trans rfl
  have h3 : neutralTwistScalar S X hX • (θ.inv.app A).hom = 𝟙 X := by
    have h : (θ.hom.app A).hom ≫ (θ.inv.app A).hom = 𝟙 X :=
      congrArg (fun f => f.hom) (θ.hom_inv_id_app A)
    rw [h1, Linear.smul_comp] at h
    exact (congrArg (neutralTwistScalar S X hX • ·) (Category.id_comp _)).symm.trans h
  have h0 : neutralTwistScalar S X hX ≠ 0 := fun h => by
    rw [h, zero_smul] at h3
    exact id_ne_zero_of_bijective_algebraMap hend h3.symm
  refine ⟨?_, ?_, h0⟩
  · rw [← h1, pivotalTwist_neutral_hom, BraidedGCrossed.crossedTwist_eq_rightPartialTrace,
      ← Pivotal.rightPartialTrace_comp_right, ← BraidedGCrossed.trivialBraiding_hom]
  · rw [← h2]
    exact (eq_inv_smul_iff₀ h0).2 h3

variable [IsSpherical C] (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))

include hunit

/-- The trace of the self-braiding of a simple object of degree `1` is its twist times its
dimension. -/
theorem scalarTrace_trivialBraiding_self {X : C} (hX : S.grading.component 1 X)
    (hend : Function.Bijective (algebraMap k (End X))) :
    PivotalCategoryB.scalarTrace k (S.trivialBraiding X hX X).hom =
      neutralTwistScalar S X hX * PivotalCategoryB.scalarDim k X := by
  rw [PivotalCategoryB.scalarTrace, IsSpherical.leftTrace_eq_rightTrace,
    PivotalCategoryB.rightTrace_tensor, (neutralTwistScalar_spec hX hend).1,
    ← IsSpherical.leftTrace_eq_rightTrace, PivotalCategoryB.leftTrace_smul,
    endScalar_smul hunit]
  rfl

omit [IsSpherical C] in
/-- The trace of the inverse self-braiding of a simple object of degree `1` is its inverse twist
times its dimension. -/
theorem scalarTrace_trivialBraiding_self_inv {X : C} (hX : S.grading.component 1 X)
    (hend : Function.Bijective (algebraMap k (End X))) :
    PivotalCategoryB.scalarTrace k (S.trivialBraiding X hX X).inv =
      (neutralTwistScalar S X hX)⁻¹ * PivotalCategoryB.scalarDim k X := by
  rw [PivotalCategoryB.scalarTrace, PivotalCategoryB.leftTrace_tensor,
    (neutralTwistScalar_spec hX hend).2.1, PivotalCategoryB.leftTrace_smul, endScalar_smul hunit]
  rfl

omit [IsSpherical C] hunit

/-- In a `G`-modular category the product of the two sums of closed curls, weighted by the
dimensions, is the sum of the squares of the dimensions, and this is not zero. -/
theorem sum_mul_sum_curl [IsAlgClosed k] (hS : S.IsGModular) {n : ℕ} {I : Fin n → C}
    (hI : S.grading.IsRepresentativeSimples k 1 I) :
    (∑ i, PivotalCategoryB.scalarDim k (I i) *
        PivotalCategoryB.scalarTrace k (S.trivialBraiding (I i) (hI.mem i) (I i)).hom) *
      (∑ i, PivotalCategoryB.scalarDim k (I i) *
        PivotalCategoryB.scalarTrace k (S.trivialBraiding (I i) (hI.mem i) (I i)).inv) =
      ∑ i, PivotalCategoryB.scalarDim k (I i) ^ 2 ∧
    ∑ i, PivotalCategoryB.scalarDim k (I i) ^ 2 ≠ 0 := by
  have := hS.2.1
  obtain ⟨hmul, hne⟩ := gaussSum_mul_gaussSum hS hI
  refine ⟨hmul.symm ▸ ?_, hne⟩
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
  · rw [scalarTrace_trivialBraiding_self hS.1.unit_end _ (hI.end_scalar i)]
    ring
  · rw [scalarTrace_trivialBraiding_self_inv hS.1.unit_end _ (hI.end_scalar i)]
    ring

end DefectTQFT.GModular

namespace DefectTQFT.GModular

variable {k : Type w} [Field k]

/-- Without anomaly, that is when the Gauss sum is `D`, the normalising factor
`Δ₋ ^ σ * D ^ (-σ - m - 1)` of a presentation with `m` components and signature `σ` is
`D ^ (-m - 1)`, and the weight of a cobordism contributes nothing. -/
theorem anomaly_normalisation {D Δm : k} (hD : D ≠ 0) (h : Δm = D) (σ wt : ℤ) (m : ℕ) :
    Δm ^ σ * D ^ (-σ - (m : ℤ) - 1) = D ^ (-(m : ℤ) - 1) ∧ (D / Δm) ^ wt = 1 := by
  subst h
  refine ⟨?_, by rw [div_self hD, one_zpow]⟩
  rw [← zpow_add₀ hD]
  congr 1
  ring

/-- The normalising factor of a presentation is the same after an unknotted component of framing
`+1`, with value `Δ₊`, or `-1`, with value `Δ₋`, has been added, because `Δ₊ * Δ₋ = D²`. -/
theorem stabilisation_normalisation {D Δp Δm : k} (hD : D ≠ 0) (h : Δp * Δm = D ^ 2)
    (σ : ℤ) (m : ℕ) :
    Δm ^ (σ + 1) * D ^ (-(σ + 1) - ((m + 1 : ℕ) : ℤ) - 1) * Δp =
        Δm ^ σ * D ^ (-σ - (m : ℤ) - 1) ∧
      Δm ^ (σ - 1) * D ^ (-(σ - 1) - ((m + 1 : ℕ) : ℤ) - 1) * Δm =
        Δm ^ σ * D ^ (-σ - (m : ℤ) - 1) := by
  have hm : Δm ≠ 0 := fun h0 => hD (by
    rw [h0, mul_zero] at h
    exact pow_eq_zero_iff two_ne_zero |>.1 h.symm)
  constructor
  · have hexp : -(σ + 1) - ((m + 1 : ℕ) : ℤ) - 1 = (-σ - (m : ℤ) - 1) + -2 := by
      push_cast
      ring
    rw [zpow_add_one₀ hm, hexp, zpow_add₀ hD, zpow_neg, zpow_ofNat, ← h]
    field_simp [left_ne_zero_of_mul (h ▸ pow_ne_zero 2 hD)]
  · have hexp : -(σ - 1) - ((m + 1 : ℕ) : ℤ) - 1 = -σ - (m : ℤ) - 1 := by
      push_cast
      ring
    rw [hexp, zpow_sub_one₀ hm]
    field_simp

end DefectTQFT.GModular
