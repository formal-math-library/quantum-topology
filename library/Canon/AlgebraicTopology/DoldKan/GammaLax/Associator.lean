import Canon.AlgebraicTopology.DoldKan.GammaLax.AWComm

open CategoryTheory Limits HomologicalComplex MonoidalCategory DGNerve

noncomputable section

namespace DGNerve.AWAssoc

variable {I : Type} [AddCommMonoid I] [DecidableEq I] {c : ComplexShape I} [c.TensorSigns]
  [∀ K₁ K₂ : HomologicalComplex A c, HasTensor K₁ K₂]
  [∀ K₁ K₂ K₃ : HomologicalComplex A c, HasGoodTensor₁₂ K₁ K₂ K₃]
  [∀ K₁ K₂ K₃ : HomologicalComplex A c, HasGoodTensor₂₃ K₁ K₂ K₃]

/-- The summand inclusion `K₁ᵢ ⊗ K₂ⱼ ⟶ (K₁ ⊗ K₂)_{i+j}` for a tensor-sign shape. -/
abbrev ι2 (K₁ K₂ : HomologicalComplex A c) (i j : I) :
    K₁.X i ⊗ K₂.X j ⟶ (HomologicalComplex.tensorObj K₁ K₂).X (i + j) :=
  ιTensorObj K₁ K₂ i j (i + j) rfl

/-- Tα, general: Mathlib's associator (`HomologicalComplex.associator`) on the summand
`(i, j, k)` is `α_` of `A`, with no sign. -/
theorem ι_associator_hom (K₁ K₂ K₃ : HomologicalComplex A c) (i j k : I) :
    (ι2 K₁ K₂ i j ▷ K₃.X k) ≫ ι2 (HomologicalComplex.tensorObj K₁ K₂) K₃ (i + j) k ≫
        (HomologicalComplex.associator K₁ K₂ K₃).hom.f (i + j + k) =
      (α_ (K₁.X i) (K₂.X j) (K₃.X k)).hom ≫ (K₁.X i ◁ ι2 K₂ K₃ j k) ≫
        ιTensorObj K₁ (HomologicalComplex.tensorObj K₂ K₃) i (j + k) (i + j + k)
          (add_assoc i j k).symm := by
  have h₁ := mapBifunctor₁₂.ι_eq (curriedTensor A) (curriedTensor A) K₁ K₂ K₃ c c i j k (i + j)
    (i + j + k) rfl rfl
  have h₂ := mapBifunctor₂₃.ι_eq (curriedTensor A) (curriedTensor A) K₁ K₂ K₃ c c c i j k (j + k)
    (i + j + k) rfl (add_assoc i j k).symm
  have h₃ := ι_mapBifunctorAssociatorX_hom (curriedAssociatorNatIso A) K₁ K₂ K₃ c c c i j k
    (i + j + k) rfl
  rw [curriedTensor_map_app] at h₁
  rw [curriedTensor_obj_map] at h₂
  rw [h₁, h₂, curriedAssociatorNatIso_hom_app_app_app, Category.assoc] at h₃
  exact h₃

/-- Tα, the row: on the summand `(1,1,1)` of `down ℕ`, the monoidal associator `α_` of
`ChainComplex A ℕ` is `α_` of `A`, with no sign. -/
theorem tα_nat (K₁ K₂ K₃ : ChainComplex A ℕ) :
    (ι2 K₁ K₂ 1 1 ▷ K₃.X 1) ≫ ιTensorObj (K₁ ⊗ K₂) K₃ 2 1 3 rfl ≫ (α_ K₁ K₂ K₃).hom.f 3 =
      (α_ (K₁.X 1) (K₂.X 1) (K₃.X 1)).hom ≫ (K₁.X 1 ◁ ι2 K₂ K₃ 1 1) ≫
        ιTensorObj K₁ (K₂ ⊗ K₃) 1 2 3 rfl :=
  ι_associator_hom K₁ K₂ K₃ 1 1 1

/-- Tα for `down ℤ`: on the summand `(1,1,1)`, Mathlib's associator of `ChainComplex A ℤ` is
`α_` of `A`, with no sign. -/
theorem tα_int (K₁ K₂ K₃ : ChainComplex A ℤ) :
    (ι2 K₁ K₂ 1 1 ▷ K₃.X 1) ≫ ι2 (HomologicalComplex.tensorObj K₁ K₂) K₃ (1 + 1) 1 ≫
        (HomologicalComplex.associator K₁ K₂ K₃).hom.f (1 + 1 + 1) =
      (α_ (K₁.X 1) (K₂.X 1) (K₃.X 1)).hom ≫ (K₁.X 1 ◁ ι2 K₂ K₃ 1 1) ≫
        ιTensorObj K₁ (HomologicalComplex.tensorObj K₂ K₃) 1 (1 + 1) (1 + 1 + 1)
          (add_assoc 1 1 1).symm :=
  ι_associator_hom K₁ K₂ K₃ 1 1 1

end DGNerve.AWAssoc

end
