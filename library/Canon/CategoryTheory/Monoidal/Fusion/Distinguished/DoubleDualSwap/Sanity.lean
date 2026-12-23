import Canon.CategoryTheory.Monoidal.Fusion.Distinguished.DoubleDualSwap
import Canon.Models.EnvelopingVecQDual
import Canon.Models.MatrixAlgebraQTwo

namespace DoubleDualSwapSanity

open CategoryTheory MonoidalCategory EnvelopingVecQ EnvelopingVecQDual MatrixAlgebraQTwo
open scoped EnvelopingVecQ

attribute [local instance] EnvelopingVecQDual.actionRight_unit_full EnvelopingVecQDual.actionRight_unit_faithful
  EnvelopingVecQDual.isIso_one

noncomputable section

/-- The conjugation algebra `End(ℚ²) = ℚ² ⊗ 1 ⊗ (ℚ²)∗` acts on `ℚ² ⊗ 1` with its unit acting as
the identity (the zigzag identity of `(ℚ², (ℚ²)∗)`). -/
theorem conjugationOne_act_qTwo :
    ExactPairing.conjugationOne qTwo (qTwoᘁ : V) (𝟙_ V) ▷ (qTwo ⊗ 𝟙_ V) ≫
        conjugationAct qTwo (𝟙_ V) = (λ_ _).hom :=
  conjugationOne_act

/-- The action of `End(ℚ²)` on `ℚ² ⊗ 1` is associative. -/
theorem conjugationMul_act_qTwo :
    ExactPairing.conjugationMul qTwo (qTwoᘁ : V) (𝟙_ V) ▷ (qTwo ⊗ 𝟙_ V) ≫
        conjugationAct qTwo (𝟙_ V) =
      (α_ _ _ _).hom ≫ (qTwo ⊗ (𝟙_ V ⊗ (qTwoᘁ : V))) ◁ conjugationAct qTwo (𝟙_ V) ≫
        conjugationAct qTwo (𝟙_ V) :=
  conjugationMul_act

/-- The action of `End(ℚ²)` on `ℚ² ⊗ 1` commutes with the right action of `1`. -/
theorem conjugationAct_mul_qTwo :
    conjugationAct qTwo (𝟙_ V) ▷ 𝟙_ V ≫ (α_ qTwo (𝟙_ V) (𝟙_ V)).hom ≫
        qTwo ◁ (MonObj.mul : 𝟙_ V ⊗ 𝟙_ V ⟶ 𝟙_ V) =
      (α_ _ _ _).hom ≫ (qTwo ⊗ (𝟙_ V ⊗ (qTwoᘁ : V))) ◁
          ((α_ qTwo (𝟙_ V) (𝟙_ V)).hom ≫ qTwo ◁ (MonObj.mul : 𝟙_ V ⊗ 𝟙_ V ⟶ 𝟙_ V)) ≫
        conjugationAct qTwo (𝟙_ V) :=
  conjugationAct_mul

/-- The descent of the identity of `ℚ² ⊗ End(ℚ²)` is the identity of `ℚ² ⊗ (ℚ² ⊗ 1)`: the
restriction along the unit of `End(ℚ²)` followed by the action gives back `ℚ² ⊗ 1`. Reading the
restriction along the coevaluation alone, or acting through the other evaluation, fails it. -/
theorem conjugationDescend_id_qTwo :
    conjugationDescend qTwo (𝟙_ V) (𝟙 (qTwo ⊗ (qTwo ⊗ (𝟙_ V ⊗ (qTwoᘁ : V))))) = 𝟙 _ :=
  conjugationDescend_id

/-- The free extension of `σ` followed by the restriction along the unit, `σ` the coordinate swap
of `ℚ²`, computed: it is `σ ⊗ id_(ℚ² ⊗ 1)`. -/
theorem conjugationExtend_swap :
    conjugationExtend qTwo (𝟙_ V) (qTwoSwap ≫ (ρ_ qTwo).inv ≫
        qTwo ◁ ExactPairing.conjugationOne qTwo (qTwoᘁ : V) (𝟙_ V)) =
      qTwoSwap ▷ (qTwo ⊗ 𝟙_ V) := by
  have h := conjugationDescend_id (X := qTwo) (A := 𝟙_ V) (M := qTwo)
  simp only [conjugationDescend, Category.comp_id] at h
  rw [conjugationExtend, comp_whiskerRight, Category.assoc, ← conjugationExtend, h,
    Category.comp_id]

/-- The descent of `σ ⊗ id_B` (`B = End(ℚ²)`, `σ` the coordinate swap) computed: it is
`σ ⊗ id_(ℚ² ⊗ 1)`. -/
theorem conjugationDescend_swap :
    conjugationDescend qTwo (𝟙_ V) (qTwoSwap ▷ (qTwo ⊗ (𝟙_ V ⊗ (qTwoᘁ : V)))) =
      qTwoSwap ▷ (qTwo ⊗ 𝟙_ V) := by
  rw [conjugationDescend, whisker_exchange, ← rightUnitor_inv_naturality_assoc]
  exact conjugationExtend_swap

/-- `σ ⊗ id_B` is a map of right `B`-modules, `B = End(ℚ²)` (the naturality of the associator). -/
theorem swap_conjugationMul :
    (qTwoSwap ▷ (qTwo ⊗ (𝟙_ V ⊗ (qTwoᘁ : V)))) ▷ _ ≫ (α_ _ _ _).hom ≫
        qTwo ◁ ExactPairing.conjugationMul qTwo (qTwoᘁ : V) (𝟙_ V) =
      (α_ _ _ _).hom ≫ qTwo ◁ ExactPairing.conjugationMul qTwo (qTwoᘁ : V) (𝟙_ V) ≫
        qTwoSwap ▷ (qTwo ⊗ (𝟙_ V ⊗ (qTwoᘁ : V))) := by
  rw [associator_naturality_left_assoc, whisker_exchange]

/-- EGNO's defining clause `g̃ ⊗ id_X∗ = g`, applied at `X = ℚ²` (not invertible), `A = 1`,
`g = σ ⊗ id_B`. -/
theorem conjugationDescend_whiskerRight_swap :
    conjugationDescend qTwo (𝟙_ V) (qTwoSwap ▷ (qTwo ⊗ (𝟙_ V ⊗ (qTwoᘁ : V)))) ▷ (qTwoᘁ : V) =
      (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).hom ≫ qTwoSwap ▷ (qTwo ⊗ (𝟙_ V ⊗ (qTwoᘁ : V))) ≫
        _ ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv :=
  conjugationDescend_whiskerRight _ swap_conjugationMul

/-- The uniqueness half of the descent, applied at `X = ℚ²` (which is not invertible):
the right `A`-module map `σ ⊗ id_(ℚ² ⊗ 1)` has the same tensor with `(ℚ²)∗` as the descent of
`σ ⊗ id_B`, so it IS that descent (a second proof of `conjugationDescend_swap`, through the
clause and the uniqueness). -/
theorem conjugationDescend_swap_of_unique :
    conjugationDescend qTwo (𝟙_ V) (qTwoSwap ▷ (qTwo ⊗ (𝟙_ V ⊗ (qTwoᘁ : V)))) =
      qTwoSwap ▷ (qTwo ⊗ 𝟙_ V) := by
  refine eq_of_whiskerRight_of_mul _ _ (conjugationDescend_mul _) ?_ ?_
  · rw [associator_naturality_left_assoc, whisker_exchange]
  · rw [conjugationDescend_whiskerRight _ swap_conjugationMul]
    monoidal

/-- `g̃` is a map of right `A`-modules, applied at `g = σ ⊗ id_B`. -/
theorem conjugationDescend_mul_swap :
    conjugationDescend qTwo (𝟙_ V) (qTwoSwap ▷ (qTwo ⊗ (𝟙_ V ⊗ (qTwoᘁ : V)))) ▷ 𝟙_ V ≫
        (α_ _ _ _).hom ≫ qTwo ◁ ((α_ _ _ _).hom ≫ qTwo ◁ (MonObj.mul : 𝟙_ V ⊗ 𝟙_ V ⟶ 𝟙_ V)) =
      (α_ _ _ _).hom ≫ qTwo ◁ ((α_ _ _ _).hom ≫ qTwo ◁ (MonObj.mul : 𝟙_ V ⊗ 𝟙_ V ⟶ 𝟙_ V)) ≫
        conjugationDescend qTwo (𝟙_ V) (qTwoSwap ▷ (qTwo ⊗ (𝟙_ V ⊗ (qTwoᘁ : V)))) :=
  conjugationDescend_mul _

/-- The descent is functorial: applied at `g = g' = σ ⊗ id_B`. -/
theorem conjugationDescend_comp_swap :
    conjugationDescend qTwo (𝟙_ V) (qTwoSwap ▷ (qTwo ⊗ (𝟙_ V ⊗ (qTwoᘁ : V))) ≫
        qTwoSwap ▷ (qTwo ⊗ (𝟙_ V ⊗ (qTwoᘁ : V)))) =
      qTwoSwap ▷ (qTwo ⊗ 𝟙_ V) ≫ qTwoSwap ▷ (qTwo ⊗ 𝟙_ V) := by
  rw [conjugationDescend_comp _ _ swap_conjugationMul, conjugationDescend_swap]

/-- The coordinate swap of `ℚ²` is an involution. -/
theorem qTwoSwap_qTwoSwap : qTwoSwap ≫ qTwoSwap = 𝟙 qTwo := by
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  funext i
  fin_cases i <;> rfl

/-- The coordinate swap of `ℚ²`, as an isomorphism. -/
def qTwoSwapIso : qTwo ≅ qTwo := ⟨qTwoSwap, qTwoSwap, qTwoSwap_qTwoSwap, qTwoSwap_qTwoSwap⟩

/-- The descended isomorphism of `σ ⊗ id_B`, its map computed: `σ ⊗ id_(ℚ² ⊗ 1)`. -/
theorem conjugationDescendIso_swap :
    (conjugationDescendIso qTwo (𝟙_ V) (whiskerRightIso qTwoSwapIso _)
      swap_conjugationMul).hom = qTwoSwap ▷ (qTwo ⊗ 𝟙_ V) :=
  conjugationDescend_swap

/-- The dual of the swap isomorphism of `ℚ²`: its map is the transpose, evaluated
`⟨σ∗ ξ, v⟩ = ⟨ξ, σ v⟩` (taking the transpose of the inverse instead agrees here only because
`σ` is an involution; the clause is stated for the map). -/
theorem rightAdjointMateIso_evaluation_swap :
    (rightAdjointMateIso qTwoSwapIso).hom ▷ qTwo ≫ ε_ qTwo (qTwoᘁ : V) =
      (qTwoᘁ : V) ◁ qTwoSwap ≫ ε_ qTwo (qTwoᘁ : V) :=
  rightAdjointMate_comp_evaluation _

/-- `(X ⊗ Y)∗ ≅ Y∗ ⊗ X∗` is natural in `X`, at the swap `σ` of `ℚ²` and `Y = ℚ²`:
`(σ ⊗ id)∗ = id ⊗ σ∗` (with the factors of the dual reversed). -/
theorem rightDualTensorIso_natural_swap :
    (qTwoᘁ : V) ◁ qTwoSwapᘁ ≫ (rightDualTensorIso qTwo qTwo).inv =
      (rightDualTensorIso qTwo qTwo).inv ≫ (qTwoSwap ▷ qTwo)ᘁ :=
  whiskerLeft_rightAdjointMate_rightDualTensorIso_inv _ _

/-- `(M ⊗ A)∗∗ ≅ M∗∗ ⊗ A∗∗` is natural in `M`, at the swap `σ` of `ℚ²` and `A = End(ℚ²)`. -/
theorem doubleDualTensorIso_natural_swap :
    ((qTwoSwap ▷ endQTwo.X)ᘁ)ᘁ ≫ (doubleDualTensorIso qTwo endQTwo.X).hom =
      (doubleDualTensorIso qTwo endQTwo.X).hom ≫ (qTwoSwapᘁ)ᘁ ▷ ((endQTwo.Xᘁ : V)ᘁ : V) :=
  doubleDualTensorIso_natural_left _ _

/-- `σ ⊗ id_A` is a map of free right `A`-modules, `A = End(ℚ²)`. -/
theorem swap_mul_endQTwo :
    (α_ qTwo endQTwo.X endQTwo.X).hom ≫ qTwo ◁ (MonObj.mul : endQTwo.X ⊗ endQTwo.X ⟶ endQTwo.X) ≫
        qTwoSwap ▷ endQTwo.X =
      (qTwoSwap ▷ endQTwo.X) ▷ endQTwo.X ≫ (α_ qTwo endQTwo.X endQTwo.X).hom ≫
        qTwo ◁ (MonObj.mul : endQTwo.X ⊗ endQTwo.X ⟶ endQTwo.X) := by
  rw [whisker_exchange, ← associator_naturality_left_assoc]

/-- The double dual of the module map `σ ⊗ id_A`, `A = End(ℚ²)` (not commutative), is a map of
free right `A∗∗`-modules. -/
theorem doubleDual_linear_endQTwo :
    ((doubleDualTensorIso qTwo endQTwo.X).inv ≫ ((qTwoSwap ▷ endQTwo.X)ᘁ)ᘁ ≫
        (doubleDualTensorIso qTwo endQTwo.X).hom) ▷ _ ≫ (α_ _ _ _).hom ≫
        _ ◁ doubleDualMul endQTwo.X =
      (α_ _ _ _).hom ≫ _ ◁ doubleDualMul endQTwo.X ≫
        (doubleDualTensorIso qTwo endQTwo.X).inv ≫ ((qTwoSwap ▷ endQTwo.X)ᘁ)ᘁ ≫
        (doubleDualTensorIso qTwo endQTwo.X).hom :=
  doubleDual_linear _ swap_mul_endQTwo

/-- DEGENERATE (`A ≅ 1`, `D = 1`): `ρ∗∗_{ℚ²}` is a map of modules over the conjugation algebra,
at the envelope of `Vec_ℚ`. -/
theorem hopfFreeSwapDoubleDualIso_linear_qTwo :
    (EnvelopingCategory.DualDistinguishedObject.hopfFreeSwapDoubleDualIso bimIso
        dualDistinguishedObjectVec qTwo).hom ▷ _ ≫ (α_ _ _ _).hom ≫
        _ ◁ ExactPairing.conjugationMul _ _ _ =
      (α_ _ _ _).hom ≫ _ ◁ ExactPairing.conjugationMul _ _ _ ≫
        (EnvelopingCategory.DualDistinguishedObject.hopfFreeSwapDoubleDualIso bimIso
          dualDistinguishedObjectVec qTwo).hom :=
  EnvelopingCategory.DualDistinguishedObject.hopfFreeSwapDoubleDualIso_linear bimIso _ _

/-- DEGENERATE (`A ≅ 1`, `D = 1`): EGNO's clause `ρ̃_V ⊗ id_(D⊠1)∗ = ρ∗∗_V` at `V = ℚ²`. -/
theorem hopfFreeSwapTilde_whiskerRight_qTwo :
    EnvelopingCategory.DualDistinguishedObject.hopfFreeSwapTilde bimIso
        dualDistinguishedObjectVec qTwo ▷ _ =
      (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).hom ≫
        (EnvelopingCategory.DualDistinguishedObject.hopfFreeSwapDoubleDualIso bimIso
          dualDistinguishedObjectVec qTwo).hom ≫ _ ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv :=
  EnvelopingCategory.DualDistinguishedObject.hopfFreeSwapTilde_whiskerRight bimIso _ _

/-- DEGENERATE (`A ≅ 1`, `D = 1`): `ρ̃_{ℚ²}` as an isomorphism; its map is `ρ̃_{ℚ²}`. -/
theorem hopfFreeSwapTildeIso_hom_qTwo :
    (EnvelopingCategory.DualDistinguishedObject.hopfFreeSwapTildeIso bimIso
        dualDistinguishedObjectVec qTwo).hom =
      EnvelopingCategory.DualDistinguishedObject.hopfFreeSwapTilde bimIso
        dualDistinguishedObjectVec qTwo :=
  EnvelopingCategory.DualDistinguishedObject.hopfFreeSwapTildeIso_hom bimIso _ _

/-- DEGENERATE (`A ≅ 1`, `D = 1`): `ρ_1 = id` in `P` at the envelope of `Vec_ℚ`. -/
theorem hopfFreeSwapBaseIso_unit_vec :
    EnvelopingCategory.DualDistinguishedObject.hopfFreeSwapBaseIso (E := envelopingV) bimIso
      (𝟙_ V) = Iso.refl _ :=
  EnvelopingCategory.DualDistinguishedObject.hopfFreeSwapBaseIso_unit bimIso

/-- DEGENERATE (`A ≅ 1`, `D = 1`): `ρ∗∗_1 = id` at the envelope of `Vec_ℚ`. -/
theorem hopfFreeSwapDoubleDualIso_unit_vec :
    (EnvelopingCategory.DualDistinguishedObject.hopfFreeSwapDoubleDualIso bimIso
      dualDistinguishedObjectVec (𝟙_ V)).hom = 𝟙 _ :=
  EnvelopingCategory.DualDistinguishedObject.hopfFreeSwapDoubleDualIso_unit bimIso _

/-- DEGENERATE (`A ≅ 1`, `D = 1`): `ρ̃_1 = id` at the envelope of `Vec_ℚ`. -/
theorem hopfFreeSwapTilde_unit_vec :
    EnvelopingCategory.DualDistinguishedObject.hopfFreeSwapTilde bimIso
      dualDistinguishedObjectVec (𝟙_ V) = 𝟙 _ :=
  EnvelopingCategory.DualDistinguishedObject.hopfFreeSwapTilde_unit bimIso _

/-- DEGENERATE (`A ≅ 1`, `D = 1`): `ρ̃_{ℚ²}` is a map of right `A`-modules at the envelope of
`Vec_ℚ`. -/
theorem hopfFreeSwapTilde_mul_qTwo :
    EnvelopingCategory.DualDistinguishedObject.hopfFreeSwapTilde bimIso
        dualDistinguishedObjectVec qTwo ▷ ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)) ≫ (α_ _ _ _).hom ≫
        _ ◁ ((α_ _ _ _).hom ≫ _ ◁ (MonObj.mul :
          ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)) ⊗ ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)) ⟶ ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)))) =
      (α_ _ _ _).hom ≫ _ ◁ ((α_ _ _ _).hom ≫ _ ◁ (MonObj.mul :
          ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)) ⊗ ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)) ⟶ ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)))) ≫
        EnvelopingCategory.DualDistinguishedObject.hopfFreeSwapTilde bimIso
          dualDistinguishedObjectVec qTwo :=
  EnvelopingCategory.DualDistinguishedObject.hopfFreeSwapTilde_mul bimIso _ _

end

end DoubleDualSwapSanity
