import Canon.CategoryTheory.Monoidal.Fusion.Distinguished.DoubleDualAlgebra
import Canon.Models.EnvelopingVecQDual

namespace DoubleDualAlgebraSanity

open CategoryTheory MonoidalCategory EnvelopingVecQ EnvelopingVecQDual
open scoped EnvelopingVecQ

attribute [local instance] EnvelopingVecQDual.actionRight_unit_full EnvelopingVecQDual.actionRight_unit_faithful
  EnvelopingVecQDual.isIso_one

noncomputable section

/-- EGNO (7.65), the algebra on the right: associativity of the conjugation multiplication at
`X = ℚ²`, `A = 1` (the algebra `End(ℚ²)`). -/
theorem conjugationMul_assoc_qTwo :
    ExactPairing.conjugationMul qTwo (qTwoᘁ : V) (𝟙_ V) ▷ (qTwo ⊗ (𝟙_ V ⊗ (qTwoᘁ : V))) ≫
        ExactPairing.conjugationMul qTwo (qTwoᘁ : V) (𝟙_ V) =
      (α_ _ _ _).hom ≫
        (qTwo ⊗ (𝟙_ V ⊗ (qTwoᘁ : V))) ◁ ExactPairing.conjugationMul qTwo (qTwoᘁ : V) (𝟙_ V) ≫
        ExactPairing.conjugationMul qTwo (qTwoᘁ : V) (𝟙_ V) :=
  ExactPairing.conjugationMul_assoc qTwo (qTwoᘁ : V) (𝟙_ V)

/-- EGNO (7.65), the algebra on the right: the left unit law at `X = ℚ²`, `A = 1`. -/
theorem conjugationOne_mul_qTwo :
    ExactPairing.conjugationOne qTwo (qTwoᘁ : V) (𝟙_ V) ▷ (qTwo ⊗ (𝟙_ V ⊗ (qTwoᘁ : V))) ≫
        ExactPairing.conjugationMul qTwo (qTwoᘁ : V) (𝟙_ V) = (λ_ _).hom :=
  ExactPairing.conjugationOne_mul qTwo (qTwoᘁ : V) (𝟙_ V)

/-- EGNO (7.65), the algebra on the right: the right unit law at `X = ℚ²`, `A = 1`. -/
theorem conjugationMul_one_qTwo :
    (qTwo ⊗ (𝟙_ V ⊗ (qTwoᘁ : V))) ◁ ExactPairing.conjugationOne qTwo (qTwoᘁ : V) (𝟙_ V) ≫
        ExactPairing.conjugationMul qTwo (qTwoᘁ : V) (𝟙_ V) = (ρ_ _).hom :=
  ExactPairing.conjugationMul_one qTwo (qTwoᘁ : V) (𝟙_ V)

/-- The algebra `End(ℚ²) = ℚ² ⊗ 1 ⊗ (ℚ²)∗` of `Vec_ℚ`, as a monoid object. -/
def endQTwo : Mon V :=
  letI := ExactPairing.conjugationMonObj qTwo (qTwoᘁ : V) (𝟙_ V)
  Mon.mk (qTwo ⊗ (𝟙_ V ⊗ (qTwoᘁ : V)))

/-- The line `ℚ`, an invertible object of `Vec_ℚ` written apart from the unit. -/
abbrev lineQ : V := FGModuleCat.of ℚ ℚ

/-- `ℚ ⊗ ℚ²` is two-dimensional. -/
theorem finrank_lineQ_tensor_qTwo : Module.finrank ℚ (lineQ ⊗ qTwo : V) = 2 := by
  change Module.finrank ℚ (TensorProduct ℚ ℚ (Fin 2 → ℚ)) = 2
  simp

/-- `(ℚ²)∗` is two-dimensional. -/
theorem finrank_qTwo_dual : Module.finrank ℚ (qTwoᘁ : V) = 2 := by
  change Module.finrank ℚ (Module.Dual ℚ (Fin 2 → ℚ)) = 2
  simp

/-- An isomorphism `u : ℚ ⊗ ℚ² ≅ (ℚ²)∗` in `Vec_ℚ`, chosen by dimension. -/
def uQTwo : lineQ ⊗ qTwo ≅ (qTwoᘁ : V) :=
  (LinearEquiv.ofFinrankEq _ _
    (finrank_lineQ_tensor_qTwo.trans finrank_qTwo_dual.symm)).toFGModuleCatIso

/-- The isomorphism `A∗∗ ≅ X ⊗ A ⊗ X∗` produced by `uQTwo` (`X = ℚ`, `A = ℚ²`), and its
pairing with `A∗`: `⟨(u∗ ⋯)⁻¹ b, u y⟩ = ⟨ξ, x'⟩ ⟨u (x ⊗ a), a'⟩`. -/
theorem doubleDualIsoOfDualIso_inv_pairing_qTwo :
    (lineQ ⊗ (qTwo ⊗ (lineQᘁ : V))) ◁ uQTwo.hom ≫
        (MonoidalCategory.doubleDualIsoOfDualIso uQTwo).inv ▷ (qTwoᘁ : V) ≫
        ε_ (qTwoᘁ : V) ((qTwoᘁ : V)ᘁ : V) =
      𝟙 _ ⊗≫ (lineQ ⊗ qTwo) ◁ ε_ lineQ (lineQᘁ : V) ▷ qTwo ⊗≫ uQTwo.hom ▷ qTwo ≫
        ε_ qTwo (qTwoᘁ : V) :=
  MonoidalCategory.doubleDualIsoOfDualIso_inv_pairing uQTwo

/-- EGNO (7.65) at the envelope `Vec_ℚ ⊠ Vec_ℚ^mop = Vec_ℚ` with `D = 1`:
`A∗∗ ≅ (1 ⊠ 1) ⊗ A ⊗ (1 ⊠ 1)∗`. -/
def doubleDualIsoVec :=
  EnvelopingCategory.DualDistinguishedObject.doubleDualIso dualDistinguishedObjectVec

/-- DEGENERATE (`A ≅ 1`, `D = 1`): EGNO (7.65) at the envelope with `D = 1`: the pairing of `A∗∗`
with `A∗` through (7.65) and
(7.59). -/
theorem doubleDualIsoVec_inv_pairing :
    _ ◁ dualDistinguishedObjectVec.iso.hom ≫ doubleDualIsoVec.inv ▷ _ ≫
        ε_ ((((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)))ᘁ : V) (((((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)))ᘁ : V)ᘁ : V) =
      𝟙 _ ⊗≫ ((envelopingV.tensor.obj dualDistinguishedObjectVec.obj).obj (𝟙_ V) ⊗
          ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V))) ◁
          ε_ ((envelopingV.tensor.obj dualDistinguishedObjectVec.obj).obj (𝟙_ V))
            (((envelopingV.tensor.obj dualDistinguishedObjectVec.obj).obj (𝟙_ V))ᘁ : V) ▷
            ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)) ⊗≫
        dualDistinguishedObjectVec.iso.hom ▷ ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)) ≫
          ε_ ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)) ((((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)))ᘁ : V) :=
  EnvelopingCategory.DualDistinguishedObject.doubleDualIso_inv_pairing dualDistinguishedObjectVec

/-- The comultiplication of `End(ℚ²)∗` is the transpose of the multiplication of `End(ℚ²)`, a
non-commutative algebra: `⟨Δφ, a ⊗ a'⟩ = φ(a a')` with the nested evaluation (first leg against
`a'`, second against `a`); the opposite comultiplication would fail it. -/
theorem dualComul_evaluation_endQTwo :
    MonoidalCategory.dualComul endQTwo.X ▷ (endQTwo.X ⊗ endQTwo.X) ≫
        ε_ (endQTwo.X ⊗ endQTwo.X) ((endQTwo.Xᘁ : V) ⊗ (endQTwo.Xᘁ : V)) =
      (endQTwo.Xᘁ : V) ◁ (MonObj.mul : endQTwo.X ⊗ endQTwo.X ⟶ endQTwo.X) ≫
        ε_ endQTwo.X (endQTwo.Xᘁ : V) :=
  MonoidalCategory.dualComul_evaluation endQTwo.X

/-- Contracting the second leg of the comultiplication of `End(ℚ²)∗` with `End(ℚ²)` is the
action (7.58) of `End(ℚ²)` on its dual. -/
theorem dualComul_contract_endQTwo :
    MonoidalCategory.dualComul endQTwo.X ▷ endQTwo.X ≫ (α_ _ _ _).hom ≫
        (endQTwo.Xᘁ : V) ◁ ε_ endQTwo.X (endQTwo.Xᘁ : V) ≫ (ρ_ _).hom =
      dualRightAction (MonObj.mul : endQTwo.X ⊗ endQTwo.X ⟶ endQTwo.X) :=
  MonoidalCategory.dualComul_contract endQTwo.X

/-- The multiplication of `End(ℚ²)∗∗`, evaluated against `End(ℚ²)∗`: the comultiplication of
`End(ℚ²)∗` followed by the nested evaluation. -/
theorem doubleDualMul_evaluation_endQTwo :
    MonoidalCategory.doubleDualMul endQTwo.X ▷ (endQTwo.Xᘁ : V) ≫
        ε_ (endQTwo.Xᘁ : V) ((endQTwo.Xᘁ : V)ᘁ : V) =
      (((endQTwo.Xᘁ : V)ᘁ : V) ⊗ ((endQTwo.Xᘁ : V)ᘁ : V)) ◁ MonoidalCategory.dualComul endQTwo.X ≫
        𝟙 _ ⊗≫ ((endQTwo.Xᘁ : V)ᘁ : V) ◁
          (ε_ (endQTwo.Xᘁ : V) ((endQTwo.Xᘁ : V)ᘁ : V) ▷ (endQTwo.Xᘁ : V)) ⊗≫
        ε_ (endQTwo.Xᘁ : V) ((endQTwo.Xᘁ : V)ᘁ : V) :=
  MonoidalCategory.doubleDualMul_evaluation endQTwo.X

/-- The unit of `End(ℚ²)∗∗` evaluated against `φ ∈ End(ℚ²)∗` is `φ(1)`, `1` the identity
matrix `Σ eᵢ ⊗ eᵢ∗`. -/
theorem doubleDualOne_evaluation_endQTwo :
    MonoidalCategory.doubleDualOne endQTwo.X ▷ (endQTwo.Xᘁ : V) ≫
        ε_ (endQTwo.Xᘁ : V) ((endQTwo.Xᘁ : V)ᘁ : V) =
      (λ_ (endQTwo.Xᘁ : V)).hom ≫ (ρ_ (endQTwo.Xᘁ : V)).inv ≫
        (endQTwo.Xᘁ : V) ◁ (MonObj.one : 𝟙_ V ⟶ endQTwo.X) ≫ ε_ endQTwo.X (endQTwo.Xᘁ : V) :=
  MonoidalCategory.doubleDualOne_evaluation endQTwo.X

/-- DEGENERATE (`A ≅ 1`, `D = 1`: one-dimensional commutative algebras): EGNO (7.65),
multiplicative half, at the envelope of `Vec_ℚ`. -/
theorem doubleDualIsoVec_inv_mul :
    ExactPairing.conjugationMul ((envelopingV.tensor.obj dualDistinguishedObjectVec.obj).obj (𝟙_ V))
        (((envelopingV.tensor.obj dualDistinguishedObjectVec.obj).obj (𝟙_ V))ᘁ : V)
        ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)) ≫ doubleDualIsoVec.inv =
      (doubleDualIsoVec.inv ⊗ₘ doubleDualIsoVec.inv) ≫
        MonoidalCategory.doubleDualMul ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)) :=
  EnvelopingCategory.DualDistinguishedObject.doubleDualIso_inv_mul dualDistinguishedObjectVec

/-- DEGENERATE (`A ≅ 1`, `D = 1`): EGNO (7.65), unit half, at the envelope of `Vec_ℚ`. -/
theorem doubleDualIsoVec_inv_one :
    ExactPairing.conjugationOne ((envelopingV.tensor.obj dualDistinguishedObjectVec.obj).obj (𝟙_ V))
        (((envelopingV.tensor.obj dualDistinguishedObjectVec.obj).obj (𝟙_ V))ᘁ : V)
        ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)) ≫ doubleDualIsoVec.inv =
      MonoidalCategory.doubleDualOne ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)) :=
  EnvelopingCategory.DualDistinguishedObject.doubleDualIso_inv_one dualDistinguishedObjectVec

/-- EGNO (7.65) at the envelope with `D = 1`: the algebra `(1 ⊠ 1) ⊗ A ⊗ (1 ⊠ 1)∗` on the right,
built from the canonical algebra `A = Hom(1, 1)` of `Vec_ℚ`. -/
def conjugationAlgebraVec : Mon V :=
  letI := ExactPairing.conjugationMonObj
    ((envelopingV.tensor.obj dualDistinguishedObjectVec.obj).obj (𝟙_ V))
    (((envelopingV.tensor.obj dualDistinguishedObjectVec.obj).obj (𝟙_ V))ᘁ : V)
    ((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V))
  Mon.mk ((envelopingV.tensor.obj dualDistinguishedObjectVec.obj).obj (𝟙_ V) ⊗
    (((MonoidalLeftAction.internalHomFunctor V (𝟙_ V)).obj (𝟙_ V)) ⊗
      (((envelopingV.tensor.obj dualDistinguishedObjectVec.obj).obj (𝟙_ V))ᘁ : V)))

end

end DoubleDualAlgebraSanity
