import Canon.CategoryTheory.Monoidal.Fusion.Distinguished.HopfFreeSwap
import Canon.Models.EnvelopingVecQ

namespace HopfFreeSwapSanity

open CategoryTheory MonoidalCategory MonoidalCategory.MonoidalLeftAction EnvelopingVecQ
open scoped EnvelopingVecQ TensorProduct

/-- EGNO Proposition 7.18.5, proof of (a): `(V ⊠ 1) ∘ 1 = V`. In the model the action is
`(X ⊠ Y) ∘ W = (X ⊗ W) ⊗ Y`, and the identification sends `(v ⊗ a) ⊗ b` to `(a b) v`: here
`(v ⊗ 2) ⊗ 3 ↦ 6 v`. -/
theorem leftActionUnitIso_apply_qTwo (v : Fin 2 → ℚ) :
    (EnvelopingCategory.leftActionUnitIso (E := envelopingV) bimIso qTwo).hom.hom.hom
      ((v ⊗ₜ[ℚ] (2 : ℚ)) ⊗ₜ[ℚ] (3 : ℚ)) = (6 : ℚ) • v := by
  change (3 : ℚ) • (2 : ℚ) • v = (6 : ℚ) • v
  rw [smul_smul]
  norm_num

/-- EGNO Proposition 7.18.5, proof of (a): `(1 ⊠ V) ∘ 1 = V`, sending `(a ⊗ v) ⊗ b` to `(a b) v`:
here `(2 ⊗ v) ⊗ 3 ↦ 6 v`. -/
theorem rightActionUnitIso_apply_qTwo (v : Fin 2 → ℚ) :
    (EnvelopingCategory.rightActionUnitIso (E := envelopingV) bimIso qTwo).hom.hom.hom
      (((2 : ℚ) ⊗ₜ[ℚ] v) ⊗ₜ[ℚ] (3 : ℚ)) = (6 : ℚ) • v := by
  change ((2 : ℚ) • (3 : ℚ)) • v = (6 : ℚ) • v
  norm_num

/-- DEGENERATE (the `Vec_ℚ` envelope, `A ≅ 1`). EGNO Proposition 7.18.5 (b): `ρ` is natural, applied
to the coordinate swap of `ℚ²`:
`((σ ⊠ 1) ⊗ id_A) ≫ ρ_{ℚ²} = ρ_{ℚ²} ≫ ((1 ⊠ σ) ⊗ id_A)`. -/
theorem hopfFreeSwapIso_naturality_qTwoSwap :
    (envelopingV.tensor.map qTwoSwap).app (𝟙_ V) ⊵ₗ
        (internalHomModFunctor V (𝟙_ V)).obj (𝟙_ V) ≫
      (EnvelopingCategory.hopfFreeSwapIso bimIso qTwo).hom =
    (EnvelopingCategory.hopfFreeSwapIso bimIso qTwo).hom ≫
      (envelopingV.tensor.obj (𝟙_ V)).map qTwoSwap ⊵ₗ
        (internalHomModFunctor V (𝟙_ V)).obj (𝟙_ V) :=
  EnvelopingCategory.hopfFreeSwapIso_naturality bimIso qTwoSwap

/-- DEGENERATE (the `Vec_ℚ` envelope, `A ≅ 1`). EGNO Proposition 7.18.5 (b), unit clause: `ρ_1 = id`
in the model. -/
theorem hopfFreeSwapIso_unit_envelopingV :
    EnvelopingCategory.hopfFreeSwapIso (E := envelopingV) bimIso (𝟙_ V) = Iso.refl _ :=
  EnvelopingCategory.hopfFreeSwapIso_unit bimIso

/-- The multiplication of the envelope `Vec_ℚ ⊠ Vec_ℚ^mop = Vec_ℚ`, a value:
`(X ⊗ Y) ⊗ (X' ⊗ Y') ⟶ (X ⊗ X') ⊗ (Y ⊗ Y') ⟶ (X ⊗ X') ⊗ (Y' ⊗ Y)`: the second factors multiply
in the opposite order (the `mop` of `C ⊠ Cᵐᵒᵖ`). -/
theorem boxMulIso_hom_envelopingV (X Y X' Y' : V) :
    (EnvelopingCategory.boxMulIso envelopingV X Y X' Y').hom =
      tensorμ X Y X' Y' ≫ (X ⊗ X') ◁ (β_ Y Y').hom :=
  envelopingV_μ X Y X' Y'

/-- The associativity clause of the bimodule action holds for the model's `bimIso`, in the form
taken by the tensoriality theorem. -/
theorem bimIso_assoc (X Y X' Y' W : V) :
    (EnvelopingCategory.boxMulIso envelopingV X Y X' Y').hom ⊵ₗ W ≫
        ((bimIso.hom.app (X ⊗ X')).app (Y' ⊗ Y)).app W ≫
        (α_ ((X ⊗ X') ⊗ W) Y' Y).inv ≫ ((α_ X X' W).hom ▷ Y' ≫ (α_ X (X' ⊗ W) Y').hom) ▷ Y =
      (αₗ ((envelopingV.tensor.obj X).obj Y) ((envelopingV.tensor.obj X').obj Y') W).hom ≫
        (envelopingV.tensor.obj X).obj Y ⊴ₗ ((bimIso.hom.app X').app Y').app W ≫
        ((bimIso.hom.app X).app Y).app ((X' ⊗ W) ⊗ Y') := by
  rw [boxMulIso_hom_envelopingV]
  exact bim_assoc X Y X' Y' W

/-- DEGENERATE (the `Vec_ℚ` envelope, `A ≅ 1`). EGNO Proposition 7.18.5 (b), Remark 7.18.6, diagram
(7.57): the tensoriality of `ρ`, applied
at `V = W = ℚ²` in the model. -/
theorem hopfFreeSwapIso_tensor_qTwo :
    (αₗ ((envelopingV.tensor.obj qTwo).obj (𝟙_ V)) ((envelopingV.tensor.obj qTwo).obj (𝟙_ V))
          ((internalHomModFunctor V (𝟙_ V)).obj (𝟙_ V))).inv ≫
        ((EnvelopingCategory.boxMulIso envelopingV qTwo (𝟙_ V) qTwo (𝟙_ V)).hom ≫
            (envelopingV.tensor.obj (qTwo ⊗ qTwo)).map (λ_ (𝟙_ V)).hom) ⊵ₗ
          (internalHomModFunctor V (𝟙_ V)).obj (𝟙_ V) ≫
        (EnvelopingCategory.hopfFreeSwapIso bimIso (qTwo ⊗ qTwo)).hom =
      (envelopingV.tensor.obj qTwo).obj (𝟙_ V) ⊴ₗ
          (EnvelopingCategory.hopfFreeSwapIso bimIso qTwo).hom ≫
        (αₗ ((envelopingV.tensor.obj qTwo).obj (𝟙_ V)) ((envelopingV.tensor.obj (𝟙_ V)).obj qTwo)
          ((internalHomModFunctor V (𝟙_ V)).obj (𝟙_ V))).inv ≫
        EnvelopingCategory.boxCommute envelopingV qTwo qTwo ⊵ₗ
          (internalHomModFunctor V (𝟙_ V)).obj (𝟙_ V) ≫
        (αₗ ((envelopingV.tensor.obj (𝟙_ V)).obj qTwo) ((envelopingV.tensor.obj qTwo).obj (𝟙_ V))
          ((internalHomModFunctor V (𝟙_ V)).obj (𝟙_ V))).hom ≫
        (envelopingV.tensor.obj (𝟙_ V)).obj qTwo ⊴ₗ
          (EnvelopingCategory.hopfFreeSwapIso bimIso qTwo).hom ≫
        (αₗ ((envelopingV.tensor.obj (𝟙_ V)).obj qTwo) ((envelopingV.tensor.obj (𝟙_ V)).obj qTwo)
          ((internalHomModFunctor V (𝟙_ V)).obj (𝟙_ V))).inv ≫
        ((EnvelopingCategory.boxMulIso envelopingV (𝟙_ V) qTwo (𝟙_ V) qTwo).hom ≫
            (envelopingV.tensor.map (λ_ (𝟙_ V)).hom).app (qTwo ⊗ qTwo)) ⊵ₗ
          (internalHomModFunctor V (𝟙_ V)).obj (𝟙_ V) :=
  EnvelopingCategory.hopfFreeSwapIso_tensor bimIso_assoc qTwo qTwo

end HopfFreeSwapSanity
