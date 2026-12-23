/-
The closed loop of one arc ball.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Resolution.Handle
import Canon.Lemmas.TensorCat.ModularityCriterion
import Canon.Lemmas.TensorCat.RibbonScalarDim

/-!
# The loop through the coupon of an arc ball

An identification of `U` with the right dual of `U'` closed by the coevaluation of the duality
it gives and by the evaluation is a loop, whose value is the dimension of `U`.

## Main results

* `DefectTQFT.handleLoop_eq`: the value.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe w v u

namespace DefectTQFT

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

variable (k) in
/-- **The loop through the coupon is the dimension.** -/
theorem handleLoop_eq (hθ : TensorCat.IsRibbon θ)
    (hC : Function.Bijective (algebraMap k (End (𝟙_ C)))) {U U' : C} (e : U ≅ (U'ᘁ : C)) :
    letI := handlePairing θ e
    η_ U U' ≫ e.hom ▷ U' ≫ ε_ U' (U'ᘁ : C) =
      TensorCat.ribbonScalarDim k θ U • 𝟙 (𝟙_ C) := by
  let := TensorCat.twistedPairing θ U'
  show (η_ (U'ᘁ : C) U' ≫ e.inv ▷ U') ≫ e.hom ▷ U' ≫ ε_ U' (U'ᘁ : C) = _
  rw [Category.assoc, ← comp_whiskerRight_assoc, e.inv_hom_id, id_whiskerRight, Category.id_comp,
    TensorCat.ribbonScalarDim_eq_of_iso k θ e, TensorCat.ribbonScalarDim,
    TensorCat.endScalar_smul_id_eq hC, ← TensorCat.leftTrace_twistedPairing_id hθ.1 U']
  simp [Pivotal.leftTrace]

end DefectTQFT

end
