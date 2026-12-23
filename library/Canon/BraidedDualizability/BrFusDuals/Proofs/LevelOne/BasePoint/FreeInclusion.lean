/-
The inclusion of the first factor into a composite with a free one.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.CounitInclusion
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.FreeRelativeProductLeft
import Canon.Lemmas.BraidedDualizability.VectHComposite
import Canon.Lemmas.PrTensor.CompositeUnit

/-!
# The inclusion of the first factor into a composite with a free one

When the middle braided tensor category acts freely on the unit of the second factor of a
composite of central algebras, the first factor is the composite.

* `BraidedDualizability.LevelOne.isEquivalence_leftAction_unit`: the second factor is free.
* `BraidedDualizability.LevelOne.isEquivalence_fstInclusion`: the inclusion is an equivalence.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.LevelOne

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

variable {k : Type u} [Field k] {A₁ A₂ A₃ : BrTensCat k} {C₂ : CentralAlg A₂ A₃}
  (hq : (C₂.left ⋙ Center.forget C₂.carrier).IsEquivalence)

include hq

/-- The second factor is free on the unit over the middle braided tensor category. -/
theorem isEquivalence_leftAction_unit :
    ((MonoidalLeftAction.curriedAction A₂.carrier C₂.carrier).flip.obj
      (𝟙_ C₂.carrier)).IsEquivalence :=
  @Functor.isEquivalence_of_iso _ _ _ _ _ _
    (Functor.isoWhiskerLeft (C₂.left ⋙ Center.forget C₂.carrier)
      (rightUnitorNatIso C₂.carrier).symm :) hq

/-- The inclusion of the first factor into a composite with a free one is an equivalence. -/
theorem isEquivalence_fstInclusion {C₁ : CentralAlg A₁ A₂} {CC : CentralAlg A₁ A₃}
    (c : CentralAlg.Composite C₁ C₂ CC) : (fstInclusion c).IsEquivalence := by
  have := C₁.toTensCat.isPrTensor.locallyPresentable
  have := C₂.toTensCat.isPrTensor.locallyPresentable
  have := isEquivalence_leftAction_unit hq
  have := isEquivalence_flip_obj_generator c.isRelativeDeligneKellyProduct
    ⟨fun x => C₁.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.2 _,
      fun x => (CentralAlg.isCocontinuousLinear_right_forget C₁).comp k
        (C₁.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.1 x)⟩
    ⟨fun x => C₂.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.1 _,
      fun x => (PrTensorLemmas.isCocontinuousLinear_left_forget C₂).comp k
        (C₂.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.2 x)⟩ (𝟙_ C₂.carrier)
  exact Functor.isEquivalence_of_iso
    (NatIso.ofComponents (F := c.balanced.functor.flip.obj (𝟙_ C₂.carrier))
      (G := fstInclusion c) (fun _ => Iso.refl _) fun {x y} f => by
      change (c.balanced.functor.map f).app (𝟙_ C₂.carrier) ≫ 𝟙 _ =
        𝟙 _ ≫ ((c.balanced.functor.map f).app (𝟙_ C₂.carrier) ≫
          (c.balanced.functor.obj y).map (𝟙 (𝟙_ C₂.carrier)))
      simp)

end BraidedDualizability.LevelOne

end
