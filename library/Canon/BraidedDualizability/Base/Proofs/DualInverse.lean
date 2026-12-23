/-
The dual of a finite semisimple bimodule category as its inverse.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Invertible.Criterion

/-!
# The dual of a bimodule category as an inverse

Let `M` be a finite semisimple centred bimodule category from `C` to `D` such that `D` is the
category of module endofunctors of `M` and the unit of `C` is a retract of a value of a module
functor on `M`. Then the dual of `M` is an inverse of it.

* `BraidedDualizability.isComposite_dual_of_isEquivalence`: both composites with the dual.

See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Section 7.12.
-/

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability

open Canon

attribute [local instance] shrinkHomsLeftAction shrinkHomsRightAction
  shrinkHomsRightActionStruct shrinkHomsLeftActionStruct

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  Canon.BimoduleCategory.regular TensorCatBimodule.isBilinearAction
  PresentableLinearCategory.hasColimitsOfSize TensorCatBimodule.preservesColimits_left
  TensorCatBimodule.preservesColimits_right TensorCatBimodule.preservesColimits_right'
  TensorCat.isBilinearAction TensorCat.preservesColimits_actionLeft
  TensorCat.preservesColimits_actionRight TensorCat.preservesColimits_actionRight'

variable {k : Type w} [Field k] [CharZero k] {A B : BraidedTensorCat.{w, w, w + 1} k}
  {C D : CentralAlgebra A B} (M : CenteredBimodule C D)

/-- If the right action identifies `D` with the module endofunctors and the unit of `C` is a
retract of a value of a module functor, the dual is inverse on both sides. -/
theorem isComposite_dual_of_isEquivalence (hC : C.IsMultifusion) (hM : M.IsFiniteSemisimple)
    [LocallySmall.{w} (CocontinuousModuleFunctor k C.carrier M.carrier C.carrier)]
    [IsLocallyPresentable.{w}
      (ShrinkHoms (CocontinuousModuleFunctor k C.carrier M.carrier C.carrier))]
    [(MonoidalLeftAction.actionRight D.carrier
      (CocontinuousModuleFunctor.idObj k C.carrier M.carrier)).IsEquivalence]
    (hunit : ∃ (φ : CocontinuousModuleFunctor k C.carrier M.carrier C.carrier) (m : M.carrier),
      Nonempty (Retract (𝟙_ C.carrier) (φ.obj.functor.obj m))) :
    M.IsComposite M.dual C.identityBimodule ∧ M.dual.IsComposite M D.identityBimodule := by
  have := hM.locallySmall hC M.carrier
  have := hM.isLocallyPresentable_moduleFunctors hM hC
  let VC := M.dualComposition M hC hM
  obtain ⟨φ, m₀, ⟨R⟩⟩ := hunit
  have := C.isLocallyPresentable
  refine ⟨?_, ?_⟩
  · exact ⟨CocontinuousModuleFunctor.evalBimoduleBalanced k C.carrier D.carrier C.carrier
        M.carrier C.carrier,
      CocontinuousModuleFunctor.isBalancedDeligneKellyProduct_eval
        (φ := (ShrinkHoms.functor _).obj φ) M.isCocontinuousLinear_left' R,
      CocontinuousModuleFunctor.evalBimoduleBalanced_carriesCentering M.centeredLeft
        (CenteredStructure.regular k C.central.left),
      CocontinuousModuleFunctor.evalBimoduleBalanced_carriesCentering M.centeredRight
        (CenteredStructure.regular k C.central.right)⟩
  · let S := CocontinuousModuleFunctor.unitBimoduleFunctor k C.carrier D.carrier M.carrier
    let e : (MonoidalLeftAction.actionRight D.carrier
          (CocontinuousModuleFunctor.idObj k C.carrier M.carrier) ⋙
        ShrinkHoms.functor (CocontinuousModuleFunctor k C.carrier M.carrier M.carrier)) ≅
          S.toFunctor :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
        (Category.comp_id _).trans (((shrinkHoms_hom_ext
          ((shrinkHoms_inverse_map_functor_map _).trans
            (shrinkHoms_inverse_actionHomLeft f _).symm)).trans (Category.id_comp _).symm))
    have : S.toFunctor.IsEquivalence := Functor.isEquivalence_of_iso e
    have := D.isLocallyPresentable
    let S' : BimoduleFunctor k D.carrier D.carrier (M.moduleFunctors M).carrier D.carrier :=
      S.quasiInverse (BimoduleFunctor.isRightExactLinear_inv S)
    have : S'.toFunctor.IsEquivalence := inferInstanceAs S.toFunctor.inv.IsEquivalence
    exact ⟨VC.toBimoduleBalancedFunctor.postcomp S',
      BimoduleBalancedFunctor.isBalancedDeligneKellyProduct_postcomp VC.universal S',
      BimoduleBalancedFunctor.CarriesCentering.postcomp VC.centeredLeft
        (S.quasiInverse_isCentered _
          (CocontinuousModuleFunctor.unitBimoduleFunctor_isCentered M.centeredLeft)),
      BimoduleBalancedFunctor.CarriesCentering.postcomp VC.centeredRight
        (S.quasiInverse_isCentered _
          (CocontinuousModuleFunctor.unitBimoduleFunctor_isCentered M.centeredRight))⟩

end BraidedDualizability
