/-
Left adjoints of centred bimodule categories out of cp-rigid central algebras.
-/
import Canon.BraidedDualizability.RigidBrTens.Proofs.LeftAdjoint
import Canon.BraidedDualizability.RigidBrTens.Proofs.DualTensor
import Canon.BraidedDualizability.RigidBrTens.Proofs.ModuleFunctors

/-!
# Adjoints of centred bimodules over cp-rigid algebras

A centred bimodule category with enough compact projectives out of a cp-rigid central algebra has
its module functors into that algebra as a left adjoint, and they have enough compact projectives.

* `BraidedDualizability.exists_left_adjoint_of_isCpRigid`: the left adjoint.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Corollary 5.5, Proposition 5.17 and Theorem 5.16.
-/

open CategoryTheory Limits MonoidalCategory Canon

universe u

namespace BraidedDualizability

attribute [local instance] shrinkHomsLeftAction shrinkHomsRightAction
  shrinkHomsRightActionStruct shrinkHomsLeftActionStruct

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  BimoduleCategory.regular TensorCatBimodule.isBilinearAction
  PresentableLinearCategory.hasColimitsOfSize TensorCatBimodule.preservesColimits_left
  TensorCatBimodule.preservesColimits_right TensorCatBimodule.preservesColimits_right'
  TensorCat.isBilinearAction TensorCat.preservesColimits_actionLeft
  TensorCat.preservesColimits_actionRight TensorCat.preservesColimits_actionRight'

variable {k : Type u} [Field k] {A B : BraidedTensorCat.{u, u, u + 1} k}
  {C D : CentralAlgebra A B}

/-- Over a cp-rigid algebra a centred bimodule with enough compact projectives has a left
adjoint with enough compact projectives: the module functors into the algebra. -/
theorem exists_left_adjoint_of_isCpRigid (M : CenteredBimodule C D)
    (hC : PrTensor.IsCpRigid k C.carrier)
    (hM : PrTensor.HasEnoughCompactProjectives k M.carrier) :
    ∃ N : CenteredBimodule D C, PrTensor.HasEnoughCompactProjectives k N.carrier ∧
      Nonempty (CenteredBimoduleAdjunction N M) := by
  have := M.isLocallyPresentable
  have : IsLocallyPresentable.{u} C.toTensorCat.regularBimodule.carrier := C.isLocallyPresentable
  have : IsLocallyPresentable.{u} C.carrier := C.isLocallyPresentable
  have hMr := M.isCocontinuousLinear_left'
  have hMl := M.isCocontinuousLinear_left
  have hCr : ∀ m, Canon.IsCocontinuousLinear k
      (MonoidalLeftAction.actionRight C.carrier m : C.carrier ⥤ C.carrier) :=
    C.toTensorCat.regularBimodule.isCocontinuousLinear_left'
  have hCl : ∀ c : C.carrier, Canon.IsCocontinuousLinear k
      (MonoidalLeftAction.actionLeft C.carrier c) :=
    C.toTensorCat.regularBimodule.isCocontinuousLinear_left
  have hC' := hC.hasEnoughCompactProjectives
  have := locallySmall_moduleFunctors (C := C.carrier) (k := k) hM C.carrier
  have := locallySmall_moduleFunctors (C := C.carrier) (k := k) hM M.carrier
  have hN : PrTensor.HasEnoughCompactProjectives k
      (ShrinkHoms (CocontinuousModuleFunctor k C.carrier M.carrier C.carrier)) :=
    hasEnoughCompactProjectives_moduleFunctors hC hMr hMl hM hCr hCl hC'
  have hE : PrTensor.HasEnoughCompactProjectives k
      (ShrinkHoms (CocontinuousModuleFunctor k C.carrier M.carrier M.carrier)) :=
    hasEnoughCompactProjectives_moduleFunctors hC hMr hMl hM hMr hMl hM
  have := isLocallyPresentable_moduleFunctors hC hMr hMl hM hCr hCl hC'
  have := isLocallyPresentable_moduleFunctors hC hMr hMl hM hMr hMl hM
  exact ⟨M.dual, hN, exists_adjunction_dual M
    (isBalancedDeligneKellyProduct_tensor hMr hC hMr hMl hM hMl hM)⟩

end BraidedDualizability
