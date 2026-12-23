/-
The dual of a centred bimodule category as a left adjoint.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.DualBimodule.Adjunction

/-!
# The dual of a centred bimodule is a left adjoint

The module functors from a centred bimodule `M` into its source algebra are a left adjoint of `M`
as soon as they and the endofunctors of `M` form locally presentable categories with small spaces
of morphisms and the pure tensors exhibit the endofunctors as the balanced product of the dual
with `M`. Neither semisimplicity nor a hypothesis on the field is used.

* `BraidedDualizability.dualComposition`: the composite of the dual of `M` with a bimodule `L` is
  the bimodule of module functors from `M` to `L`.
* `BraidedDualizability.exists_adjunction_dual`: the dual is a left adjoint.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Corollary 5.5 and Lemma 5.19.
-/

open CategoryTheory Limits MonoidalCategory Canon

universe w

namespace BraidedDualizability

attribute [local instance] shrinkHomsLeftAction shrinkHomsRightAction
  shrinkHomsRightActionStruct shrinkHomsLeftActionStruct

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  BimoduleCategory.regular TensorCatBimodule.isBilinearAction
  PresentableLinearCategory.hasColimitsOfSize TensorCatBimodule.preservesColimits_left
  TensorCatBimodule.preservesColimits_right TensorCatBimodule.preservesColimits_right'
  TensorCat.isBilinearAction TensorCat.preservesColimits_actionLeft
  TensorCat.preservesColimits_actionRight TensorCat.preservesColimits_actionRight'

variable {k : Type w} [Field k] {A B : BraidedTensorCat.{w, w, w + 1} k}
  {C D E : CentralAlgebra A B}

/-- When the pure tensors exhibit the module functors from `M` to `L` as the balanced product of
the dual of `M` with `L`, the composite of the dual with `L` is the centred bimodule of these
module functors. -/
noncomputable def dualComposition (M : CenteredBimodule C D) (L : CenteredBimodule C E)
    [LocallySmall.{w} (CocontinuousModuleFunctor k C.carrier M.carrier C.carrier)]
    [LocallySmall.{w} (CocontinuousModuleFunctor k C.carrier M.carrier L.carrier)]
    [IsLocallyPresentable.{w}
      (ShrinkHoms (CocontinuousModuleFunctor k C.carrier M.carrier C.carrier))]
    [IsLocallyPresentable.{w}
      (ShrinkHoms (CocontinuousModuleFunctor k C.carrier M.carrier L.carrier))]
    (hU : (CocontinuousModuleFunctor.tensorBalanced (M := M.carrier) L.isCocontinuousLinear_left'
      L.isCocontinuousLinear_left).IsBalancedDeligneKellyProduct) :
    VerticalComposition M.dual L (M.moduleFunctors L) where
  toBimoduleBalancedFunctor := CocontinuousModuleFunctor.tensorBimoduleBalanced
    L.isCocontinuousLinear_left' L.isCocontinuousLinear_left
  universal := hU
  centeredLeft := CocontinuousModuleFunctor.tensorBimoduleBalanced_carriesCentering
    L.isCocontinuousLinear_left' L.isCocontinuousLinear_left M.centeredLeft L.centeredLeft
  centeredRight := CocontinuousModuleFunctor.tensorBimoduleBalanced_carriesCentering
    L.isCocontinuousLinear_left' L.isCocontinuousLinear_left M.centeredRight L.centeredRight

/-- The dual of a centred bimodule is a left adjoint of it when the pure tensors exhibit its
endofunctors as the balanced product of the dual with it: the unit is the right action and the
counit extends evaluation. -/
theorem exists_adjunction_dual (M : CenteredBimodule C D)
    [LocallySmall.{w} (CocontinuousModuleFunctor k C.carrier M.carrier C.carrier)]
    [LocallySmall.{w} (CocontinuousModuleFunctor k C.carrier M.carrier M.carrier)]
    [IsLocallyPresentable.{w}
      (ShrinkHoms (CocontinuousModuleFunctor k C.carrier M.carrier C.carrier))]
    [IsLocallyPresentable.{w}
      (ShrinkHoms (CocontinuousModuleFunctor k C.carrier M.carrier M.carrier))]
    (hU : (CocontinuousModuleFunctor.tensorBalanced (M := M.carrier) M.isCocontinuousLinear_left'
      M.isCocontinuousLinear_left).IsBalancedDeligneKellyProduct) :
    Nonempty (CenteredBimoduleAdjunction M.dual M) := by
  obtain ⟨Q, V, hV, hl, hr⟩ := CenteredBimodule.exists_isComposite M M.dual
  let W : VerticalComposition M M.dual Q := ⟨V, hV, hl, hr⟩
  obtain ⟨ε, X, hX⟩ := W.exists_dualCounit
  let U := dualComposition M M hU
  exact ⟨
    { unitTarget := M.endomorphisms
      counitSource := Q
      unitBalanced := U.toBimoduleBalancedFunctor
      unitBalanced_universal := U.universal
      unitBalanced_left := U.centeredLeft
      unitBalanced_right := U.centeredRight
      counitBalanced := V
      counitBalanced_universal := hV
      counitBalanced_left := hl
      counitBalanced_right := hr
      unit := M.toEndomorphisms
      counit := ε
      left_triangle := hX ▸ W.exists_leftZigzag U rfl X
      right_triangle := hX ▸ W.exists_rightZigzag U rfl X }⟩

end BraidedDualizability
