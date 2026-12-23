/-
Finite nets are closed under tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorFinite
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorMuIndex

/-!
# Finite conformal nets are closed under tensor products

Tensor products of irreducible nets keep the μ-index finite, so the tensor product of two finite
conformal nets is finite, and it is the net of a finite conformal net.

## Main results

* `FieldTheoryResults.ConformalNets.isFinite_tensorProduct`: the tensor product is finite.
* `FieldTheoryResults.ConformalNets.exists_finiteNet_tensor`: two finite nets have a finite tensor product.
-/

open VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- **A tensor product of finite conformal nets is finite.** -/
theorem isFinite_tensorProduct {A B T : Net} (τ : Net.TensorProduct A B T) (hA : A.IsConformal)
    (hA' : A.IsFinite) (hB : B.IsConformal) (hB' : B.IsFinite) : T.IsFinite :=
  isFinite_of_tensorProduct
    (fun σ hc hc' _ _ hi hi' => σ.muIndex_ne_top hc hc' hi hi') τ hA hA' hB hB'

/-- Two finite conformal nets have a tensor product that is a finite conformal net. -/
theorem exists_finiteNet_tensor (a b : FiniteNet) :
    ∃ c : FiniteNet, Nonempty (Net.TensorProduct a.net b.net c.net) :=
  exists_finiteNet_tensorProduct
    (fun σ hc hc' _ _ hi hi' => σ.muIndex_ne_top hc hc' hi hi') a b

end FieldTheoryResults.ConformalNets
