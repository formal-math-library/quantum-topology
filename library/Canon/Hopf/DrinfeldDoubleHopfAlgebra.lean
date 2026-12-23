/-
The Drinfeld double of a finite-dimensional Hopf algebra as a Hopf algebra, and its R-matrix.
-/
import Canon.Lemmas.Hopf.DrinfeldDouble
import Mathlib.Algebra.Category.HopfAlgCat.Basic

/-!
# The Drinfeld double as a Hopf algebra

Let `H` be a finite-dimensional Hopf algebra over a field `k`. The product
`Hopf.DrinfeldDouble.mul`, the coproduct `Hopf.DrinfeldDouble.comul`, the counit
`Hopf.DrinfeldDouble.counit` and the antipode `Hopf.DrinfeldDouble.antipode` make the module
`H* ⊗ H` a Hopf algebra, the Drinfeld double of `H`. The laws are proved in
`Canon.Lemmas.Hopf.DrinfeldDouble`.

## Main definitions

* `Hopf.DrinfeldDouble.instCoalgebra`, `Hopf.DrinfeldDouble.instBialgebra`,
  `Hopf.DrinfeldDouble.instHopfAlgebra`: the coalgebra, bialgebra and Hopf algebra structures
  on the underlying module.
* `Hopf.DrinfeldDouble k H`: the Drinfeld double `D(H)`, a Hopf algebra over `k`.
* `Hopf.DrinfeldDouble.rMatrix k H`: the canonical R-matrix `∑ (1 ⊗ eᵢ) ⊗ (eⁱ ⊗ 1)` of `D(H)`,
  for a basis `eᵢ` of `H` with dual basis `eⁱ`.
-/

open TensorProduct

namespace Hopf

namespace DrinfeldDouble

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

noncomputable instance instCoalgebra : Coalgebra k (Carrier k H) where
  comul := comul k H
  counit := counit k H
  coassoc := comul_coassoc k H
  rTensor_counit_comp_comul := rTensor_counit_comp_comul k H
  lTensor_counit_comp_comul := lTensor_counit_comp_comul k H

noncomputable instance instBialgebra : Bialgebra k (Carrier k H) :=
  Bialgebra.mk' k (Carrier k H) (counit_one k H) (counit_mul k H _ _) (comul_one k H)
    (comul_mul k H _ _)

noncomputable instance instHopfAlgebra : HopfAlgebra k (Carrier k H) where
  antipode := antipode k H
  mul_antipode_rTensor_comul := mul_antipode_rTensor_comul k H
  mul_antipode_lTensor_comul := mul_antipode_lTensor_comul k H

theorem comul_def : Coalgebra.comul (R := k) (A := Carrier k H) = comul k H :=
  rfl

theorem counit_def : Coalgebra.counit (R := k) (A := Carrier k H) = counit k H :=
  rfl

theorem antipode_def : HopfAlgebra.antipode k (A := Carrier k H) = antipode k H :=
  rfl

end DrinfeldDouble

/-- The Drinfeld double (quantum double) `D(H)` of a finite-dimensional Hopf algebra `H` over a
field `k`: the Hopf algebra on `H* ⊗ H`, for the dual `H* = Hopf.Dual k H`, in which `f ⊗ h` is
the product of the form `f` and the element `h`, forms and elements multiply among themselves
as in `H*` and in `H`, and `h f = ∑ ⟨f₁, h₁⟩ ⟨f₃, S⁻¹ h₃⟩ f₂ h₂`. Its product is
`Hopf.DrinfeldDouble.mul`, with unit `1 ⊗ 1`; its coproduct, counit and antipode are
`Hopf.DrinfeldDouble.comul`, `Hopf.DrinfeldDouble.counit` and `Hopf.DrinfeldDouble.antipode`,
those of `H` and of the dual with the opposite coproduct.

See more: egno-tensor-categories p.182
Convention: elements are written in the order `f h`, form before element, on `H* ⊗ H`; the source writes them in the order `h f`, on `H ⊗ H*`, and presents the same algebra by generators and relations. -/
noncomputable abbrev DrinfeldDouble (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] : HopfAlgCat k :=
  HopfAlgCat.of k (DrinfeldDouble.Carrier k H)

namespace DrinfeldDouble

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The canonical R-matrix of the Drinfeld double: `R = ∑ (1 ⊗ eᵢ) ⊗ (eⁱ ⊗ 1)` for any basis
`eᵢ` of `H` with dual basis `eⁱ`. It is the image of the canonical element of `H ⊗ H*`, the
tensor that corresponds to the identity map of `H` under `H* ⊗ H ≃ End H`, under the two
inclusions of `H` and of the dual.

See more: egno-tensor-categories p.216
See more: egno-tensor-categories p.181 -/
noncomputable def rMatrix : DrinfeldDouble k H ⊗[k] DrinfeldDouble k H :=
  TensorProduct.map (inr k H) (inl k H ∘ₗ (Dual.linearEquiv k H).symm.toLinearMap)
    (TensorProduct.comm k (Module.Dual k H) H ((dualTensorHomEquiv k H H).symm LinearMap.id))

end DrinfeldDouble

end Hopf
