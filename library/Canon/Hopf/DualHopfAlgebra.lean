/-
The dual of a finite free algebra, bialgebra or Hopf algebra as a coalgebra, bialgebra or Hopf
algebra: the instances.
-/
import Canon.Lemmas.Hopf.Dual

/-!
# The dual Hopf algebra

Let `H` be finite and free as a module over a commutative (semi)ring `R`, and let
`Hopf.Dual R H` be its linear dual with the convolution product.

* If `H` is an algebra, `Hopf.Dual R H` is a coalgebra, with coproduct `Hopf.Dual.comul` and
  counit `Hopf.Dual.counit`.
* If `H` is a bialgebra, so is `Hopf.Dual R H`.
* If `H` is a Hopf algebra, so is `Hopf.Dual R H`, with antipode `Hopf.Dual.antipode`.

The laws are those of `Canon.Lemmas.Hopf.Dual`.
-/

namespace Hopf.Dual

variable (R H : Type*) [CommSemiring R] [Semiring H]

noncomputable instance instCoalgebra [Algebra R H] [Module.Free R H] [Module.Finite R H] :
    Coalgebra R (Dual R H) where
  comul := comul R H
  counit := counit R H
  coassoc := comul_coassoc R H
  rTensor_counit_comp_comul := rTensor_counit_comp_comul R H
  lTensor_counit_comp_comul := lTensor_counit_comp_comul R H

noncomputable instance instBialgebra [Bialgebra R H] [Module.Free R H] [Module.Finite R H] :
    Bialgebra R (Dual R H) :=
  Bialgebra.mk' R (Dual R H) (counit_one R H) (counit_mul R H _ _) (comul_one R H)
    (comul_mul R H _ _)

noncomputable instance instHopfAlgebra [HopfAlgebra R H] [Module.Free R H] [Module.Finite R H] :
    HopfAlgebra R (Dual R H) where
  antipode := antipode R H
  mul_antipode_rTensor_comul := mul_antipode_rTensor_comul R H
  mul_antipode_lTensor_comul := mul_antipode_lTensor_comul R H

end Hopf.Dual
