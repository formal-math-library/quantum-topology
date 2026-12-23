/-
A finite-dimensional Hopf algebra as a Hopf object of the category of finite-dimensional vector
spaces.
-/
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Hopf_
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The Hopf object of a finite-dimensional Hopf algebra

A Hopf algebra `A` over a field `k` which is finite-dimensional as a vector space is a Hopf
object of the symmetric monoidal category `FGModuleCat k` of finite-dimensional vector spaces:
the object is the vector space `A`, and the product, unit, coproduct, counit and antipode of the
Hopf object are those of `A`, read as linear maps between tensor powers of `A`.

## Main definitions

* `Hopf.fgObject k A`: the Hopf object of `FGModuleCat k` given by `A`, in Mathlib's bundled
  form `CategoryTheory.Hopf`.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj TensorProduct

universe u

namespace Hopf

variable (k : Type u) [Field k] (A : Type u) [Ring A] [HopfAlgebra k A] [Module.Finite k A]

/-- The finite-dimensional Hopf algebra `A` over the field `k` as a *Hopf object* of the
category `FGModuleCat k` of finite-dimensional vector spaces over `k`. Its object is the vector
space `A`; its unit is the linear map `k → A` of the algebra, its product the linear map
`A ⊗ A → A` of the multiplication, and its coproduct, counit and antipode are those of the Hopf
algebra.

See more: kuperberg-noninvolutory-hopf p.17 -/
noncomputable def fgObject : CategoryTheory.Hopf (FGModuleCat.{u} k) where
  X := FGModuleCat.of k A
  hopf :=
    { one := FGModuleCat.ofHom (Algebra.linearMap k A)
      mul := FGModuleCat.ofHom (LinearMap.mul' k A)
      one_mul := by
        ext : 1
        refine TensorProduct.ext' fun a b => ?_
        exact (Algebra.smul_def a b).symm
      mul_one := by
        ext : 1
        refine TensorProduct.ext' fun a b => ?_
        exact ((Algebra.commutes b a).symm.trans (Algebra.smul_def b a).symm)
      mul_assoc := by
        ext : 1
        refine TensorProduct.ext_threefold fun a b c => ?_
        exact mul_assoc a b c
      counit := FGModuleCat.ofHom Coalgebra.counit
      comul := FGModuleCat.ofHom Coalgebra.comul
      counit_comul := by
        ext : 1
        exact Coalgebra.rTensor_counit_comp_comul
      comul_counit := by
        ext : 1
        exact Coalgebra.lTensor_counit_comp_comul
      comul_assoc := by
        ext : 1
        exact Coalgebra.coassoc.symm
      mul_comul := by
        ext : 1
        refine TensorProduct.ext' fun a b => ?_
        change Coalgebra.comul (a * b) = TensorProduct.map (LinearMap.mul' k A) (LinearMap.mul' k A)
          ((tensorμ (ModuleCat.of k A) (ModuleCat.of k A) (ModuleCat.of k A)
            (ModuleCat.of k A)).hom (Coalgebra.comul a ⊗ₜ Coalgebra.comul b))
        rw [ModuleCat.MonoidalCategory.tensorμ_eq_tensorTensorTensorComm]
        exact (Bialgebra.comul_mul a b).trans
          (LinearMap.congr_fun (LinearMap.mul'_tensor (R := k) (A := A) (B := A))
            (Coalgebra.comul a ⊗ₜ Coalgebra.comul b))
      one_comul := by
        ext : 1
        refine LinearMap.ext_ring ?_
        change Coalgebra.comul (algebraMap k A 1) = algebraMap k A 1 ⊗ₜ algebraMap k A 1
        simp [Algebra.TensorProduct.one_def]
      mul_counit := by
        ext : 1
        refine TensorProduct.ext' fun a b => ?_
        change Coalgebra.counit (a * b) = Coalgebra.counit (R := k) a * Coalgebra.counit b
        exact Bialgebra.counit_mul a b
      one_counit := by
        ext : 1
        refine LinearMap.ext_ring ?_
        change Coalgebra.counit (algebraMap k A 1) = (1 : k)
        simp
      antipode := FGModuleCat.ofHom (HopfAlgebra.antipode k)
      antipode_left := by
        ext : 1
        exact HopfAlgebra.mul_antipode_rTensor_comul
      antipode_right := by
        ext : 1
        exact HopfAlgebra.mul_antipode_lTensor_comul }

end Hopf
