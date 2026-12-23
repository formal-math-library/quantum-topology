/-
Hopf algebras as Hopf objects among modules.
-/
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Hopf_
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# Hopf algebras as Hopf objects among modules

* `CategoryTheory.moduleHopf R H`: a Hopf algebra `H` over a commutative ring `R`, as a Hopf object
  in the category of `R`-modules.
-/

universe u

namespace CategoryTheory

open MonoidalCategory
open scoped TensorProduct

variable (R : Type u) [CommRing R] (H : Type u) [Ring H] [HopfAlgebra R H]

/-- A Hopf algebra as a Hopf object in the category of modules. -/
@[reducible]
noncomputable def moduleHopf : HopfObj (ModuleCat.of R H) where
  one := ModuleCat.ofHom (Algebra.linearMap R H)
  mul := ModuleCat.ofHom (LinearMap.mul' R H)
  counit := ModuleCat.ofHom Coalgebra.counit
  comul := ModuleCat.ofHom Coalgebra.comul
  antipode := ModuleCat.ofHom (HopfAlgebra.antipode R)
  one_mul := by
    apply ModuleCat.MonoidalCategory.tensor_ext; intro m n
    change algebraMap R H m * n = m • n
    exact (Algebra.smul_def m n).symm
  mul_one := by
    apply ModuleCat.MonoidalCategory.tensor_ext; intro n m
    change n * algebraMap R H m = m • n
    exact (Algebra.commutes m n).symm.trans (Algebra.smul_def m n).symm
  mul_assoc := by
    apply ModuleCat.MonoidalCategory.tensor_ext₃'; intro a b c
    change (a * b) * c = a * (b * c)
    exact mul_assoc a b c
  counit_comul := ModuleCat.hom_ext Coalgebra.rTensor_counit_comp_comul
  comul_counit := ModuleCat.hom_ext Coalgebra.lTensor_counit_comp_comul
  comul_assoc := ModuleCat.hom_ext Coalgebra.coassoc.symm
  mul_comul := by
    apply ModuleCat.MonoidalCategory.tensor_ext; intro a b
    let f : (H ⊗[R] H) ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] H :=
      (TensorProduct.map (LinearMap.mul' R H) (LinearMap.mul' R H)).comp
        (ModuleCat.Hom.hom (tensorμ (ModuleCat.of R H) (ModuleCat.of R H) (ModuleCat.of R H)
          (ModuleCat.of R H)))
    have hf : f = LinearMap.mul' R (H ⊗[R] H) := by
      refine TensorProduct.ext_fourfold' fun p q r s => ?_
      rw [LinearMap.mul'_apply, Algebra.TensorProduct.tmul_mul_tmul]
      simp only [f, tensorμ, ModuleCat.hom_comp, LinearMap.comp_apply]
      rfl
    change Coalgebra.comul (R := R) (a * b) =
      f (Coalgebra.comul (R := R) a ⊗ₜ[R] Coalgebra.comul (R := R) b)
    rw [hf, Bialgebra.comul_mul, LinearMap.mul'_apply]
  one_comul := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change Coalgebra.comul (R := R) (algebraMap R H 1) = algebraMap R H 1 ⊗ₜ[R] algebraMap R H 1
    rw [map_one, Bialgebra.comul_one]
    rfl
  mul_counit := by
    apply ModuleCat.MonoidalCategory.tensor_ext; intro a b
    exact (Bialgebra.counit_mul a b).trans (smul_eq_mul _ _).symm
  one_counit := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change Coalgebra.counit (R := R) (algebraMap R H 1) = (1 : R)
    rw [map_one, Bialgebra.counit_one]
  antipode_left := ModuleCat.hom_ext HopfAlgebra.mul_antipode_rTensor_comul
  antipode_right := ModuleCat.hom_ext HopfAlgebra.mul_antipode_lTensor_comul

end CategoryTheory
