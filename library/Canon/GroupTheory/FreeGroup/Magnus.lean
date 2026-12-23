import Canon.Algebra.FreeAlgebra.Completion
import Canon.GroupTheory.DimensionSubgroup
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.GroupTheory.FreeGroup.Basic

noncomputable section

namespace FreeGroup

variable (R : Type*) [CommRing R] {X : Type*}

def magnusUnit (x : X) : (FreeAlgebra.completion R X)ˣ :=
  have hx : -FreeAlgebra.ι R x ∈ FreeAlgebra.augmentationIdeal R X := by
    simp only [RingHom.mem_ker, map_neg, FreeAlgebra.algebraMapInv, FreeAlgebra.lift_ι_apply,
      Pi.zero_apply, neg_zero]
  have hz (n : ℕ) : Ideal.Quotient.mk (FreeAlgebra.augmentationIdeal R X ^ n)
      ((-FreeAlgebra.ι R x) ^ n) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow hx n)
  { val := ⟨fun n => Ideal.Quotient.mk _ (1 + FreeAlgebra.ι R x),
      (FreeAlgebra.mem_completion R X).2 fun n => Ideal.Quotient.factor_mk _ _⟩
    inv := ⟨fun n => Ideal.Quotient.mk _ (∑ j ∈ Finset.range n, (-FreeAlgebra.ι R x) ^ j),
      (FreeAlgebra.mem_completion R X).2 fun n => by
        rw [Ideal.Quotient.factor_mk, Finset.sum_range_succ, _root_.map_add, hz, add_zero]⟩
    val_inv := Subtype.ext <| funext fun n => by
      simp only [Subalgebra.coe_mul, Subalgebra.coe_one, Pi.mul_apply, Pi.one_apply]
      rw [← _root_.map_mul, ← sub_neg_eq_add, mul_neg_geom_sum, _root_.map_sub, hz, sub_zero,
        _root_.map_one]
    inv_val := Subtype.ext <| funext fun n => by
      simp only [Subalgebra.coe_mul, Subalgebra.coe_one, Pi.mul_apply, Pi.one_apply]
      rw [← _root_.map_mul, ← sub_neg_eq_add, geom_sum_mul_neg, _root_.map_sub, hz, sub_zero,
        _root_.map_one] }

def magnusExpansion (X : Type*) : FreeGroup X →* (FreeAlgebra.completion R X)ˣ :=
  FreeGroup.lift (magnusUnit R)

end FreeGroup

end
