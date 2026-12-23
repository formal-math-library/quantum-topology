import Canon.Lemmas.ComplementaryLemmas.CotangentVector.Value
import Mathlib.RingTheory.Ideal.Cotangent

/-!
# Cotangent vectors and functions that vanish to second order

If the differential of a function vanishes at a rational point, the function is constant up to
functions that vanish there to second order.

## Main results

* `ComplementaryLemmas.RationalPoint.sub_value_mem_sq`.
-/

universe u

open CategoryTheory IsLocalRing AlgebraicGeometry

noncomputable section

namespace ComplementaryLemmas

variable {k : Type u} [Field k] {Y : Over (Spec (.of k))}

attribute [local instance] stalkAlgebra

namespace RationalPoint

/-- Subtracting its value takes a germ into the maximal ideal. -/
theorem sub_value_mem (y : RationalPoint Y) (g : Y.left.presheaf.stalk y.image) :
    g - algebraMap k _ (y.germValue g) ∈ maximalIdeal (Y.left.presheaf.stalk y.image) := by
  rw [mem_maximalIdeal, mem_nonunits_iff, ← y.germValue_ne_zero_iff, not_not, map_sub,
    germValue_algebraMap, sub_self]

/-- The derivation that takes a germ of functions to its linear part at a rational point. -/
def linearPart (y : RationalPoint Y) : Derivation k (Y.left.presheaf.stalk y.image)
    (maximalIdeal (Y.left.presheaf.stalk y.image)).Cotangent :=
  .mk'
    { toFun := fun g => Ideal.toCotangent _ ⟨_, y.sub_value_mem g⟩
      map_add' := fun g h => by
        rw [← map_add]
        exact congrArg _ (Subtype.ext (by simp only [map_add, AddMemClass.mk_add_mk]; ring))
      map_smul' := fun c g => by
        refine Eq.trans (congrArg _ (Subtype.ext ?_))
          (LinearMap.map_smul_of_tower (Ideal.toCotangent _) c ⟨_, y.sub_value_mem g⟩)
        change c • g - algebraMap k _ (y.germValue (c • g)) =
          c • (g - algebraMap k _ (y.germValue g))
        simp only [Algebra.smul_def, map_mul, germValue_algebraMap]
        ring }
    fun g h => by
      change Ideal.toCotangent _ _ = g • Ideal.toCotangent _ _ + h • Ideal.toCotangent _ _
      rw [← map_smul, ← map_smul, ← map_add, Ideal.toCotangent_eq, pow_two]
      convert neg_mem (Ideal.mul_mem_mul (y.sub_value_mem g) (y.sub_value_mem h)) using 1
      simp only [map_mul, SetLike.mk_smul_mk, AddMemClass.mk_add_mk, smul_eq_mul]
      ring

/-- A germ whose differential at `y` is zero is constant up to second order. -/
theorem sub_value_mem_sq (y : RationalPoint Y) {g : Y.left.presheaf.stalk y.image}
    (h : (Submodule.Quotient.mk (KaehlerDifferential.D k _ g) : CotangentSpace y) = 0) :
    g - algebraMap k _ (y.germValue g) ∈ maximalIdeal (Y.left.presheaf.stalk y.image) ^ 2 := by
  have h₁ : y.linearPart.liftKaehlerDifferential (KaehlerDifferential.D k _ g) = 0 := by
    refine Submodule.smul_induction_on ((Submodule.Quotient.mk_eq_zero _).1 h) (fun r hr m _ => ?_)
      fun a b ha hb => ?_
    · rw [map_smul]
      exact Ideal.Cotangent.smul_eq_zero_of_mem hr _
    · rw [map_add, ha, hb, add_zero]
  rw [Derivation.liftKaehlerDifferential_comp_D] at h₁
  exact (Ideal.toCotangent_eq_zero _ _).1 h₁

end RationalPoint

end ComplementaryLemmas
