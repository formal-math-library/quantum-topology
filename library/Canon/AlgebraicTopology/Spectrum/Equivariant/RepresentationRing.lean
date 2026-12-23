import Canon.RepresentationTheory.RepresentationRing
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Instances.ZMod

open Complex

namespace Representation

/-- σ₄, the sign representation of the cyclic group C₄ = `Multiplicative (ZMod 4)` on ℝ: the
element `k` acts by `(-1)^k`, so the generator acts by `-1` and its square acts trivially.
See more: hopkins-lin-shi-xu-10-8, p. 11, prose, item (3).
Catalogue: ht-def-representation-ring. -/
noncomputable def signC4 : Representation ℝ (Multiplicative (ZMod 4)) ℝ where
  toFun k := ((-1 : ℝ) ^ (Multiplicative.toAdd k).val) • 1
  map_one' := by
    simp only [toAdd_one, ZMod.val_zero, pow_zero, one_smul]
  map_mul' a b := by
    have h : ∀ n : ℕ, (-1 : ℝ) ^ (n % 4) = (-1) ^ n := fun n => by
      conv_rhs => rw [← Nat.mod_add_div n 4, pow_add, pow_mul]
      norm_num
    rw [smul_mul_smul_comm, mul_one, toAdd_mul, ZMod.val_add, h, pow_add]

/-- λ, the 2-dimensional real representation of C₄ = `Multiplicative (ZMod 4)` by rotations of
the plane ℂ = ℝ ⊕ ℝi: the element `k` acts by multiplication by `i^k`, so the generator is the
rotation by 90 degrees.
See more: hopkins-lin-shi-xu-10-8, p. 11, prose, item (3).
Catalogue: ht-def-representation-ring. -/
noncomputable def rotationC4 : Representation ℝ (Multiplicative (ZMod 4)) ℂ where
  toFun k := Algebra.lmul ℝ ℂ (I ^ (Multiplicative.toAdd k).val)
  map_one' := by
    simp only [toAdd_one, ZMod.val_zero, pow_zero, map_one]
  map_mul' a b := by
    have h : ∀ n : ℕ, I ^ (n % 4) = I ^ n := fun n => by
      conv_rhs => rw [← Nat.mod_add_div n 4, pow_add, pow_mul, I_pow_four, one_pow, mul_one]
    rw [toAdd_mul, ZMod.val_add, h, pow_add, map_mul]

/-- The action of `k ∈ C₄` in σ₄: multiplication by `(-1)^k`.
See more: hopkins-lin-shi-xu-10-8, p. 11, prose, item (3).
Catalogue: ht-def-representation-ring. -/
@[simp] theorem signC4_apply (k : Multiplicative (ZMod 4)) (x : ℝ) :
    signC4 k x = (-1) ^ (Multiplicative.toAdd k).val * x :=
  rfl

/-- The action of `k ∈ C₄` in λ: multiplication by `i^k` on ℂ.
See more: hopkins-lin-shi-xu-10-8, p. 11, prose, item (3).
Catalogue: ht-def-representation-ring. -/
@[simp] theorem rotationC4_apply (k : Multiplicative (ZMod 4)) (z : ℂ) :
    rotationC4 k z = I ^ (Multiplicative.toAdd k).val * z :=
  rfl

end Representation

namespace FDRep.realRepresentationRing

/-- σ₄ ∈ RO(C₄), the class of the sign representation `Representation.signC4` of the cyclic
group of order 4 (discrete, so the representation is continuous).
See more: hopkins-lin-shi-xu-10-8, p. 11, prose, item (3).
Catalogue: ht-def-representation-ring. -/
noncomputable def sigmaC4 : FDRep.realRepresentationRing (Multiplicative (ZMod 4)) :=
  ofRep Representation.signC4 fun _ => continuous_of_discreteTopology

/-- λ ∈ RO(C₄), the class of the 2-dimensional rotation representation
`Representation.rotationC4` of the cyclic group of order 4 (generator acting by rotation by 90
degrees).
See more: hopkins-lin-shi-xu-10-8, p. 11, prose, item (3).
Catalogue: ht-def-representation-ring. -/
noncomputable def lambdaC4 : FDRep.realRepresentationRing (Multiplicative (ZMod 4)) :=
  ofRep Representation.rotationC4 fun _ => continuous_of_discreteTopology

end FDRep.realRepresentationRing
