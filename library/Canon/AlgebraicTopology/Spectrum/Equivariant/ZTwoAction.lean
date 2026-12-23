import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic

/-!
# The real sign representation of `ℤ/2`

The group `ℤ/2` is `Multiplicative (ZMod 2)`; its generator acts by `-1`.

## Main definitions

* `Representation.sign V`: the sign action of `ℤ/2` on a real vector space `V`.
* `Representation.sigma`: the sign representation `σ` on the real line.
-/

noncomputable section

namespace Representation

/-- The action of `ℤ/2` on a real vector space `V` through the sign: the class of `k` is the
multiplication by `(-1) ^ k`. For a line this is the sign representation.

See more: freed-hopkins-reflection-positivity-invertible-phases p.46
See more: webb-finite-group-rep-theory p.9
Convention: `ℤ/2` is `Multiplicative (ZMod 2)`; the space may be of any dimension, where this is a sum of copies of the sign representation. -/
def sign (V : Type*) [AddCommGroup V] [Module ℝ V] :
    Representation ℝ (Multiplicative (ZMod 2)) V :=
  (DistribMulAction.toModuleEnd ℝ V).comp
    { toFun := fun g => (-1 : ℝ) ^ (Multiplicative.toAdd g).val
      map_one' := by simp only [toAdd_one, ZMod.val_zero, pow_zero]
      map_mul' := fun g h => by
        rw [toAdd_mul, ZMod.val_add, ← pow_add, ← neg_one_pow_eq_pow_mod_two] }

/-- The real sign representation `σ` of `ℤ/2` on the line `ℝ`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.46
See more: webb-finite-group-rep-theory p.9 -/
def sigma : Representation ℝ (Multiplicative (ZMod 2)) ℝ :=
  sign ℝ

end Representation
