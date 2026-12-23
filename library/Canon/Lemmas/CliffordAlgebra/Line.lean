import Mathlib.LinearAlgebra.CliffordAlgebra.Basic

/-!
# The Clifford algebra of a line

## Main results

* `CliffordAlgebra.eq_zero_of_anticommute`: it is commutative, so that no element but zero
  anticommutes with a vector of the line.
-/

namespace CliffordAlgebra

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {Q : QuadraticForm K M} {m : M}

theorem commute_ι_of_span (hm : ∀ s, ∃ t : K, t • m = s) (x : CliffordAlgebra Q) :
    Commute (ι Q m) x := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => exact (Algebra.commutes r _).symm
  | ι s =>
    obtain ⟨t, rfl⟩ := hm s
    exact (map_smul (ι Q) t m).symm ▸ (Commute.refl _).smul_right t
  | mul x y hx hy => exact hx.mul_right hy
  | add x y hx hy => exact hx.add_right hy

/-- In the Clifford algebra of a line only zero anticommutes with a vector that is not isotropic. -/
theorem eq_zero_of_anticommute [NeZero (2 : K)] (hm : ∀ s, ∃ t : K, t • m = s) (hQ : Q m ≠ 0)
    {x : CliffordAlgebra Q} (hx : ι Q m * x = -(x * ι Q m)) : x = 0 := by
  rw [← (commute_ι_of_span hm x).eq, eq_neg_iff_add_eq_zero, ← two_smul K,
    smul_eq_zero_iff_right two_ne_zero] at hx
  have h : Q m • x = 0 := by
    rw [Algebra.smul_def, ← ι_sq_scalar, mul_assoc, hx, mul_zero]
  exact (smul_eq_zero_iff_right hQ).1 h

end CliffordAlgebra
