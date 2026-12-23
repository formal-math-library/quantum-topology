/-
The Markov property of the traces of the Gaussian operators.
-/
import Canon.Lemmas.BraidRep.GaussRelations
import Canon.Lemmas.BraidRep.GaussTower

/-!
# The Markov property of the Gaussian operators

The Gaussian operator `∑ k, χ (q k²) (u i) ^ k` of the last generator on `n + 2` sites is a
combination of the powers of the operator `u` of that generator, and the trace of an operator on
the first `n + 1` sites times a nontrivial power of `u` vanishes.  So the trace of an operator on
the first `n + 1` sites times the Gaussian operator of the last generator is the trace of the
operator alone, counted on `n + 2` sites.

## Main result

* `BraidRep.trace_addSite_mul_gaussOp_last`: the trace of `addSite X * gaussOp χ q (Fin.last n)`
  is `p` times the trace of `X`.
-/

namespace BraidRep

variable {p : ℕ} {n : ℕ}

/-- The trace of an operator on the first `n + 1` sites times a Gaussian operator of the last
generator: only the term of the power `0` contributes. -/
theorem trace_addSite_mul_gaussOp_last [NeZero p] (χ : AddChar (ZMod p) ℂ) (hχ : χ.IsPrimitive)
    (q : ZMod p) (X : Module.End ℂ ((Fin (n + 1) → ZMod p) → ℂ)) :
    LinearMap.trace ℂ _ (addSite X * gaussOp χ q (Fin.last n : Fin (n + 1 + 1 - 1))) =
      (p : ℂ) * LinearMap.trace ℂ _ X := by
  rw [gaussOp, Finset.mul_sum, map_sum, Finset.sum_eq_single 0]
  · rw [mul_smul_comm, map_smul, shiftClock_zero, mul_one, trace_addSite, zero_pow two_ne_zero,
      mul_zero, AddChar.map_zero_eq_one, one_smul]
  · intro k _ hk
    rw [mul_smul_comm, map_smul, trace_addSite_mul_shiftClock χ hχ X hk, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end BraidRep
