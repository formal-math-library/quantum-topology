import Canon.Agreement.Hopf.FirstFormula
import Canon.Hopf.Representation
import Canon.Lemmas.Hopf.Sweedler
import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic.FinCases

/-!
# Tests for the invariants of a representation and for the cyclic shift

* Everything is invariant in the trivial representation. In the regular representation of Sweedler's
  algebra `x + gx` is invariant, while `1 + g` is fixed by `g` alone.
* The cyclic shift of three factors is `a ⊗ b ⊗ c ↦ b ⊗ c ⊗ a`, and not its inverse.
-/

namespace RefAgreement.Hopf

open scoped TensorProduct
open _root_.Hopf.Sweedler

/-- In the trivial representation every vector is invariant. -/
theorem invariants_trivialRep {R A : Type} [CommSemiring R] [Semiring A] [Bialgebra R A] :
    invariants (_root_.Hopf.trivialRep R A) = ⊤ :=
  eq_top_iff.2 fun x _ h => by simp [_root_.Hopf.trivialRep]

/-- In the regular representation of Sweedler's algebra `x + gx` is invariant. The vector `1 + g` is
fixed by the group-like element `g`, but it is not invariant. -/
theorem invariants_sweedler :
    x + gx ∈ invariants (Algebra.lmul ℚ (_root_.Hopf.Sweedler ℚ)) ∧
      g * (1 + g) = (1 + g : _root_.Hopf.Sweedler ℚ) ∧
      1 + g ∉ invariants (Algebra.lmul ℚ (_root_.Hopf.Sweedler ℚ)) := by
  refine ⟨fun a => ?_, ?_, fun h => ?_⟩
  · ext <;> simp [add_comm]
  · ext <;> simp [add_comm]
  · simpa using congrArg coeffX (h x)

/-- The cyclic shift moves the first of three factors to the last place. -/
theorem cyclicShift_three {R V : Type} [CommSemiring R] [AddCommMonoid V] [Module R V] (a b c : V) :
    cyclicShift R V 3 (PiTensorProduct.tprod R ![a, b, c]) =
      PiTensorProduct.tprod R ![b, c, a] := by
  rw [cyclicShift, LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod]
  congr 1
  funext j
  fin_cases j <;> rfl

/-- The cyclic shift does not move the last of three factors to the first place. -/
theorem cyclicShift_three_ne :
    cyclicShift ℚ (Fin 3 → ℚ) 3
        (PiTensorProduct.tprod ℚ ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1]) ≠
      PiTensorProduct.tprod ℚ ![Pi.single 2 1, Pi.single 0 1, Pi.single 1 1] := by
  rw [cyclicShift_three]
  intro h
  have h₁ := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℚ (Fin 3) ℚ).compLinearMap
    fun i : Fin 3 => LinearMap.proj (i + 1))) h
  simp [Fin.prod_univ_three] at h₁

end RefAgreement.Hopf
