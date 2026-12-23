/-
The iterated comultiplication followed by twists on the legs and multiplication.
-/
import Canon.Lemmas.Agreement.Hopf.IterComulProd
import Canon.Lemmas.Hopf.Sweedler

/-!
# Twisted products of the iterated comultiplication

The map `m_n ∘ (I ⊗ S⁻² ⊗ ⋯ ⊗ S^(-2n+2)) ∘ Δ_n` that defines the exponent of Etingof and Gelaki.

## Main results

* `RefAgreement.lift_map_iterComul_sweedler_two`: in Sweedler's algebra, where `S² = S⁻²`, the
  twisted product at `n = 2` sends `x` to `x g - x`, which is not `0 = ε x • 1`.
-/

open Coalgebra HopfAlgebra

namespace RefAgreement

open Hopf.Sweedler in
/-- The twisted product at `n = 2` of the skew-primitive generator of Sweedler's algebra is
`x g - x`, and is not zero. -/
theorem lift_map_iterComul_sweedler_two :
    PiTensorProduct.lift (MultilinearMap.mkPiAlgebraFin ℚ 2 (Hopf.Sweedler ℚ))
        (PiTensorProduct.map ![LinearMap.id, antipode ℚ ∘ₗ antipode ℚ]
          (iterComul ℚ (Hopf.Sweedler ℚ) 2 x)) = x * g - x ∧
      (x * g - x : Hopf.Sweedler ℚ) ≠ 0 := by
  refine ⟨?_, fun h => by simpa using congrArg Hopf.Sweedler.coeffX h⟩
  rw [lift_mkPiAlgebraFin_map_iterComul]
  ext <;> simp [LinearMap.convMul_apply, List.ofFn_succ]

end RefAgreement
