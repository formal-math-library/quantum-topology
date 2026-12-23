/-
The transfer matrices outside the domain of the source are zero.
-/
import Canon.QuantumGroup.QuantumAffineTransferMatrix

/-!
# Transfer matrices outside the domain of the source

The source takes a transfer matrix of a module that is the sum of its weight spaces, for `q` no root
of unity.  For other modules and other `q` the definition gives zero.

## Main results

* `Checks.QuantumAffine.transferMatrix_coeff_eq_zero_of_iSup_ne_top`: a module that is not the sum
  of its weight spaces has the transfer matrix zero.
* `Checks.QuantumAffine.transferMatrix_coeff_eq_zero_of_isOfFinOrder`: so does every module when `q`
  is a root of unity.
-/

open QuantumGroup QuantumGroup.QuantumAffine

open scoped ModuleCat

namespace Checks.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ} {h : ℂ}
  (hh : Complex.exp h = q) (V : ModuleCat.{0} (borel C q)) (m : ℕ) (y : I → ℤ)

/-- **A module that is not the sum of its weight spaces has the transfer matrix zero.** -/
theorem transferMatrix_coeff_eq_zero_of_iSup_ne_top (hV : (⨆ ω, Borel.weightSpace C q V ω) ≠ ⊤) :
    (transferMatrix C q hh V).coeff m y = 0 := by
  have h0 : weightTrace C q V y = 0 := LinearMap.ext fun x => by
    have hp : componentProjection (Borel.weightSpace C q V) (Borel.weightCharacter C q y) = 0 :=
      dif_neg fun hc => hV ((iSup_split_single _ _).trans (codisjoint_iff.1 hc.codisjoint))
    simp [weightTrace, hp]
  refine Subtype.ext (funext fun W => ?_)
  change transferCoefficient C q hh V W m y = 0
  have h1 : TensorProduct.lift ((LinearMap.lsmul ℂ (Module.End ℂ W)).compl₁₂ (weightTrace C q V y)
      W.loopEnd.toLinearMap) = 0 := TensorProduct.ext' fun x z => by simp [h0]
  rw [transferCoefficient, twistedTrace, h1, LinearMap.zero_apply, zero_mul]

/-- At a root of unity no projection to a weight space of a module of type 1 is defined. -/
theorem cartanFactor_eq_zero {i : I} (hi : IsOfFinOrder (qPow C q i)) (W : TypeOneModule C q) :
    cartanFactor C q h y W = 0 := by
  obtain ⟨n, hn, hi⟩ := hi.exists_pow_eq_one
  refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
  rw [componentProjection]
  split_ifs with hx
  · have hle : weightSpace C q W x ≤ ⨆ j ≠ x, weightSpace C q W j := by
      refine le_iSup₂_of_le (x + Pi.single i (n : ℤ)) (by simp [hn.ne']) fun w hw j => ?_
      rw [hw j]
      obtain rfl | h := eq_or_ne j i
      · simp [zpow_add, hi]
      · simp [h]
    have := Submodule.subsingleton_iff_eq_bot.2 (disjoint_self.1 (hx.disjoint.mono_right hle))
    exact LinearMap.ext fun u => by simp [Subsingleton.elim (Submodule.projectionOnto _ _ hx u) 0]
  · simp

/-- **At a root of unity every transfer matrix is zero.** -/
theorem transferMatrix_coeff_eq_zero_of_isOfFinOrder (hq : IsOfFinOrder q) :
    (transferMatrix C q hh V).coeff m y = 0 := by
  refine Subtype.ext (funext fun W => ?_)
  change transferCoefficient C q hh V W m y = 0
  rw [transferCoefficient, twistedTrace]
  obtain hI | ⟨⟨i⟩⟩ := isEmpty_or_nonempty I
  · have h0 : quasiRMatrix C q = 0 := dif_neg fun ⟨_, _, _, ⟨_, j, _⟩, _⟩ => hI.elim j
    rw [h0, Pi.zero_apply, map_zero, zero_mul]
  · rw [cartanFactor_eq_zero y (hq.pow : IsOfFinOrder (qPow C q i)), mul_zero]

end Checks.QuantumAffine
