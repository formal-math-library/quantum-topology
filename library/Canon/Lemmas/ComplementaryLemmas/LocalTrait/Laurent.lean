import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The trait of power series over a field

The ring `k⟦X⟧` of power series over a field `k` is a henselian discrete valuation ring with residue
field `k`, and the differential `dX` of the field `k((X))` of Laurent series is not zero.

## Main results

* `ComplementaryLemmas.LocalTrait.henselianLocalRing_powerSeries`: `k⟦X⟧` is henselian.
* `ComplementaryLemmas.LocalTrait.finite_residueField_powerSeries`: its residue field is finite if `k` is.
* `ComplementaryLemmas.LocalTrait.dX_ne_zero`: `dX ≠ 0` in the absolute differentials of `k((X))`.
-/

open PowerSeries

noncomputable section

namespace ComplementaryLemmas.LocalTrait

variable (k : Type*) [Field k]

/-- The ring of power series over a field is henselian, being complete. -/
theorem henselianLocalRing_powerSeries : HenselianLocalRing k⟦X⟧ := by
  have : IsAdicComplete (IsLocalRing.maximalIdeal k⟦X⟧) k⟦X⟧ := by
    rw [maximalIdeal_eq_span_X]
    infer_instance
  exact ⟨fun f hf a₀ h₁ h₂ =>
    HenselianRing.is_henselian (I := IsLocalRing.maximalIdeal k⟦X⟧) f hf a₀ h₁ (h₂.map _)⟩

/-- The residue field of the power series over a finite field is finite. -/
theorem finite_residueField_powerSeries [Finite k] : Finite (IsLocalRing.ResidueField k⟦X⟧) := by
  have e := RingHom.quotientKerEquivOfSurjective (f := constantCoeff (R := k))
    fun a => ⟨C a, by simp only [constantCoeff_C]⟩
  exact Finite.of_equiv _ (e.symm.trans (Ideal.quotEquivOfEq ker_coeff_eq_max_ideal)).toEquiv

/-- The power series over a field of characteristic `p` have characteristic `p`. -/
theorem charP_powerSeries (p : ℕ) [CharP k p] : CharP k⟦X⟧ p :=
  charP_of_injective_ringHom (f := C) C_injective p

attribute [local instance high] Ring.toIntAlgebra

/-- The differential `dX` of the field of Laurent series over a field is not zero: the derivation
`d/dX` of the power series extends to it, with the value `1`. -/
theorem dX_ne_zero :
    KaehlerDifferential.D ℤ (LaurentSeries k) (algebraMap k⟦X⟧ (LaurentSeries k) X) ≠ 0 := by
  have : Algebra.FormallyEtale k⟦X⟧ (LaurentSeries k) :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := LaurentSeries k) (nonZeroDivisors k⟦X⟧)
  intro h
  have h1 := congrArg (LinearMap.liftBaseChange (LaurentSeries k)
    ((Algebra.linearMap k⟦X⟧ (LaurentSeries k)).compDer
      ((derivative k).restrictScalars ℤ)).liftKaehlerDifferential ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℤ k⟦X⟧
      (LaurentSeries k)).symm.toLinearMap) h
  rw [map_zero, LinearMap.comp_apply, LinearEquiv.coe_coe,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, Derivation.liftKaehlerDifferential_comp_D, one_smul] at h1
  refine one_ne_zero (α := LaurentSeries k) (Eq.trans ?_ h1)
  change 1 = algebraMap k⟦X⟧ (LaurentSeries k) (derivative k X)
  rw [derivative_X, map_one]

end ComplementaryLemmas.LocalTrait
