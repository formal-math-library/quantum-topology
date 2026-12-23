/-
The disc with parameters: power series over a ring as a pair for lattices.
-/
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.Parameter
import Canon.RingTheory.LaurentSeries.Derivation
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# The disc with parameters

For a `k`-algebra `R` the pair `R⟦t⟧ ⊆ R((t))` is a localisation at the parameter `t` over `R`,
functorial in `R`.

## Main results

* `PowerSeries.isParameter_X`: `t` is a parameter of `R⟦t⟧` over `R`.
* `LaurentSeries.mem_range_algebraMap_iff`: integral Laurent series.
* `LaurentSeries.mapCoeffAlgHom_mem_range`: functoriality respects integrality.
-/

noncomputable section

open PowerSeries

namespace LaurentSeries

variable {k : Type*} [CommRing k] {R : Type*} [CommRing R] [Algebra k R]

/-- Constants act on Laurent series through power series, for the actions of the algebra
structures. -/
instance isScalarTower_powerSeries :
    @IsScalarTower k R⟦X⟧ R⸨X⸩ Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
  .of_algebraMap_eq fun _ ↦ rfl

/-- Power series embed in Laurent series. -/
instance faithfulSMul_powerSeries : FaithfulSMul R⟦X⟧ R⸨X⸩ :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr HahnSeries.ofPowerSeries_injective

/-- A Laurent series is integral when its negative coefficients vanish. -/
theorem mem_range_algebraMap_iff {x : R⸨X⸩} :
    x ∈ (algebraMap R⟦X⟧ R⸨X⸩).range ↔ ∀ j < 0, x.coeff j = 0 := by
  refine ⟨?_, fun h ↦ ⟨PowerSeries.mk fun n ↦ x.coeff n, HahnSeries.ext (funext fun j ↦ ?_)⟩⟩
  · rintro ⟨s, rfl⟩ j hj
    exact (PowerSeries.coeff_coe s j).trans (if_pos hj)
  · refine (PowerSeries.coeff_coe _ j).trans ?_
    split_ifs with hj
    · exact (h j hj).symm
    · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.mp hj)]

/-- Applying a map to the coefficients keeps integral series integral. -/
theorem mapCoeffAlgHom_mem_range {R' : Type*} [CommRing R'] [Algebra k R'] (φ : R →ₐ[k] R')
    (s : R⟦X⟧) : mapCoeffAlgHom φ (algebraMap R⟦X⟧ R⸨X⸩ s) ∈ (algebraMap R'⟦X⟧ R'⸨X⸩).range :=
  mem_range_algebraMap_iff.mpr fun j hj ↦ by
    rw [coeff_mapCoeffAlgHom, mem_range_algebraMap_iff.mp ⟨s, rfl⟩ j hj, map_zero]

end LaurentSeries

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- The variable is a parameter of power series over the coefficients. -/
theorem isParameter_X : Algebra.IsParameter R (X : R⟦X⟧) := by
  refine ⟨fun s hs ↦ PowerSeries.ext fun n ↦ ?_, fun a b hab ↦ ?_, fun x ↦ ?_⟩
  · simpa [PowerSeries.coeff_succ_X_mul] using congrArg (PowerSeries.coeff (n + 1)) hs
  · have h : algebraMap R R⟦X⟧ a - algebraMap R R⟦X⟧ b ∈ Ideal.span {(X : R⟦X⟧)} :=
      Ideal.Quotient.eq.mp hab
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff] at h
    simpa [PowerSeries.algebraMap_apply, sub_eq_zero] using h
  · obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨PowerSeries.constantCoeff s, ?_⟩
    refine (Ideal.Quotient.eq.mpr ?_)
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    simp

end PowerSeries

end
