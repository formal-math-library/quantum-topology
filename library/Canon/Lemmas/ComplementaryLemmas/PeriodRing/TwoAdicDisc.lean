import Canon.Lemmas.ComplementaryLemmas.PerfectoidDisc.WittAlgebra
import Canon.Lemmas.ComplementaryLemmas.PeriodRing.Disc
import Canon.Lemmas.ComplementaryLemmas.PeriodRing.WildDerivation

/-!
# The closed disc over the `2`-adic integers

The completions of `ℤ` and of `ℤ[T]` at the prime `2`: constants, values and the derivation `d / dT`.
They serve as a small example of a period ring.
-/

noncomputable section

open Polynomial

namespace ComplementaryLemmas.PeriodRing

/-- The completion of the integers at `2`. -/
abbrev TwoAdic : Type :=
  AdicCompletion (Ideal.span {((2 : ℕ) : ℤ)}) ℤ

/-- The field of `2`-adic numbers. -/
abbrev TwoAdicField : Type :=
  Localization.Away ((2 : ℕ) : TwoAdic)

/-- The ring of integral functions on the closed disc. -/
abbrev TwoAdicDisc : Type :=
  Disc ℤ 2

theorem isAdicComplete_twoAdic : IsAdicComplete (Ideal.span {((2 : ℕ) : TwoAdic)}) TwoAdic :=
  isAdicComplete_completion ℤ 2

attribute [local instance] isAdicComplete_twoAdic

/-- The field of `2`-adic numbers is not zero. -/
theorem nontrivial_twoAdicField : Nontrivial TwoAdicField := by
  have : IsAdicComplete (Ideal.span {((2 : ℕ) : ℤ_[2])}) ℤ_[2] := by
    rw [← PadicInt.maximalIdeal_eq_span_p]
    infer_instance
  exact (Localization.awayLift ((algebraMap ℤ_[2] ℚ_[2]).comp
    (adicLift 2 (Int.castRingHom ℤ_[2]))) ((2 : ℕ) : TwoAdic) (by
      rw [map_natCast]; exact (Nat.cast_ne_zero.2 two_ne_zero).isUnit)).domain_nontrivial

/-- The constant functions on the disc. -/
def constants : TwoAdic →+* TwoAdicDisc :=
  adicMap _ _ C ((Ideal.span_singleton_le_iff_mem _).mpr (by
    rw [Ideal.mem_comap, map_natCast]; exact Ideal.mem_span_singleton_self _))

/-- The derivation `d / dT` of the functions on the disc. -/
def twoAdicDerivation : Derivation ℤ TwoAdicDisc TwoAdicDisc :=
  adicDerivation (Ideal.span {((2 : ℕ) : ℤ[X])}) derivative'

theorem twoAdicDerivation_X : twoAdicDerivation (algebraMap ℤ[X] TwoAdicDisc X) = 1 :=
  (adicDerivation_of _ _ X).trans (congrArg (AdicCompletion.of _ _) derivative_X)

theorem twoAdicDerivation_constants (a : TwoAdic) : twoAdicDerivation (constants a) = 0 := by
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective _ _ a
  refine AdicCompletion.ext fun n => ?_
  change Submodule.Quotient.mk (derivative (C (s (n + 1)))) = 0
  rw [derivative_C, Submodule.Quotient.mk_zero]

/-- The value of a function on the disc at a point. -/
def valueAt (a : TwoAdic) : TwoAdicDisc →ₐ[ℤ] TwoAdic :=
  completionLift 2 (aeval a)

theorem valueAt_X (a : TwoAdic) : valueAt a (algebraMap ℤ[X] TwoAdicDisc X) = a :=
  (completionLift_algebraMap 2 _ X).trans (aeval_X _)

theorem valueAt_constants (a b : TwoAdic) : valueAt a (constants b) = b := by
  refine sub_eq_zero.mp (eq_zero_of_forall_mem_pow (Ideal.span {((2 : ℕ) : TwoAdic)}) fun n => ?_)
  obtain ⟨m, hm⟩ := exists_sub_algebraMap_mem ℤ 2 n b
  have h := Ideal.mem_map_of_mem ((valueAt a).toRingHom.comp constants) hm
  rw [Ideal.map_pow, map_span_natCast] at h
  simpa using sub_mem h hm

end ComplementaryLemmas.PeriodRing
