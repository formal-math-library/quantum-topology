/-
The resolvent of a shift operator as a rational series.
-/
import Canon.Lemmas.QuantumGroup.GTL.Sequence
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# The resolvent of a shift operator

An operator `σ` on the span of a sequence that moves each term to the next one is the shift of the
sequence.  The poles of the series `∑ r, c r u^(-r-1)` are the spectrum of `σ`, and at any other
point the value of the series is `(u - σ)⁻¹ (c 0)`.
-/

namespace RationalSeries

open Polynomial LinearRecurrence QuantumGroup.GTL

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {c : ℕ → V}

/-- A term of a sequence, in the span of the sequence. -/
def spanTerm (c : ℕ → V) (r : ℕ) : Submodule.span ℂ (Set.range c) :=
  ⟨c r, Submodule.subset_span ⟨r, rfl⟩⟩

/-- The terms span. -/
theorem span_spanTerm (c : ℕ → V) : Submodule.span ℂ (Set.range (spanTerm c)) = ⊤ := by
  refine Submodule.map_injective_of_injective (Submodule.subtype_injective _) ?_
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
  rfl

variable {σ : Module.End ℂ (Submodule.span ℂ (Set.range c))}

/-- A polynomial in the shift moves the first term to the value of the polynomial. -/
theorem coe_aeval_spanTerm (hσ : ∀ r, σ (spanTerm c r) = spanTerm c (r + 1)) (f : ℂ[X]) :
    (aeval σ f (spanTerm c 0) : V) = evalSeq c f := by
  have hpow : ∀ n : ℕ, (σ ^ n) (spanTerm c 0) = spanTerm c n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, hσ]
  induction f using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, LinearMap.add_apply, Submodule.coe_add, ha, hb, map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, map_smul, evalSeq_X_pow,
      LinearMap.smul_apply, map_pow, aeval_X, hpow, Submodule.coe_smul]
    rfl

/-- Two operators with the same value after every polynomial in the shift are equal. -/
theorem eq_of_shift (hσ : ∀ r, σ (spanTerm c r) = spanTerm c (r + 1))
    {S T : Module.End ℂ (Submodule.span ℂ (Set.range c))}
    (h : ∀ f : ℂ[X], S (aeval σ f (spanTerm c 0)) = T (aeval σ f (spanTerm c 0))) : S = T := by
  refine LinearMap.ext_on_range (span_spanTerm c) fun r => ?_
  have e : aeval σ (X ^ r : ℂ[X]) (spanTerm c 0) = spanTerm c r :=
    Subtype.ext ((coe_aeval_spanTerm hσ _).trans (evalSeq_X_pow c r))
  rw [← e, h]

/-- The generating polynomials of a sequence are those that annihilate its shift. -/
theorem isGeneratingPoly_iff_aeval_eq_zero
    (hσ : ∀ r, σ (spanTerm c r) = spanTerm c (r + 1)) {g : ℂ[X]} :
    IsGeneratingPoly g c ↔ aeval σ g = 0 := by
  rw [isGeneratingPoly_iff]
  refine ⟨fun h => eq_of_shift hσ fun f => ?_, fun h f => ?_⟩
  · rw [← Module.End.mul_apply, ← map_mul, mul_comm, LinearMap.zero_apply]
    exact Subtype.ext ((coe_aeval_spanTerm hσ _).trans (h f))
  · rw [← coe_aeval_spanTerm hσ, map_mul, h, mul_zero]
    rfl

variable [FiniteDimensional ℂ (Submodule.span ℂ (Set.range c))]

/-- **The poles are the spectrum of the shift.** -/
theorem poles_eq_spectrum (hσ : ∀ r, σ (spanTerm c r) = spanTerm c (r + 1)) :
    poles c = spectrum ℂ σ := by
  ext a
  rw [← Module.End.hasEigenvalue_iff_mem_spectrum, Module.End.hasEigenvalue_iff_isRoot]
  simp only [poles, Set.mem_ofPred_eq, isGeneratingPoly_iff_aeval_eq_zero hσ]
  refine ⟨fun h => h _ (minpoly.aeval ℂ σ), fun h g hg => ?_⟩
  exact h.dvd (minpoly.dvd ℂ σ hg)

/-- **The value is given by the resolvent of the shift.** -/
theorem value_eq_resolvent (hσ : ∀ r, σ (spanTerm c r) = spanTerm c (r + 1)) {u : ℂ}
    (hu : u ∉ spectrum ℂ σ) : value c u = (_root_.resolvent σ u (spanTerm c 0) : V) := by
  obtain ⟨P, K, h, hP⟩ := exists_isAdapted ⟨minpoly ℂ σ,
    minpoly.ne_zero (Algebra.IsIntegral.isIntegral σ),
    (isGeneratingPoly_iff_aeval_eq_zero hσ).2 (minpoly.aeval ℂ σ)⟩
  have huP : u ∉ P := fun hmem => hu (poles_eq_spectrum hσ ▸ hP ▸ Finset.mem_coe.2 hmem)
  rw [h.value_eq huP, ← coe_aeval_spanTerm hσ]
  set R := aeval σ (QuantumGroup.GTL.resolvent P K u)
  have hR : R * (algebraMap ℂ _ u - σ) = 1 := eq_of_shift hσ fun f => by
    have e : algebraMap ℂ _ u - σ = aeval σ (C u - X : ℂ[X]) := by simp
    rw [e, ← Module.End.mul_apply, ← map_mul, ← map_mul, Module.End.one_apply]
    exact Subtype.ext ((coe_aeval_spanTerm hσ _).trans
      ((h.evalSeq_resolvent_mul huP f).trans (coe_aeval_spanTerm hσ f).symm))
  have hunit : IsUnit (algebraMap ℂ (Module.End ℂ (Submodule.span ℂ (Set.range c))) u - σ) :=
    spectrum.notMem_iff.1 hu
  rw [_root_.resolvent, ← one_mul (Ring.inverse _), ← hR, mul_assoc,
    Ring.mul_inverse_cancel _ hunit, mul_one]

end RationalSeries
