import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.Point
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Divisor
import Canon.Lemmas.RingTheory.RegularLocal.SmoothOfRegular

/-!
# Charts of a curve over a larger field

Over a perfect field a Dedekind domain of finite type is smooth. So the functions on the charts of a
curve still form Dedekind domains after an extension of the ground field to a perfect field.

## Main results

* `IsRegularRing.isDedekindDomain`: regular domains of dimension at most one.
* `ClassicalLanglands.Picard.TwoChartCurve.isDedekindDomain₀`,
  `ClassicalLanglands.Picard.TwoChartCurve.isDedekindDomain₁`.
-/

open IsLocalRing TensorProduct

universe u

/-- A regular domain of dimension at most one is a Dedekind domain. -/
theorem IsRegularRing.isDedekindDomain (A : Type*) [CommRing A] [IsDomain A] [IsRegularRing A]
    [Ring.DimensionLEOne A] : IsDedekindDomain A := by
  have : IsDedekindDomainDvr A := by
    refine { toIsNoetherian := inferInstance, is_dvr_at_nonzero_prime := fun P hP _ ↦ ?_ }
    have hle : P.primeCompl ≤ nonZeroDivisors A := P.primeCompl_le_nonZeroDivisors
    have : IsDomain (Localization.AtPrime P) := IsLocalization.isDomain_localization hle
    have := Ring.DimensionLEOne.localization (Localization.AtPrime P) hle
    let m := maximalIdeal (Localization.AtPrime P)
    suffices m.IsPrincipal from ((IsDiscreteValuationRing.TFAE _
      (IsLocalization.AtPrime.not_isField A hP (Localization.AtPrime P))).out 4 0).mp this
    have h : (m.spanFinrank : WithBot ℕ∞) ≤ 1 :=
      IsRegularLocalRing.spanFinrank_maximalIdeal.trans_le (Ring.krullDimLE_iff.1 inferInstance)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (by exact_mod_cast h) with h | h
    · rw [(Submodule.spanFinrank_eq_zero_iff_eq_bot (IsNoetherian.noetherian m)).1 h]
      infer_instance
    · exact (m.spanFinrank_eq_one_iff.1 h).1
  infer_instance

/-- An algebra that is a Dedekind domain over a perfect field stays one over a larger perfect field
if it stays a domain whose proper quotients are finite. -/
theorem isDedekindDomain_tensor_of_finite {k A K : Type u} [Field k] [PerfectField k] [CommRing A]
    [IsDedekindDomain A] [Algebra k A] [Algebra.FiniteType k A] [Field K] [PerfectField K]
    [Algebra k K] [IsDomain (K ⊗[k] A)]
    (h : ∀ x : K ⊗[k] A, x ≠ 0 → Module.Finite K ((K ⊗[k] A) ⧸ Ideal.span {x})) :
    IsDedekindDomain (K ⊗[k] A) := by
  have := (Algebra.smooth_iff_isRegularRing k A).2 inferInstance
  have : IsRegularRing (K ⊗[k] A) := (Algebra.smooth_iff_isRegularRing K _).1 inferInstance
  have : Ring.DimensionLEOne (K ⊗[k] A) := ⟨fun {P} hP _ ↦ by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
    have hle : Ideal.span {x} ≤ P := (Ideal.span_singleton_le_iff_mem P).2 hx
    have := h x hx0
    have : Module.Finite K ((K ⊗[k] A) ⧸ P) := .of_surjective
      (Ideal.Quotient.factorₐ K hle).toLinearMap (Ideal.Quotient.factor_surjective hle)
    exact Ideal.Quotient.maximal_of_isField P
      (isField_of_isIntegral_of_isField' (Field.toIsField K))⟩
  exact IsRegularRing.isDedekindDomain _

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] [IsAlgClosed k] (C : TwoChartCurve k) (K : Type u) [Field K]
  [PerfectField K] [Algebra k K]

/-- The functions on the first chart over `K` form a Dedekind domain. -/
theorem isDedekindDomain₀ : IsDedekindDomain (K ⊗[k] C.A₀) :=
  have := C.isDomain₀ (K := K)
  have := C.finiteType₀
  isDedekindDomain_tensor_of_finite fun _ ↦ C.finite_quotient₀

/-- The functions on the second chart over `K` form a Dedekind domain. -/
theorem isDedekindDomain₁ : IsDedekindDomain (K ⊗[k] C.A₁) :=
  have := C.isDomain₁ (K := K)
  have := C.finiteType₁
  isDedekindDomain_tensor_of_finite fun _ ↦ C.finite_quotient₁

end ClassicalLanglands.Picard.TwoChartCurve
