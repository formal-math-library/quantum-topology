import Canon.Lemmas.ClassicalLanglands.Differential.Constants
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-!
# Horizontal elements of a reduced algebra of finite type are algebraic

In characteristic zero an element with zero differential in a reduced Noetherian algebra over a
field is integral over the field, and its minimal polynomial is squarefree.  The kernel of the
difference of the two maps to the first infinitesimal neighbourhood of the diagonal consists of
these elements.

## Main results

* `RanContractible.isIntegral_of_D_eq_zero`: zero differential makes an element integral.
* `RanContractible.D_eq_zero_of_mk_one_tmul_eq`: equality in the neighbourhood of the diagonal
  kills the differential.
-/

open scoped TensorProduct

namespace DerivedGeometry.RanContractible

variable {k B : Type*} [Field k] [CommRing B] [Algebra k B]

/-- An element with zero differential in a reduced Noetherian algebra over a field of
characteristic zero is integral over the field. -/
theorem isIntegral_of_D_eq_zero [CharZero k] [IsNoetherianRing B] [IsReduced B] {b : B}
    (hb : KaehlerDifferential.D k B b = 0) : IsIntegral k b := by
  classical
  have key : ∀ p : minimalPrimes B, ∃ P : Polynomial k, P.Monic ∧ Polynomial.aeval b P ∈ p.1 := by
    rintro ⟨p, hp⟩
    have : p.IsPrime := hp.1.1
    let K := FractionRing (B ⧸ p)
    let φ : B →ₐ[k] K :=
      (IsScalarTower.toAlgHom k (B ⧸ p) K).comp (Ideal.Quotient.mkₐ k p)
    have halg : IsAlgebraic k (φ b) := KaehlerDifferential.isAlgebraic_of_D_eq_zero <| by
      change KaehlerDifferential.D k K (algebraMap B K b) = 0
      rw [← KaehlerDifferential.map_D k k, hb, map_zero]
    refine ⟨minpoly k (φ b), minpoly.monic halg.isIntegral, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    refine IsFractionRing.injective (B ⧸ p) K ?_
    rw [map_zero]
    exact (Polynomial.aeval_algHom_apply φ b _).symm.trans (minpoly.aeval k (φ b))
  choose P hP hPb using key
  have := (minimalPrimes.finite_of_isNoetherianRing B).to_subtype
  cases nonempty_fintype (minimalPrimes B)
  refine ⟨∏ p, P p, Polynomial.monic_prod_of_monic _ _ fun p _ => hP p, ?_⟩
  change Polynomial.aeval b (∏ p, P p) = 0
  rw [← isNilpotent_iff_eq_zero, ← mem_nilradical,
    nilradical, ← Ideal.sInf_minimalPrimes, Submodule.mem_sInf]
  intro p hp
  rw [map_prod]
  exact Ideal.prod_mem (hi := Finset.mem_univ _) (hfi := hPb ⟨p, hp⟩)

/-- An element on which the two maps to the first infinitesimal neighbourhood of the diagonal
agree has zero differential. -/
theorem D_eq_zero_of_mk_one_tmul_eq {b : B}
    (h : Ideal.Quotient.mk (KaehlerDifferential.ideal k B ^ 2) ((1 : B) ⊗ₜ[k] b) =
      Ideal.Quotient.mk (KaehlerDifferential.ideal k B ^ 2) (b ⊗ₜ[k] (1 : B))) :
    KaehlerDifferential.D k B b = 0 := by
  rw [KaehlerDifferential.D_apply]
  exact (Ideal.toCotangent_eq_zero _ _).mpr (Ideal.Quotient.eq.1 h)

end DerivedGeometry.RanContractible
