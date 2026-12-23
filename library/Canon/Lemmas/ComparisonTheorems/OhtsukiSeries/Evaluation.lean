/-
Values of integral power series under the evaluation homomorphism at a complex number.
-/
import Canon.NumberTheory.HabiroRing.Evaluation
import Mathlib.Analysis.Complex.Basic

/-!
# The evaluation homomorphism on integral power series

For a complex number `ζ` the evaluation `q ↦ ζ` induces the ring homomorphism
`ev_ζ : ℤ[[q - 1]] → lim ℤ[ζ]/((ζ - 1)ⁿ)`, which is `HabiroRing.evalAdic (ζ - 1)`.  The equation
`ev_ζ(x) = t`, for `t` in `ℤ[ζ]`, is spelled out with the partial sums of the series `x`.

## Main results

* `ComparisonTheorems.OhtsukiSeries.evalₐ_evalAdic`: the components of `ev_ζ(x)` are the partial sums.
* `ComparisonTheorems.OhtsukiSeries.evalAdic_eq_of_iff`: the equation `ev_ζ(x) = t`.
-/

namespace ComparisonTheorems.OhtsukiSeries

open Polynomial

/-- Modulo `wⁿ` the value of a power series at `w` in the `w`-adic completion is the partial sum
with `n` terms. -/
theorem evalₐ_evalAdic {S : Type*} [CommRing S] (w : S) (x : PowerSeries ℤ) (n : ℕ) :
    AdicCompletion.evalₐ (Ideal.span {w}) n (HabiroRing.evalAdic w x) =
      Ideal.Quotient.mk _ (aeval w (PowerSeries.trunc n x)) := by
  have h : AdicCompletion.evalₐ (Ideal.span {w}) n (HabiroRing.evalAdic w x) =
      Ideal.Quotient.mk _ (aeval w (PowerSeries.trunc (n + 1) x)) := rfl
  rw [h, Ideal.Quotient.eq, PowerSeries.trunc_succ, map_add, add_sub_cancel_left, aeval_monomial,
    Ideal.span_singleton_pow]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

/-- The evaluation homomorphism `ev_ζ` takes a power series in `q - 1` to the element `t` of `ℤ[ζ]`
exactly when, for every `n`, the partial sum with `n` terms at `q = ζ` differs from `t` by a
multiple of `(ζ - 1)ⁿ` in `ℤ[ζ]`. -/
theorem evalAdic_eq_of_iff (x : PowerSeries ℤ) {ζ : ℂ} (t : Algebra.adjoin ℤ {ζ}) :
    HabiroRing.evalAdic
        ((⟨ζ, Algebra.self_mem_adjoin_singleton ℤ ζ⟩ : Algebra.adjoin ℤ {ζ}) - 1) x =
          AdicCompletion.of _ _ t ↔
      ∀ n : ℕ, ∃ c ∈ Algebra.adjoin ℤ {ζ},
        (t : ℂ) - ∑ k ∈ Finset.range n, ((PowerSeries.coeff k x : ℤ) : ℂ) * (ζ - 1) ^ k =
          (ζ - 1) ^ n * c := by
  set w : Algebra.adjoin ℤ {ζ} := ⟨ζ, Algebra.self_mem_adjoin_singleton ℤ ζ⟩ - 1 with hw
  have hval (n : ℕ) : ((aeval w (PowerSeries.trunc n x) : Algebra.adjoin ℤ {ζ}) : ℂ) =
      ∑ k ∈ Finset.range n, ((PowerSeries.coeff k x : ℤ) : ℂ) * (ζ - 1) ^ k := by
    rw [aeval_def, PowerSeries.eval₂_trunc_eq_sum_range]
    simp [hw]
  have key (n : ℕ) : AdicCompletion.evalₐ _ n (HabiroRing.evalAdic w x) =
      AdicCompletion.evalₐ _ n (AdicCompletion.of _ _ t) ↔ ∃ c ∈ Algebra.adjoin ℤ {ζ},
        (t : ℂ) - ∑ k ∈ Finset.range n, ((PowerSeries.coeff k x : ℤ) : ℂ) * (ζ - 1) ^ k =
          (ζ - 1) ^ n * c := by
    rw [evalₐ_evalAdic, AdicCompletion.evalₐ_of, eq_comm, Ideal.Quotient.eq,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← hval]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, c.2, by simpa [hw] using congrArg Subtype.val hc⟩
    · rintro ⟨c, hc, h⟩
      exact ⟨⟨c, hc⟩, Subtype.ext (by simpa [hw] using h)⟩
  exact ⟨fun h n => (key n).1 (h ▸ rfl), fun h => AdicCompletion.ext_evalₐ fun n => (key n).2 (h n)⟩

end ComparisonTheorems.OhtsukiSeries
