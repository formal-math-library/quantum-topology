import Canon.Algebra.Lie.Metrized.Casimir
import Canon.Lemmas.ComplementaryLemmas.CasimirNumber
import Mathlib.Algebra.Lie.Classical
import Mathlib.Data.Matrix.Basis

/-!
# Tests for the Casimir number

The standard representation of `sl_N` with the trace form: the Casimir number, a trace, is `N² - 1`,
and the Casimir element acts as `N - 1/N`.
-/

open Module LieModule LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas.CasimirNumber.Sanity

variable (K : Type*) [Field K] (N : ℕ)

/-- Elements of `sl_N` act on `K^N` by their matrices. -/
private theorem toEnd_sl (a : sl (Fin N) K) :
    toEnd K (sl (Fin N) K) (Fin N → K) a = Matrix.toLin' (a : Matrix (Fin N) (Fin N) K) :=
  LinearMap.ext fun v => by simp [LieSubalgebra.coe_bracket_of_module]

/-- The trace form of `K^N` is the trace of the product of matrices. -/
private theorem traceForm_sl (a b : sl (Fin N) K) : traceForm K (sl (Fin N) K) (Fin N → K) a b =
    Matrix.trace ((a : Matrix (Fin N) (Fin N) K) * (b : Matrix (Fin N) (Fin N) K)) := by
  rw [traceForm_apply_apply, toEnd_sl, toEnd_sl, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq]

variable [CharZero K]

/-- The trace form of the standard representation of `sl_N` is nondegenerate. -/
theorem nondegenerate_traceForm_sl : (traceForm K (sl (Fin N) K) (Fin N → K)).Nondegenerate := by
  have key : ∀ a : sl (Fin N) K, (∀ b, traceForm K (sl (Fin N) K) (Fin N → K) a b = 0) → a = 0 := by
    intro a ha
    have h1 : ∀ i j, i ≠ j → (a : Matrix (Fin N) (Fin N) K) i j = 0 := fun i j hij => by
      have h := ha (single j i hij.symm 1)
      rw [traceForm_sl] at h
      simpa [Matrix.trace_mul_single] using h
    have h2 : ∀ i j, (a : Matrix (Fin N) (Fin N) K) i i = (a : Matrix (Fin N) (Fin N) K) j j :=
      fun i j => by
        have h := ha (singleSubSingle i j 1)
        rw [traceForm_sl] at h
        simpa [mul_sub, Matrix.trace_mul_single, sub_eq_zero] using h
    have h3 : ∑ i, (a : Matrix (Fin N) (Fin N) K) i i = 0 := a.2
    apply Subtype.ext
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_congr rfl fun j _ => h2 j i] at h3
      have h4 : N ≠ 0 := fun h => (Fin.pos i).ne' h
      simpa [h4] using h3
    · exact h1 i j hij
  exact ⟨key, fun b hb => key b fun a => by rw [traceForm_comm]; exact hb a⟩

/-- The Casimir number of the standard representation of `sl_N`, for the trace form, is `N² - 1`. -/
theorem casimirNumber_sl [NeZero N] : casimirNumber (traceForm K (sl (Fin N) K) (Fin N → K))
    (nondegenerate_traceForm_sl K N) (Fin N → K) = (N : K) ^ 2 - 1 := by
  have hne : Matrix.traceLinearMap (Fin N) K K ≠ 0 := fun h => by
    have h1 := congrArg (fun φ : Matrix (Fin N) (Fin N) K →ₗ[K] K => φ (Matrix.single 0 0 1)) h
    simp at h1
  have h3 := Module.Dual.finrank_ker_add_one_of_ne_zero hne
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin] at h3
  have h4 : finrank K (sl (Fin N) K) =
      finrank K (LinearMap.ker (Matrix.traceLinearMap (Fin N) K K)) := rfl
  rw [casimirNumber_traceForm, h4, eq_sub_iff_add_eq, sq]
  exact_mod_cast h3

/-- The Casimir element acts on the standard representation of `sl_N` as `N - 1/N`, for the trace
form. -/
theorem casimirElement_sl [NeZero N] : casimirElement (traceForm K (sl (Fin N) K) (Fin N → K))
    (nondegenerate_traceForm_sl K N) (Fin N → K) = ((N : K) - 1 / N) • 1 := by
  set C := casimirElement (traceForm K (sl (Fin N) K) (Fin N → K)) (nondegenerate_traceForm_sl K N)
    (Fin N → K) with hC
  have hN : (N : K) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  obtain ⟨c, hc⟩ : ∃ c : K, C = c • 1 := by
    have h1 : LinearMap.toMatrix' C ∈ Set.range (Matrix.scalar (Fin N)) := by
      refine Matrix.mem_range_scalar_iff_commute_single.2 fun i j hij => ?_
      have h2 := commute_casimirElement (nondegenerate_traceForm_sl K N) (Fin N → K)
        ⟨traceForm_comm K _ _⟩ (traceForm_lieInvariant K _ _) (single i j hij 1)
      rw [toEnd_sl, val_single, ← hC] at h2
      have h3 := congrArg LinearMap.toMatrix' h2.eq
      rwa [LinearMap.toMatrix'_mul, LinearMap.toMatrix'_mul, LinearMap.toMatrix'_toLin'] at h3
    obtain ⟨c, hc⟩ := h1
    refine ⟨c, LinearMap.toMatrix'.injective ?_⟩
    rw [← hc, map_smul, LinearMap.toMatrix'_one]
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  have h5 := casimirNumber_eq_finrank_mul _ _ hc
  rw [casimirNumber_sl, finrank_fin_fun] at h5
  rw [hc]
  congr 1
  field_simp
  linear_combination -h5

end ComplementaryLemmas.CasimirNumber.Sanity
