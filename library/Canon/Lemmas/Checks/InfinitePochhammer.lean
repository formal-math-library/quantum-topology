/-
The infinite q-Pochhammer symbol is an infinite product of power series.
-/
import Canon.Lemmas.ColoredJones.Tail.EulerProduct
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# The infinite `q`-Pochhammer symbol

The library gives the coefficients of `(x; q)_∞` one at a time.  The source defines this power
series as the infinite product of the factors `1 - x q ^ k`.  The two agree: in the topology of
coefficientwise convergence the product of the factors converges, in any order, to the series of
the library.

## Main results

* `Checks.Pochhammer.hasProd_qPochhammerInfty`: the factors have the product `(x; q)_∞`.
* `Checks.Pochhammer.qPochhammerInfty_eq_tprod`: the series is the infinite product.
-/

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

namespace Checks.Pochhammer

variable {R : Type*} [CommRing R]

/-- A finite product over a set that contains `0, …, d` has the coefficient of `q ^ d` of the
infinite product. -/
theorem coeff_prod_of_range_subset (x : PowerSeries R) {d : ℕ} {s : Finset ℕ}
    (hs : range (d + 1) ⊆ s) :
    coeff d (∏ k ∈ s, (1 - x * X ^ k)) = coeff d (qPochhammerInfty x) := by
  have h : ∀ t : Finset ℕ, (∀ k ∈ t, d < k) →
      (X : PowerSeries R) ^ (d + 1) ∣ ∏ k ∈ t, (1 - x * X ^ k) - 1 := fun t => by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      intro ht
      rw [prod_insert ha, sub_mul, one_mul, sub_right_comm]
      exact dvd_sub (ih fun k hk => ht k (mem_insert_of_mem hk))
        (((pow_dvd_pow X (ht a (mem_insert_self a t))).mul_left x).mul_right _)
  obtain ⟨z, hz⟩ := h (s \ range (d + 1)) fun k hk => by simpa using (mem_sdiff.1 hk).2
  rw [← prod_sdiff hs, sub_eq_iff_eq_add.1 hz, add_mul, one_mul, map_add, mul_assoc,
    coeff_X_pow_mul', if_neg (by omega), zero_add,
    coeff_qPochhammerInfty_eq_coeff_prod x d.lt_succ_self]

/-- **The infinite product.**  In the topology of coefficientwise convergence the factors
`1 - x q ^ k` have the product `(x; q)_∞`, whatever the topology of the coefficients. -/
theorem hasProd_qPochhammerInfty [TopologicalSpace R] (x : PowerSeries R) :
    HasProd (fun k : ℕ => 1 - x * X ^ k) (qPochhammerInfty x) := by
  refine (WithPiTopology.tendsto_iff_coeff_tendsto R _ _ _).2 fun d => ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (range (d + 1))] with s hs
  exact (coeff_prod_of_range_subset x hs).symm

/-- The series of the library is the infinite product of the source. -/
theorem qPochhammerInfty_eq_tprod [TopologicalSpace R] [T2Space R] (x : PowerSeries R) :
    qPochhammerInfty x = ∏' k : ℕ, (1 - x * X ^ k) :=
  (hasProd_qPochhammerInfty x).tprod_eq.symm

end Checks.Pochhammer
