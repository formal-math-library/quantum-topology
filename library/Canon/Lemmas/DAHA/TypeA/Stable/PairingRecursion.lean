/-
Weights on partitions that keep the divisibility of their sums against a pairing.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.Basic
import Canon.Lemmas.DAHA.TypeA.Stable.RowSums
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Finsupp.Basic

/-!
# Divisibility along the twist

The twist multiplies the coefficients of the Macdonald polynomials of one degree by a function of
the partition.  That function is a polynomial in the sum of the eigenvalues, and multiplication by
this sum preserves the coefficient vectors whose pairings all have a given factor.

## Main definitions

* `DAHA.TypeA.rowShift q v μ`: the sum `∑ (q^(-μ_j) - 1) t^j`.

## Main results

* `DAHA.TypeA.rowShift_injective`: it separates partitions.
* `DAHA.TypeA.dvd_sum_mul`: the divisibility is kept by a function of the partition.
* `DAHA.TypeA.rowEval_familySeries_one`: the value of `h_1`.
-/

noncomputable section

open Polynomial

namespace DAHA.TypeA

variable {K : Type*} [Field K] {q v : Kˣ}

/-- The sum `∑ (q^(-μ_j) - 1) t^j` over the rows of a partition. -/
def rowShift (q v : Kˣ) (μ : YoungDiagram) : K :=
  ∑ j ∈ Finset.range (μ.colLen 0), (((q ^ (-(μ.rowLen j : ℤ)) : Kˣ) : K) - 1) * ((v : K) ^ 2) ^ j

/-- The sum may be taken over more rows. -/
theorem rowShift_eq_sum (μ : YoungDiagram) {L : ℕ} (h : μ.colLen 0 ≤ L) :
    rowShift q v μ = ∑ j ∈ Finset.range L,
      (((q ^ (-(μ.rowLen j : ℤ)) : Kˣ) : K) - 1) * ((v : K) ^ 2) ^ j := by
  refine Finset.sum_subset (Finset.range_subset_range.2 h) fun j _ hj => ?_
  rw [YoungDiagram.rowLen_eq_zero_of_colLen_zero_le (by simpa using hj)]
  simp

/-- The sum separates partitions. -/
theorem rowShift_injective (hgen : IndependentParameters q v) :
    Function.Injective (rowShift q v) := by
  intro μ ν h
  set L := max (μ.colLen 0) (ν.colLen 0)
  rw [rowShift_eq_sum μ (le_max_left _ _ : _ ≤ L), rowShift_eq_sum ν (le_max_right _ _ : _ ≤ L)]
    at h
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib, sub_left_inj] at h
  let F : YoungDiagram → (ℤ × ℤ →₀ ℤ) := fun κ =>
    ∑ j ∈ Finset.range L, Finsupp.single (-(κ.rowLen j : ℤ), 2 * (j : ℤ)) 1
  have hF : ∀ κ : YoungDiagram, Finsupp.linearCombination ℤ
      (fun p : ℤ × ℤ => ((q ^ p.1 * v ^ p.2 : Kˣ) : K)) (F κ) =
      ∑ j ∈ Finset.range L, ((q ^ (-(κ.rowLen j : ℤ)) : Kˣ) : K) * ((v : K) ^ 2) ^ j := fun κ => by
    simp only [F, map_sum, Finsupp.linearCombination_single, one_smul, Units.val_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pow_mul, ← Units.val_pow_eq_pow_val, ← zpow_natCast]
    push_cast
    rfl
  have hEq : F μ = F ν := hgen (by rw [hF, hF, h])
  refine YoungDiagram.ext_rowLen fun j => ?_
  by_cases hj : j < L
  · have hval : ∀ κ : YoungDiagram, ∀ a : ℤ, F κ (a, 2 * (j : ℤ)) =
        if -(κ.rowLen j : ℤ) = a then 1 else 0 := fun κ a => by
      simp only [F, Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq]
      rw [Finset.sum_eq_single j (fun k _ hk => if_neg (by omega))
        (fun hn => absurd (Finset.mem_range.2 hj) hn)]
      simp
    have h1 := hval μ (-(μ.rowLen j : ℤ))
    rw [if_pos rfl, hEq, hval] at h1
    by_contra hne
    rw [if_neg (by omega)] at h1
    exact zero_ne_one h1
  · rw [YoungDiagram.rowLen_eq_zero_of_colLen_zero_le (by omega),
      YoungDiagram.rowLen_eq_zero_of_colLen_zero_le (by omega)]

/-- If a pairing satisfies `(c e(ν) + w) pair(μ, ν) = ∑ K(μ, κ) pair(κ, ν)` on a finite set and
`e` separates its points, the coefficient vectors whose pairings are multiples of `Z` are kept by
every function of the point. -/
theorem dvd_sum_mul {ι κ : Type*} [DecidableEq ι] {pair : κ → ι → K[X]} (Z w : K[X])
    (s : Finset ι) (e : ι → K) {c : K} (hc : c ≠ 0) (he : Set.InjOn e s)
    (hrel : ∀ μ, ∃ k : κ →₀ K, ∀ ν ∈ s,
      (C (c * e ν) + w) * pair μ ν = k.sum fun i x => C x * pair i ν)
    {θ : ι → K} (hθ : ∀ μ, Z ∣ ∑ ν ∈ s, C (θ ν) * pair μ ν) (γ : ι → K) (μ : κ) :
    Z ∣ ∑ ν ∈ s, C (γ ν * θ ν) * pair μ ν := by
  set p := Lagrange.interpolate s e γ
  have hp : ∀ ν ∈ s, p.eval (e ν) = γ ν := fun ν hν => Lagrange.eval_interpolate_at_node γ he hν
  rw [Finset.sum_congr rfl fun ν hν => by rw [← hp ν hν]]
  clear_value p
  clear hp
  induction p using Polynomial.induction_on' generalizing μ with
  | add a b ha hb =>
    simp only [eval_add, add_mul, map_add, Finset.sum_add_distrib]
    exact dvd_add (ha μ) (hb μ)
  | monomial i x =>
    suffices h : Z ∣ ∑ ν ∈ s, C (e ν ^ i * θ ν) * pair μ ν by
      simp only [eval_monomial, mul_assoc, map_mul, ← Finset.mul_sum] at h ⊢
      exact dvd_mul_of_dvd_right h _
    induction i generalizing μ with
    | zero => simpa using hθ μ
    | succ i ih =>
      obtain ⟨k, hk⟩ := hrel μ
      have h1 : ∑ ν ∈ s, C (e ν ^ (i + 1) * θ ν) * pair μ ν =
          C c⁻¹ * ((k.sum fun j x => C x * ∑ ν ∈ s, C (e ν ^ i * θ ν) * pair j ν) -
            w * ∑ ν ∈ s, C (e ν ^ i * θ ν) * pair μ ν) := by
        simp only [Finsupp.sum, Finset.mul_sum]
        rw [Finset.sum_comm, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν hν => ?_
        have h2 : ∑ j ∈ k.support, C (k j) * (C (e ν ^ i * θ ν) * pair j ν) =
            C (e ν ^ i * θ ν) * ((C (c * e ν) + w) * pair μ ν) := by
          rw [hk ν hν, Finsupp.sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [h2]
        simp only [map_mul, map_pow, pow_succ]
        have hcc : C c⁻¹ * C c = (1 : K[X]) := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]
        linear_combination -(C (e ν) ^ i * C (e ν) * C (θ ν) * pair μ ν) * hcc
      rw [h1]
      exact dvd_mul_of_dvd_right (dvd_sub (Finset.dvd_sum fun j _ =>
        dvd_mul_of_dvd_right (ih j) _) (dvd_mul_of_dvd_right (ih μ) _)) _

/-- The first coefficient of a product of series with constant term `1`. -/
theorem coeff_one_prod_ratioSeries {A ι : Type*} [CommRing A] (t : A) (y : ι → A)
    (s : Finset ι) :
    PowerSeries.constantCoeff (∏ j ∈ s, ratioSeries t (y j)) = 1 ∧
      PowerSeries.coeff 1 (∏ j ∈ s, ratioSeries t (y j)) = ∑ j ∈ s, (1 - t) * y j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h0 : PowerSeries.constantCoeff (ratioSeries t (y i)) = 1 := by
      simp [ratioSeries, geomSeries]
    have h1 : PowerSeries.coeff 1 (ratioSeries t (y i)) = (1 - t) * y i := by
      rw [ratioSeries, coeff_succ_one_sub_mul, coeff_geomSeries, coeff_geomSeries]
      ring
    rw [Finset.prod_insert hi, Finset.sum_insert hi, map_mul, h0, ih.1, mul_one,
      PowerSeries.coeff_one_mul, h1, ih.2, h0, ih.1, mul_one, mul_one]
    exact ⟨rfl, rfl⟩

/-- The value of `h_1` at `q^(-μ_j) t^j` is `(1 - t) ∑ (q^(-μ_j) - 1) t^j + 1 - t^N`. -/
theorem rowEval_familySeries_one (q v : Kˣ) (μ : YoungDiagram) {n : ℕ}
    (hn : μ.colLen 0 ≤ n + 1) :
    rowEval q v μ.rowLen (familySeries v 1 n) =
      (1 - (v : K) ^ 2) * rowShift q v μ + (1 - ((v : K) ^ 2) ^ (n + 1)) := by
  rw [familySeries, symmetricSeries, (coeff_one_prod_ratioSeries _ _ _).2, map_sum]
  have hx : ∀ j : Fin (n + 1), rowEval q v μ.rowLen (mon (eps j) : Laurent K n) =
      ((q ^ (-(μ.rowLen j : ℤ)) : Kˣ) : K) * ((v : K) ^ 2) ^ (j : ℕ) := fun j => by
    simp only [rowEval, mon, AddMonoidAlgebra.lift_single, one_smul, MonoidHom.coe_mk,
      OneHom.coe_mk, toAdd_ofAdd, rowScalar, Units.val_mul, eps, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← pow_mul, ← Units.val_pow_eq_pow_val, ← zpow_natCast]
    push_cast
    rfl
  simp only [map_mul, map_sub, map_one, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply, hx]
  rw [rowShift_eq_sum μ hn, Fin.sum_univ_eq_sum_range fun j => (1 - (v : K) ^ 2) *
    (((q ^ (-(μ.rowLen j : ℤ)) : Kˣ) : K) * ((v : K) ^ 2) ^ j)]
  simp only [← Finset.mul_sum, sub_mul, one_mul, Finset.sum_sub_distrib]
  linear_combination geom_sum_mul_neg ((v : K) ^ 2) (n + 1)

end DAHA.TypeA
