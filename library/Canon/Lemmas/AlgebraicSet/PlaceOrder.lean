/-
The order of a rational function at a place.
-/
import Canon.AlgebraicSet.Curve
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-!
# Orders at places

A place of a field `K` over `k` is a discrete valuation ring of `K`, so it has an additive
valuation with values in `ℤ`, the order of vanishing; the order of `0` is put equal to `0`.

## Main definitions and results

* `AlgebraicSet.Place.ord x z`: the order of `z` at `x`.
* `AlgebraicSet.Place.ord_mul`, `AlgebraicSet.Place.le_ord_add`: the laws of a valuation.
* `AlgebraicSet.Place.ord_nonneg_iff`: the elements of non-negative order are the regular ones.
* `AlgebraicSet.Place.ord_algebraMap`: constants have order zero.
* `AlgebraicSet.Place.poleOrder x z`: the order of the pole of `z` at `x`.
-/

open IsDedekindDomain WithZero

namespace AlgebraicSet.Place

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (x : Place k K)

/-- The valuation of the function field at a place, with values in `ℤ` written multiplicatively
with a zero. -/
noncomputable def adicValuation : Valuation K (WithZero (Multiplicative ℤ)) :=
  (IsDiscreteValuationRing.maximalIdeal x.ring).valuation K

/-- The order of vanishing of `z` at the place `x`, negative at a pole; zero for `z = 0`. -/
noncomputable def ord (z : K) : ℤ := -log (x.adicValuation z)

/-- The order of the pole of `z` at the place `x`, zero where `z` is regular. -/
noncomputable def poleOrder (z : K) : ℤ := max 0 (-x.ord z)

/-- An element has valuation at most one exactly when it is regular at the place. -/
theorem adicValuation_le_one_iff {z : K} : x.adicValuation z ≤ 1 ↔ z ∈ x.ring := by
  refine ⟨fun h => ?_, fun h => HeightOneSpectrum.valuation_le_one _ (⟨z, h⟩ : x.ring)⟩
  obtain ⟨a, rfl⟩ := IsDiscreteValuationRing.exists_lift_of_le_one h
  exact a.2

@[simp]
theorem ord_zero : x.ord 0 = 0 := by simp [ord]

@[simp]
theorem ord_one : x.ord 1 = 0 := by simp [ord]

/-- The order is additive on products of non-zero elements. -/
theorem ord_mul {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : x.ord (a * b) = x.ord a + x.ord b := by
  rw [ord, ord, ord, map_mul, log_mul ((Valuation.ne_zero_iff _).2 ha)
    ((Valuation.ne_zero_iff _).2 hb), neg_add]

@[simp]
theorem ord_inv (a : K) : x.ord a⁻¹ = -x.ord a := by simp [ord, log_inv]

@[simp]
theorem ord_pow (a : K) (n : ℕ) : x.ord (a ^ n) = n * x.ord a := by
  simp [ord, log_pow]

@[simp]
theorem ord_neg (a : K) : x.ord (-a) = x.ord a := by simp [ord]

/-- The regular elements are those of non-negative order. -/
theorem ord_nonneg_iff {z : K} : 0 ≤ x.ord z ↔ z ∈ x.ring := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  rw [← adicValuation_le_one_iff, ord, neg_nonneg, ← log_one (M := ℤ),
    log_le_log ((Valuation.ne_zero_iff _).2 hz) one_ne_zero]

/-- The order of a sum is at least the lesser order. -/
theorem le_ord_add {a b : K} (hab : a + b ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    min (x.ord a) (x.ord b) ≤ x.ord (a + b) := by
  have h := x.adicValuation.map_add a b
  rcases le_max_iff.1 h with h | h
  · refine (min_le_left _ _).trans ?_
    rwa [ord, ord, neg_le_neg_iff, log_le_log ((Valuation.ne_zero_iff _).2 hab)
      ((Valuation.ne_zero_iff _).2 ha)]
  · refine (min_le_right _ _).trans ?_
    rwa [ord, ord, neg_le_neg_iff, log_le_log ((Valuation.ne_zero_iff _).2 hab)
      ((Valuation.ne_zero_iff _).2 hb)]

/-- A sum with one summand of lesser order has that order. -/
theorem ord_add_eq_of_lt {a b : K} (ha : a ≠ 0) (h : b = 0 ∨ x.ord a < x.ord b) :
    a + b ≠ 0 ∧ x.ord (a + b) = x.ord a := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp [ha]
  have hlt : x.adicValuation b < x.adicValuation a := by
    have h' := h.resolve_left hb
    rwa [ord, ord, neg_lt_neg_iff, log_lt_log ((Valuation.ne_zero_iff _).2 hb)
      ((Valuation.ne_zero_iff _).2 ha)] at h'
  have he : x.adicValuation (a + b) = x.adicValuation a :=
    Valuation.map_add_eq_of_lt_left _ hlt
  refine ⟨fun h0 => ?_, by rw [ord, ord, he]⟩
  rw [h0, map_zero] at he
  exact (Valuation.ne_zero_iff _).2 ha he.symm

/-- Constants have order zero. -/
@[simp]
theorem ord_algebraMap (c : k) : x.ord (algebraMap k K c) = 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have h1 : 0 ≤ x.ord (algebraMap k K c) := x.ord_nonneg_iff.2 (x.algebraMap_mem c)
  have h2 : 0 ≤ x.ord (algebraMap k K c⁻¹) := x.ord_nonneg_iff.2 (x.algebraMap_mem c⁻¹)
  rw [map_inv₀, ord_inv] at h2
  omega

theorem poleOrder_nonneg (z : K) : 0 ≤ x.poleOrder z := le_max_left _ _

/-- The pole order vanishes exactly at the regular elements. -/
theorem poleOrder_eq_zero_iff {z : K} : x.poleOrder z = 0 ↔ z ∈ x.ring := by
  rw [← ord_nonneg_iff, poleOrder]
  omega

/-- At a pole the pole order is minus the order. -/
theorem poleOrder_of_notMem {z : K} (h : z ∉ x.ring) :
    x.poleOrder z = -x.ord z ∧ x.ord z < 0 := by
  rw [← ord_nonneg_iff, not_le] at h
  refine ⟨?_, h⟩
  rw [poleOrder]
  omega

end AlgebraicSet.Place
