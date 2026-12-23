import Canon.Algebra.Homology.MatrixFactorization.Arc
import Canon.Algebra.Homology.MatrixFactorization.ArcFactorization
import Canon.Algebra.Homology.MatrixFactorization.KoszulFactorization
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.MvPowerSeries.Basic

namespace Duplex

universe u

open CategoryTheory

section ArcFactorization

variable {A : Type u} [CommRing A]

/-- The second map of `L^x_y` is multiplication by `x - y`, for every `n`. -/
theorem arcFactorization_d₁_apply (n : ℕ) (x y a : A) :
    (arcFactorization n x y).d₁ a = (x - y) * a :=
  rfl

/-- For `n = 0` (`w = t`) the divided difference is `1`: the first map is the identity. -/
theorem arcFactorization_zero_d₀_apply (x y a : A) : (arcFactorization 0 x y).d₀ a = a :=
  show (∑ i ∈ Finset.range 1, x ^ (0 - i) * y ^ i) * a = a by simp

/-- For `n = 1` (`w = t²`) the first map is multiplication by `π_xy = x + y`. -/
theorem arcFactorization_one_d₀_apply (x y a : A) :
    (arcFactorization 1 x y).d₀ a = (x + y) * a :=
  show (∑ i ∈ Finset.range 2, x ^ (1 - i) * y ^ i) * a = (x + y) * a by
    simp [Finset.sum_range_succ]

/-- For `n = 2` (`w = t³`) the first map is multiplication by `π_xy = x² + x y + y²`. -/
theorem arcFactorization_two_d₀_apply (x y a : A) :
    (arcFactorization 2 x y).d₀ a = (x ^ 2 + x * y + y ^ 2) * a :=
  show (∑ i ∈ Finset.range 3, x ^ (2 - i) * y ^ i) * a = (x ^ 2 + x * y + y ^ 2) * a by
    simp [Finset.sum_range_succ]

/-- Over `ℤ` with `x = 3`, `y = 1`: `π_xy` is `1`, `4 = 3 + 1`, `13 = 9 + 3 + 1` for `n = 0, 1, 2`,
and the second map is multiplication by `2 = 3 - 1`. -/
theorem arcFactorization_int :
    (arcFactorization 0 (3 : ℤ) 1).d₀ (1 : ℤ) = 1 ∧ (arcFactorization 1 (3 : ℤ) 1).d₀ (1 : ℤ) = 4 ∧
      (arcFactorization 2 (3 : ℤ) 1).d₀ (1 : ℤ) = 13 ∧
        (arcFactorization 2 (3 : ℤ) 1).d₁ (1 : ℤ) = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [arcFactorization_zero_d₀_apply]
  · rw [arcFactorization_one_d₀_apply]; norm_num
  · rw [arcFactorization_two_d₀_apply]; norm_num
  · rw [arcFactorization_d₁_apply]; norm_num

/-- Both composites of the two maps of `L^x_y` are multiplication by `x^{n+1} - y^{n+1}`. -/
theorem arcFactorization_d_comp_d_apply (n : ℕ) (x y a : A) :
    (arcFactorization n x y).d₁ ((arcFactorization n x y).d₀ a) =
        (x ^ (n + 1) - y ^ (n + 1)) * a ∧
      (arcFactorization n x y).d₀ ((arcFactorization n x y).d₁ a) =
        (x ^ (n + 1) - y ^ (n + 1)) * a :=
  ⟨LinearMap.congr_fun (arcFactorization n x y).d₁_comp_d₀ a,
    LinearMap.congr_fun (arcFactorization n x y).d₀_comp_d₁ a⟩

/-- The first map of `L^x_y` is multiplication by the quotient `(x^{n+1} - y^{n+1}) / (x - y)`:
if `x - y` is not a zero divisor, any `c` with `c (x - y) = x^{n+1} - y^{n+1}` is the image of
`1`. -/
theorem arcFactorization_d₀_one_eq_of_mul_sub (n : ℕ) (x y c : A)
    (hxy : ∀ a : A, a * (x - y) = 0 → a = 0) (hc : c * (x - y) = x ^ (n + 1) - y ^ (n + 1)) :
    (arcFactorization n x y).d₀ (1 : A) = c := by
  have h : (arcFactorization n x y).d₀ (1 : A) * (x - y) = x ^ (n + 1) - y ^ (n + 1) := by
    have h1 := (arcFactorization_d_comp_d_apply n x y 1).1
    rw [arcFactorization_d₁_apply, mul_one] at h1
    rw [mul_comm]; exact h1
  exact sub_eq_zero.1 (hxy _ (by rw [sub_mul, h, hc, sub_self]))

/-- Exchanging the two marks: `L^y_x` has the same first map as `L^x_y` (`π_yx = π_xy`) and the
opposite second map. -/
theorem arcFactorization_swap (n : ℕ) (x y : A) :
    (arcFactorization n y x).d₀ = (arcFactorization n x y).d₀ ∧
      (arcFactorization n y x).d₁ = -(arcFactorization n x y).d₁ := by
  refine ⟨?_, LinearMap.ext fun a => ?_⟩
  · have h : ∑ i ∈ Finset.range (n + 1), y ^ (n - i) * x ^ i =
        ∑ i ∈ Finset.range (n + 1), x ^ (n - i) * y ^ i := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [Nat.add_sub_cancel, Nat.sub_sub_self hi', mul_comm]
    exact congrArg (LinearMap.mulLeft A) h
  · show (y - x) * a = -((x - y) * a)
    ring

/-- Two duplexes on the same modules with the same maps are equal. -/
theorem mk_congr {w : A} {X₀ X₁ : ModuleCat.{u} A} {d₀ d₀' : X₀ →ₗ[A] X₁}
    {d₁ d₁' : X₁ →ₗ[A] X₀} (h₀ : d₀ = d₀') (h₁ : d₁ = d₁') (p : d₁ ∘ₗ d₀ = w • LinearMap.id)
    (q : d₀ ∘ₗ d₁ = w • LinearMap.id) (p' : d₁' ∘ₗ d₀' = w • LinearMap.id)
    (q' : d₀' ∘ₗ d₁' = w • LinearMap.id) :
    (⟨X₀, X₁, d₀, d₁, p, q⟩ : Duplex.{u} A w) = ⟨X₀, X₁, d₀', d₁', p', q'⟩ := by
  subst h₀ h₁
  rfl

/-- The sum `x^n + x^{n-1} y + ⋯ + y^n` satisfies the recursion `π₀ = 1`,
`π_{n+1} = x π_n + y^{n+1}` by which `KhovanovRozansky.divDiffPow` is defined. -/
theorem sum_pow_mul_pow_eq_divDiffPow (n : ℕ) (x y : A) :
    ∑ i ∈ Finset.range (n + 1), x ^ (n - i) * y ^ i = KhovanovRozansky.divDiffPow x y n := by
  induction n with
  | zero => simp [KhovanovRozansky.divDiffPow]
  | succ n ih =>
    rw [Finset.sum_range_succ, KhovanovRozansky.divDiffPow, ← ih, Finset.mul_sum, Nat.sub_self,
      pow_zero, one_mul]
    refine congrArg (· + y ^ (n + 1)) (Finset.sum_congr rfl fun i hi => ?_)
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [Nat.succ_sub hi', pow_succ]
    ring

/-- `L^x_y` is the rank-one factorization `{π_xy, x - y}`. -/
theorem arcFactorization_eq_rankOne (n : ℕ) (x y : A) :
    arcFactorization n x y =
      rankOne (∑ i ∈ Finset.range (n + 1), x ^ (n - i) * y ^ i) (x - y)
        (sum_pow_mul_pow_mul_sub n x y) :=
  mk_congr (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl) _ _ _ _

/-- For `n = 0` the factorization `L^x_y` is contractible: its identity is `0` up to homotopy. -/
theorem arcFactorization_zero_id_eq_zero (x y : A) :
    𝟙 ((Quotient.functor homotopic).obj (arcFactorization 0 x y)) = 0 := by
  rw [← (Quotient.functor homotopic).map_id, ← (Quotient.functor homotopic).map_zero,
    Quotient.functor_map_eq_iff]
  exact ⟨{ h₀ := 0, h₁ := (LinearMap.id : A →ₗ[A] A)
           eq₀ := LinearMap.ext fun a =>
             show a - 0 = (arcFactorization 0 x y).d₀ a + (x - y) * 0 by
               rw [arcFactorization_zero_d₀_apply, sub_zero, mul_zero, add_zero]
           eq₁ := LinearMap.ext fun a =>
             show a - 0 = 0 + (arcFactorization 0 x y).d₀ a by
               rw [arcFactorization_zero_d₀_apply, sub_zero]
               exact (zero_add a).symm }⟩

/-- For `n ≥ 1` the factorization `L^x_y` is not contractible as soon as some ring homomorphism to
a nontrivial ring sends `x` and `y` to `0`: a homotopy from the identity to `0` would write `1`
as `π_xy h(1) + (x - y) h'(1)`, which that homomorphism sends to `0`. -/
theorem arcFactorization_succ_id_ne_zero {K : Type u} [CommRing K] [Nontrivial K] (n : ℕ)
    (x y : A) (c : A →+* K) (hx : c x = 0) (hy : c y = 0) :
    𝟙 ((Quotient.functor homotopic).obj (arcFactorization (n + 1) x y)) ≠ 0 := by
  intro h
  rw [← (Quotient.functor homotopic).map_id, ← (Quotient.functor homotopic).map_zero,
    Quotient.functor_map_eq_iff] at h
  obtain ⟨H⟩ := h
  set π : A := ∑ i ∈ Finset.range (n + 1 + 1), x ^ (n + 1 - i) * y ^ i with hπ
  have e : (1 : A) - 0 = H.h₁ (π * 1) + (x - y) * H.h₀ (1 : A) := LinearMap.congr_fun H.eq₀ 1
  have hs : H.h₁ (π * 1) = π * H.h₁ (1 : A) := H.h₁.map_smul π (1 : A)
  have hcπ : c π = 0 := by
    rw [hπ, map_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [map_mul, map_pow, map_pow, hx, hy]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [Nat.sub_zero, zero_pow (Nat.succ_ne_zero n), zero_mul]
    · rw [zero_pow hi0.ne', mul_zero]
  rw [hs] at e
  have e' := congrArg c e
  simp [hcπ, hx, hy] at e'

end ArcFactorization

section PowerSeries

open MvPowerSeries

/-- The source's arc factorization: over `ℚ⟦x, y⟧` both modules of `L^x_y` are free of rank
one. -/
theorem arcFactorization_powerSeries_finrank (n : ℕ) :
    Module.finrank (MvPowerSeries (Fin 2) ℚ)
        (arcFactorization n (X 0 : MvPowerSeries (Fin 2) ℚ) (X 1)).X₀ = 1 ∧
      Module.finrank (MvPowerSeries (Fin 2) ℚ)
        (arcFactorization n (X 0 : MvPowerSeries (Fin 2) ℚ) (X 1)).X₁ = 1 :=
  ⟨Module.finrank_self _, Module.finrank_self _⟩

/-- Over `ℚ⟦x, y⟧` the potential `x^{n+1} - y^{n+1}` of `L^x_y` is not `0`. -/
theorem pow_sub_pow_powerSeries_ne_zero (n : ℕ) :
    (X 0 : MvPowerSeries (Fin 2) ℚ) ^ (n + 1) - X 1 ^ (n + 1) ≠ 0 := by
  intro h
  have h1 := congrArg (coeff (R := ℚ) (Finsupp.single (0 : Fin 2) (n + 1))) h
  rw [map_sub, coeff_X_pow, coeff_X_pow, if_pos rfl, if_neg, sub_zero, map_zero] at h1
  · exact one_ne_zero h1
  · intro h2
    have h3 := DFunLike.congr_fun h2 (0 : Fin 2)
    simp at h3

/-- Over `ℚ⟦x, y⟧` and for `n = 1` the two maps of `L^x_y` are multiplication by `x + y` and by
`x - y`, and they are different. -/
theorem arcFactorization_powerSeries_one :
    (arcFactorization 1 (X 0 : MvPowerSeries (Fin 2) ℚ) (X 1)).d₀
        (1 : MvPowerSeries (Fin 2) ℚ) = X 0 + X 1 ∧
      (arcFactorization 1 (X 0 : MvPowerSeries (Fin 2) ℚ) (X 1)).d₁
        (1 : MvPowerSeries (Fin 2) ℚ) = X 0 - X 1 ∧
      (X 0 + X 1 : MvPowerSeries (Fin 2) ℚ) ≠ X 0 - X 1 := by
  refine ⟨by rw [arcFactorization_one_d₀_apply, mul_one],
    by rw [arcFactorization_d₁_apply, mul_one], fun h => ?_⟩
  have h1 := congrArg (coeff (R := ℚ) (Finsupp.single (1 : Fin 2) 1)) h
  rw [map_add, map_sub, coeff_X, coeff_X, if_neg, if_pos rfl] at h1
  · norm_num at h1
  · intro h2
    have h3 := DFunLike.congr_fun h2 (1 : Fin 2)
    simp at h3

/-- Over `ℚ⟦x, y⟧` and for `n ≥ 1` the factorization `L^x_y` is not contractible. -/
theorem arcFactorization_powerSeries_id_ne_zero (n : ℕ) :
    𝟙 ((Quotient.functor homotopic).obj
      (arcFactorization (n + 1) (X 0 : MvPowerSeries (Fin 2) ℚ) (X 1))) ≠ 0 :=
  arcFactorization_succ_id_ne_zero n _ _ (constantCoeff (σ := Fin 2) (R := ℚ))
    (constantCoeff_X 0) (constantCoeff_X 1)

end PowerSeries

end Duplex
