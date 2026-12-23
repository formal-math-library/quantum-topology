/-
Tests for the ring of formal power series with complex coefficients.
-/
import Canon.Hadic.ComplexPowerSeries
import Canon.Hadic.FormalSeries
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Tests for `Hadic.ComplexPowerSeries`

* The elements are all sequences of complex numbers: taking coefficients is a bijection onto
  the set of all such sequences (`bijective_coeff`).
* The operations: sums are coefficientwise (`coeff_add`), products are Cauchy products
  (`coeff_mul`), the variable `h` has the single non-zero coefficient `1` in degree `1`
  (`coeff_X`), and a complex number is the constant series (`coeff_algebraMap`).
* Values: `(1 + h)² = 1 + 2h + h²` (`one_add_X_sq`), and `1 - h` times the series with all
  coefficients `1` is `1` (`one_sub_X_mul_geom`), so `1 - h` is invertible although its
  inverse has infinitely many non-zero coefficients.
* The ring is local (`isLocalRing`), its maximal ideal is `(h)` (`maximalIdeal_eq`), which is
  `h · ℂ[[h]]` (`span_X_eq_range`) and consists of the series with constant coefficient `0`
  (`mem_span_X_iff`); a series is invertible exactly when its constant coefficient is not `0`
  (`isUnit_iff`).
* Things that fail: `h` is not invertible (`not_isUnit_X`), so the ring is not a field
  (`not_isField`), as the ring of Laurent series would be.
* The coefficients are complex: `-1` is a square (`exists_sq_eq_neg_one`), as it would not be
  with real coefficients.
* The library's ring `Hadic.FormalSeries S` of power series in `h` over any ring `S` gives this
  ring back at `S = ℂ`, coefficient by coefficient (`exists_ringEquiv_formalSeries`).
-/

namespace Hadic.ComplexPowerSeriesSanity

open PowerSeries

/-- A series is the sequence of its coefficients: taking coefficients is a bijection from
`ℂ[[h]]` onto the set of all sequences of complex numbers. -/
theorem bijective_coeff :
    Function.Bijective fun (x : ComplexPowerSeries) (n : ℕ) => coeff n x :=
  ⟨fun _ _ h => PowerSeries.ext fun n => congrFun h n,
    fun a => ⟨PowerSeries.mk a, funext fun n => coeff_mk n a⟩⟩

/-- Sums are taken coefficient by coefficient. -/
theorem coeff_add (x y : ComplexPowerSeries) (n : ℕ) :
    coeff n (x + y) = coeff n x + coeff n y :=
  map_add _ x y

/-- The `n`-th coefficient of a product is the sum of the products `aᵢ bⱼ` over the pairs
`(i, j)` with `i + j = n`. -/
theorem coeff_mul (x y : ComplexPowerSeries) (n : ℕ) :
    coeff n (x * y) = ∑ p ∈ Finset.antidiagonal n, coeff p.1 x * coeff p.2 y :=
  PowerSeries.coeff_mul n x y

/-- The variable `h` is the series whose only non-zero coefficient is the coefficient `1` in
degree `1`. -/
theorem coeff_X (n : ℕ) : coeff n (X : ComplexPowerSeries) = if n = 1 then 1 else 0 :=
  PowerSeries.coeff_X n

/-- The algebra structure over `ℂ` takes a complex number `z` to the constant series `z`. -/
theorem coeff_algebraMap (z : ℂ) (n : ℕ) :
    coeff n (algebraMap ℂ ComplexPowerSeries z) = if n = 0 then z else 0 := by
  rw [PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, coeff_C]

/-- `(1 + h)² = 1 + 2h + h²`. -/
theorem one_add_X_sq :
    ((1 + X) * (1 + X) : ComplexPowerSeries) = 1 + C 2 * X + X * X := by
  have h2 : (C 2 : ComplexPowerSeries) = 2 := map_ofNat C 2
  rw [h2]
  ring

/-- `1 - h` times the series `1 + h + h² + ⋯` with all coefficients `1` is `1`. -/
theorem one_sub_X_mul_geom :
    ((1 - X) * PowerSeries.mk fun _ => (1 : ℂ) : ComplexPowerSeries) = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_mk, coeff_one]
  cases n with
  | zero => rw [coeff_zero_X_mul, sub_zero, if_pos rfl]
  | succ n => rw [coeff_succ_X_mul, coeff_mk, sub_self, if_neg (Nat.succ_ne_zero n)]

/-- The ring `ℂ[[h]]` is local. -/
theorem isLocalRing : IsLocalRing ComplexPowerSeries :=
  inferInstance

/-- The maximal ideal of `ℂ[[h]]` is the principal ideal `(h)`. -/
theorem maximalIdeal_eq : IsLocalRing.maximalIdeal ComplexPowerSeries = Ideal.span {X} :=
  maximalIdeal_eq_span_X

/-- The ideal `(h)` is the set `h · ℂ[[h]]` of multiples of `h`. -/
theorem span_X_eq_range :
    (Ideal.span {(X : ComplexPowerSeries)} : Set ComplexPowerSeries) =
      Set.range fun x : ComplexPowerSeries => X * x := by
  ext y
  simp [Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_right, eq_comm]

/-- The ideal `(h)` consists of the series whose constant coefficient is `0`. -/
theorem mem_span_X_iff (x : ComplexPowerSeries) :
    x ∈ Ideal.span {(X : ComplexPowerSeries)} ↔ coeff 0 x = 0 := by
  rw [Ideal.mem_span_singleton, X_dvd_iff, coeff_zero_eq_constantCoeff_apply]

/-- A series is invertible exactly when its constant coefficient is not `0`. -/
theorem isUnit_iff (x : ComplexPowerSeries) : IsUnit x ↔ coeff 0 x ≠ 0 := by
  rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero, coeff_zero_eq_constantCoeff_apply]

/-- The variable `h` is not invertible. -/
theorem not_isUnit_X : ¬ IsUnit (X : ComplexPowerSeries) := by
  rw [isUnit_iff, coeff_zero_X]
  exact fun h => h rfl

/-- The ring `ℂ[[h]]` is not a field. -/
theorem not_isField : ¬ IsField ComplexPowerSeries := fun h => by
  obtain ⟨y, hy⟩ := h.mul_inv_cancel (X_ne_zero : (X : ComplexPowerSeries) ≠ 0)
  exact not_isUnit_X (IsUnit.of_mul_eq_one y hy)

/-- In `ℂ[[h]]` the element `-1` is a square. -/
theorem exists_sq_eq_neg_one : ∃ x : ComplexPowerSeries, x * x = -1 :=
  ⟨C Complex.I, by rw [← map_mul, Complex.I_mul_I, map_neg, map_one]⟩

/-- The ring `Hadic.FormalSeries ℂ` of power series in `h` over the complex numbers is this
ring: there is a ring isomorphism between the two that keeps every coefficient. -/
theorem exists_ringEquiv_formalSeries :
    ∃ e : Hadic.FormalSeries ℂ ≃+* ComplexPowerSeries, ∀ (x : Hadic.FormalSeries ℂ) (n : ℕ),
      coeff n (e x) = coeff n (Hadic.FormalSeries.toPowerSeries x) :=
  ⟨Hadic.FormalSeries.toPowerSeries, fun _ _ => rfl⟩

end Hadic.ComplexPowerSeriesSanity
