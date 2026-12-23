import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Taylor transport along nilpotent displacements

Let `M` be a module over `k[X]` with a `k`-linear operator `d` satisfying `[d, X] = 1`, let
`ψ : M → Q` be a `k`-linear map to an `A`-module on which `X` acts through `b : A`, and let `e`
be nilpotent in `A`. Then `m ↦ ∑ e^i / i! • ψ (d^i m)` is a finite sum on which `X` acts through
`b + e`. Transports compose additively in `e` and commute with semilinear maps. These are the
transition maps of the crystal of a module over the first Weyl algebra.
-/

noncomputable section

open Polynomial Finset

namespace DerivedGeometry.DeRhamLine

universe u v w z

variable {A : Type v} [CommRing A] [Algebra ℚ A]

/-- The divided power `e^i / i!`. -/
def dividedPow (e : A) (i : ℕ) : A := algebraMap ℚ A (i.factorial : ℚ)⁻¹ * e ^ i

@[simp]
theorem dividedPow_zero (e : A) : dividedPow e 0 = 1 := by simp [dividedPow]

/-- Divided powers vanish from the nilpotency class on. -/
theorem dividedPow_eq_zero {e : A} {n i : ℕ} (h : e ^ n = 0) (hi : n ≤ i) :
    dividedPow e i = 0 := by
  rw [dividedPow, pow_eq_zero_of_le hi h, mul_zero]

/-- `(i + 1) · e^(i+1)/(i+1)! = e · e^i/i!`. -/
theorem succ_mul_dividedPow (e : A) (i : ℕ) :
    ((i + 1 : ℕ) : A) * dividedPow e (i + 1) = e * dividedPow e i := by
  have h : ((i + 1 : ℕ) : A) * algebraMap ℚ A ((i + 1).factorial : ℚ)⁻¹ =
      algebraMap ℚ A (i.factorial : ℚ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ A), ← map_mul]
    congr 1
    have : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 i.factorial_ne_zero
    rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp
  rw [dividedPow, dividedPow, ← mul_assoc, h, pow_succ']
  ring

/-- The binomial theorem for divided powers. -/
theorem dividedPow_add (e e' : A) (n : ℕ) :
    dividedPow (e + e') n = ∑ i ∈ range (n + 1), dividedPow e i * dividedPow e' (n - i) := by
  rw [dividedPow, add_pow, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
  have h : algebraMap ℚ A (n.factorial : ℚ)⁻¹ * (n.choose i : A) =
      algebraMap ℚ A (i.factorial : ℚ)⁻¹ * algebraMap ℚ A ((n - i).factorial : ℚ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ A), ← map_mul, ← map_mul]
    congr 1
    have h₁ : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 i.factorial_ne_zero
    have h₂ : ((n - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (n - i).factorial_ne_zero
    have h₃ : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    have h₄ : (n.choose i : ℚ) * i.factorial * (n - i).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
    field_simp
    linear_combination h₄
  calc _ = (algebraMap ℚ A (n.factorial : ℚ)⁻¹ * (n.choose i : A)) *
        (e ^ i * e' ^ (n - i)) := by ring
    _ = _ := by rw [h, dividedPow, dividedPow]; ring

/-- Algebra maps commute with divided powers. -/
theorem map_dividedPow {A' : Type w} [CommRing A'] [Algebra ℚ A'] (f : A →+* A') (e : A) (i : ℕ) :
    f (dividedPow e i) = dividedPow (f e) i := by
  rw [dividedPow, dividedPow, map_mul, map_pow]
  exact congrArg (· * _) (DFunLike.congr_fun (RingHom.ext_rat (f.comp (algebraMap ℚ A)) (algebraMap ℚ A')) _)

variable {k : Type u} [CommRing k] [Algebra k A]
variable {M : Type z} [AddCommGroup M] [Module k M]
variable {Q : Type*} [AddCommGroup Q] [Module k Q] [Module A Q] [IsScalarTower k A Q]

/-- The Taylor transport `m ↦ ∑ e^i/i! • ψ (d^i m)` by a nilpotent `e`. -/
def taylor (d : Module.End k M) (e : A) (ψ : M →ₗ[k] Q) : M →ₗ[k] Q :=
  ∑ i ∈ range (nilpotencyClass e), dividedPow e i • ψ ∘ₗ (d ^ i)

/-- The transport can be computed with any range that kills the displacement. -/
theorem taylor_apply (d : Module.End k M) {e : A} {n : ℕ} (h : e ^ n = 0) (ψ : M →ₗ[k] Q)
    (m : M) : taylor d e ψ m = ∑ i ∈ range n, dividedPow e i • ψ ((d ^ i) m) := by
  have hle : nilpotencyClass e ≤ n := Nat.sInf_le h
  simp only [taylor, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  refine sum_subset (range_subset_range.2 hle) fun i _ hi => ?_
  have h0 : e ^ nilpotencyClass e = 0 := pow_nilpotencyClass ⟨n, h⟩
  rw [dividedPow_eq_zero h0 (not_lt.1 fun hlt => hi (mem_range.2 hlt)), zero_smul]

/-- Transport by zero does nothing. -/
theorem taylor_zero (d : Module.End k M) (ψ : M →ₗ[k] Q) : taylor d (0 : A) ψ = ψ := by
  ext m
  rw [taylor_apply d (pow_one (0 : A)) ψ m]
  simp

/-- Transports compose by adding displacements. -/
theorem taylor_taylor (d : Module.End k M) {e e' : A} (he : IsNilpotent e) (he' : IsNilpotent e')
    (ψ : M →ₗ[k] Q) : taylor d e' (taylor d e ψ) = taylor d (e + e') ψ := by
  obtain ⟨p, hp⟩ := he
  obtain ⟨q, hq⟩ := he'
  have hpq : (e + e') ^ (p + q) = 0 :=
    (Commute.all e e').add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero hp hq (by omega)
  ext m
  rw [taylor_apply d (pow_eq_zero_of_le (Nat.le_add_left q p) hq) _ m, taylor_apply d hpq ψ m]
  simp_rw [taylor_apply d hp ψ, smul_sum, smul_smul, ← Module.End.mul_apply, ← pow_add,
    dividedPow_add, sum_smul]
  have := sum_range_diag_flip (p + q)
    fun i j => (dividedPow e i * dividedPow e' j) • ψ ((d ^ (i + j)) m)
  have hlhs : ∀ n ∈ range (p + q), ∑ i ∈ range (n + 1),
      (dividedPow e i * dividedPow e' (n - i)) • ψ ((d ^ n) m) = ∑ i ∈ range (n + 1),
      (dividedPow e i * dividedPow e' (n - i)) • ψ ((d ^ (i + (n - i))) m) := fun n _ =>
    sum_congr rfl fun i hi => by rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hi))]
  rw [sum_congr rfl hlhs, this, sum_comm]
  refine (sum_subset (range_subset_range.2 (Nat.le_add_right p q)) ?_).trans ?_
  · intro i _ hi
    exact sum_eq_zero fun j _ => by
      rw [dividedPow_eq_zero hp (not_lt.1 fun h => hi (mem_range.2 h)), mul_zero, zero_smul]
  refine sum_congr rfl fun i hi => ?_
  refine Eq.symm ((sum_subset (range_subset_range.2 (Nat.sub_le _ _)) ?_).trans ?_)
  · intro j hj hj'
    rcases lt_or_ge j q with h | h
    · rw [dividedPow_eq_zero hp (by simp only [mem_range] at hj'; omega), zero_mul, zero_smul]
    · rw [dividedPow_eq_zero hq h, mul_zero, zero_smul]
  exact sum_congr rfl fun j _ => by rw [mul_comm]

/-- Semilinear maps commute with the transport. -/
theorem map_taylor {A' : Type w} [CommRing A'] [Algebra ℚ A'] [Algebra k A'] {Q' : Type*}
    [AddCommGroup Q'] [Module k Q'] [Module A' Q'] [IsScalarTower k A' Q'] (f : A →+* A')
    (h : Q →ₗ[k] Q') (hh : ∀ a x, h (a • x) = f a • h x) (d : Module.End k M) {e : A}
    (he : IsNilpotent e) (ψ : M →ₗ[k] Q) :
    h ∘ₗ taylor d e ψ = taylor d (f e) (h ∘ₗ ψ) := by
  obtain ⟨n, hn⟩ := he
  ext m
  rw [LinearMap.comp_apply, taylor_apply d hn, taylor_apply d (by rw [← map_pow, hn, map_zero]),
    map_sum]
  simp only [hh, map_dividedPow, LinearMap.comp_apply]

section Polynomial

variable [Module k[X] M] [IsScalarTower k k[X] M] {d : Module.End k M}

omit [IsScalarTower k k[X] M] in
/-- `[d, X] = 1` gives `[d^(i+1), X] = (i+1) d^i`. -/
theorem pow_succ_apply_X_smul (hd : ∀ m, d ((X : k[X]) • m) = (X : k[X]) • d m + m) (i : ℕ)
    (m : M) : (d ^ (i + 1)) ((X : k[X]) • m) =
      (X : k[X]) • (d ^ (i + 1)) m + (i + 1) • (d ^ i) m := by
  induction i with
  | zero => simp [hd]
  | succ i ih =>
    rw [pow_succ' d (i + 1), Module.End.mul_apply, ih, map_add, map_nsmul, hd,
      Module.End.mul_apply]
    rw [show d ((d ^ i) m) = (d ^ (i + 1)) m by rw [pow_succ', Module.End.mul_apply],
      succ_nsmul _ (i + 1)]
    abel

omit [Algebra ℚ A] in
/-- A map that turns `X` into `b` turns every polynomial into its value at `b`. -/
theorem map_smul_of_map_X_smul (ψ : M →ₗ[k] Q) (b : A)
    (hb : ∀ m, ψ ((X : k[X]) • m) = b • ψ m) (p : k[X]) (m : M) :
    ψ (p • m) = aeval b p • ψ m := by
  induction p using Polynomial.induction_on with
  | C c => rw [aeval_C, algebraMap_smul, ← Polynomial.algebraMap_eq, algebraMap_smul, map_smul]
  | add p q hp hq => rw [add_smul, map_add, map_add, add_smul, hp, hq]
  | monomial n c ih =>
    rw [pow_succ', mul_left_comm, mul_smul, hb, ih, smul_smul,
      show aeval b (X * (C c * X ^ n)) = b * aeval b (C c * X ^ n) by rw [map_mul, aeval_X]]

omit [IsScalarTower k k[X] M] in
/-- The transport by `e` moves the action of `X` from `b` to `b + e`. -/
theorem taylor_X_smul (hd : ∀ m, d ((X : k[X]) • m) = (X : k[X]) • d m + m) {e : A}
    (he : IsNilpotent e) (ψ : M →ₗ[k] Q) (b : A) (hb : ∀ m, ψ ((X : k[X]) • m) = b • ψ m)
    (m : M) : taylor d e ψ ((X : k[X]) • m) = (b + e) • taylor d e ψ m := by
  obtain ⟨n, hn⟩ := he
  have hn' : e ^ (n + 1) = 0 := by rw [pow_succ, hn, zero_mul]
  have hpad : taylor d e ψ m = ∑ i ∈ range (n + 1), dividedPow e i • ψ ((d ^ i) m) :=
    taylor_apply d hn' ψ m
  have hterm : ∀ i ∈ range n, dividedPow e (i + 1) • ψ ((d ^ (i + 1)) ((X : k[X]) • m)) =
      b • (dividedPow e (i + 1) • ψ ((d ^ (i + 1)) m)) +
        e • (dividedPow e i • ψ ((d ^ i) m)) := fun i _ => by
    rw [pow_succ_apply_X_smul hd, map_add, map_nsmul, smul_add, hb, smul_smul, smul_smul,
      smul_smul, ← Nat.cast_smul_eq_nsmul A, smul_smul, ← succ_mul_dividedPow,
      mul_comm b, mul_comm ((i + 1 : ℕ) : A)]
  rw [taylor_apply d hn' ψ, sum_range_succ' _ n, sum_congr rfl hterm, sum_add_distrib,
    ← smul_sum, ← smul_sum, ← taylor_apply d hn ψ m, add_smul]
  conv_rhs => arg 1; rw [hpad, sum_range_succ' _ n, smul_add]
  simp only [pow_zero, Module.End.one_apply, hb, dividedPow_zero, one_smul]
  abel

/-- The transport by `e` moves the action of every polynomial from `b` to `b + e`. -/
theorem taylor_smul (hd : ∀ m, d ((X : k[X]) • m) = (X : k[X]) • d m + m) {e : A}
    (he : IsNilpotent e) (ψ : M →ₗ[k] Q) (b : A) (hb : ∀ m, ψ ((X : k[X]) • m) = b • ψ m)
    (p : k[X]) (m : M) : taylor d e ψ (p • m) = aeval (b + e) p • taylor d e ψ m :=
  map_smul_of_map_X_smul _ _ (taylor_X_smul hd he ψ b hb) p m

end Polynomial

end DerivedGeometry.DeRhamLine

end
