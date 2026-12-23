import Canon.AlgebraicGeometry.RanSpace.DScheme
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Modes of a commutative vertex algebra in a commutative topological algebra

For the vertex algebra of a commutative algebra with a derivation the commutator formula and the
formula for the normally ordered product of the modes in a commutative topological algebra say no more
than that the generating series are multiplied. Laurent series at a point and at infinity are examples.
-/

noncomputable section

namespace ComplementaryLemmas.CommutativeModes

open VertexOperator

section Formulas

variable {k A U : Type*} [CommRing k] [Algebra ℚ k] [CommRing A] [Algebra k A] [CommRing U]
  (T : Derivation k A A)

/-- The nonnegative modes of a commutative vertex algebra vanish. -/
theorem ncoeff_of_nonneg (a : A) {n : ℤ} (hn : 0 ≤ n) : (T.vertexAlgebra.Y a)[[n]] = 0 := by
  change (T.vertexOperator a)[[n]] = 0
  refine (ncoeff_of_coeff _ _ n).trans (if_neg ?_)
  omega

/-- The mode of degree `-1` is the multiplication. -/
theorem ncoeff_neg_one (a b : A) : ((T.vertexAlgebra.Y a)[[-1]]) b = a * b := by
  change ((T.vertexOperator a)[[-1]]) b = a * b
  have h : (T.vertexOperator a)[[-1]] = _ := ncoeff_of_coeff _ _ (-1)
  rw [h]
  simp

/-- In a commutative ring the commutator formula holds for all modes. -/
theorem lie_mode [Module k U] (mode : A →ₗ[k] ℤ → U) (a b : A) (m n : ℤ) :
    mode a m * mode b n - mode b n * mode a m = ∑ᶠ j : ℕ, Ring.choose m j •
      mode (((T.vertexAlgebra.Y a)[[j]]) b) (m + n - j) := by
  rw [mul_comm, sub_self]
  refine (finsum_eq_zero_of_forall_eq_zero fun j => ?_).symm
  rw [ncoeff_of_nonneg T a (Int.natCast_nonneg j), LinearMap.zero_apply, map_zero, Pi.zero_apply,
    smul_zero]

/-- If the modes of a product are the coefficients of the product of the series, the formula for the
normally ordered product holds. -/
theorem mode_normalOrder [TopologicalSpace U] [ContinuousAdd U] [Module k U] (mode : A →ₗ[k] ℤ → U)
    (a b : A) (n : ℤ) (h : HasSum (fun i : ℤ => mode a i * mode b (n - 1 - i)) (mode (a * b) n)) :
    HasSum (fun j : ℕ => mode a (-1 - j) * mode b (n + j) + mode b (n - 1 - j) * mode a j)
      (mode (((T.vertexAlgebra.Y a)[[-1]]) b) n) := by
  rw [ncoeff_neg_one]
  refine h.nat_add_neg_add_one.congr_fun fun j => ?_
  rw [add_comm, mul_comm (mode b _)]
  congr 3 <;> ring_nf

end Formulas

section Flow

variable {k A : Type*} [CommRing k] [Algebra ℚ k] [CommRing A] [Algebra k A] (T : Derivation k A A)

/-- The series `e^{wT} a = Σ (Tⁿ a / n!) wⁿ`. -/
def flowSeries (a : A) : PowerSeries A :=
  .mk fun n => algebraMap ℚ k (n.factorial : ℚ)⁻¹ • (T^[n]) a

theorem coeff_flowSeries (a : A) (n : ℕ) : PowerSeries.coeff n (flowSeries T a) =
    algebraMap ℚ k (n.factorial : ℚ)⁻¹ • (T^[n]) a := PowerSeries.coeff_mk ..

theorem flowSeries_add (a b : A) : flowSeries T (a + b) = flowSeries T a + flowSeries T b := by
  ext n
  rw [map_add, coeff_flowSeries, coeff_flowSeries, coeff_flowSeries, ← smul_add, iterate_map_add]

/-- Positive integers are invertible in an algebra over a `ℚ`-algebra. -/
theorem isUnit_natCast_succ (k A : Type*) [CommRing k] [Algebra ℚ k] [CommRing A] [Algebra k A]
    (n : ℕ) : IsUnit ((n : A) + 1) := by
  have h : IsUnit ((n : ℚ) + 1) := (by positivity : (0 : ℚ) < n + 1).ne'.isUnit
  simpa using (h.map (algebraMap ℚ k)).map (algebraMap k A)

/-- Over a `ℚ`-algebra one can divide by nonzero integers. -/
theorem inv_smul_zsmul (k : Type*) {M : Type*} [CommRing k] [Algebra ℚ k] [AddCommGroup M]
    [Module k M] {n : ℤ} (hn : n ≠ 0) (x : M) : algebraMap ℚ k (n : ℚ)⁻¹ • n • x = x := by
  rw [← Int.cast_smul_eq_zsmul k, smul_smul, ← map_intCast (algebraMap ℚ k), ← map_mul,
    inv_mul_cancel₀ (Int.cast_ne_zero.2 hn), map_one, one_smul]

/-- Modules over a `ℚ`-algebra have no torsion. -/
theorem eq_zero_of_zsmul_eq_zero (k : Type*) {M : Type*} [CommRing k] [Algebra ℚ k] [AddCommGroup M]
    [Module k M] {n : ℤ} (hn : n ≠ 0) {x : M} (h : n • x = 0) : x = 0 := by
  rw [← inv_smul_zsmul k hn x, h, smul_zero]

/-- The derivative of `e^{wT} a` is `e^{wT} (T a)`. -/
theorem derivative_flowSeries (a : A) :
    PowerSeries.derivative A (flowSeries T a) = flowSeries T (T a) := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_flowSeries, coeff_flowSeries, Function.iterate_succ_apply,
    mul_comm, ← Nat.cast_succ, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    ← map_natCast (algebraMap ℚ k), ← map_mul, Nat.factorial_succ, Nat.cast_mul, mul_inv,
    mul_inv_cancel_left₀ (by positivity)]

/-- `e^{wT}` is multiplicative. -/
theorem flowSeries_mul (a b : A) : flowSeries T (a * b) = flowSeries T a * flowSeries T b := by
  ext n
  induction n generalizing a b with
  | zero =>
    rw [PowerSeries.coeff_mul]
    simp [-PowerSeries.coeff_zero_eq_constantCoeff, coeff_flowSeries]
  | succ n ih =>
    refine (isUnit_natCast_succ k A n).mul_right_cancel ?_
    rw [← PowerSeries.coeff_derivative, ← PowerSeries.coeff_derivative, derivative_flowSeries,
      Derivation.leibniz, Derivation.leibniz, derivative_flowSeries, derivative_flowSeries,
      flowSeries_add, map_add, map_add, smul_eq_mul, smul_eq_mul, ih, ih, smul_eq_mul, smul_eq_mul]

end Flow

section Laurent

variable {R : Type*} [CommRing R]

/-- The coefficients of a product of Laurent series are finite sums. -/
theorem hasSum_coeff_mul [TopologicalSpace R] (f g : LaurentSeries R) (m : ℤ) :
    HasSum (fun i : ℤ => f.coeff i * g.coeff (m - i)) ((f * g).coeff m) := by
  classical
  let s := Finset.antidiagonal f.isPWO_support g.isPWO_support m
  have h : (f * g).coeff m = ∑ i ∈ s.image Prod.fst, f.coeff i * g.coeff (m - i) := by
    rw [Finset.sum_image, HahnSeries.coeff_mul]
    · refine Finset.sum_congr rfl fun ij hij => ?_
      rw [← (Finset.mem_antidiagonal.1 hij).2.2, add_sub_cancel_left]
    · intro x hx y hy hxy
      have hx := (Finset.mem_antidiagonal.1 hx).2.2
      have hy := (Finset.mem_antidiagonal.1 hy).2.2
      exact Prod.ext hxy (add_left_cancel (a := x.1) (by rw [hx, hxy, hy]))
  rw [h]
  refine hasSum_sum_of_ne_finset_zero fun i hi => by_contra fun h0 => hi ?_
  refine Finset.mem_image.2 ⟨(i, m - i), Finset.mem_antidiagonal.2 ⟨?_, ?_, ?_⟩, rfl⟩
  · exact left_ne_zero_of_mul h0
  · exact right_ne_zero_of_mul h0
  · exact add_sub_cancel ..

/-- The coefficients of the derivative of a power series, at all integers. -/
theorem coeff_coe_derivative (f : PowerSeries R) (n : ℤ) :
    ((PowerSeries.derivative R f : PowerSeries R) : LaurentSeries R).coeff n =
      (n + 1) • (f : LaurentSeries R).coeff (n + 1) := by
  rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  rcases lt_trichotomy n (-1) with h | rfl | h
  · rw [if_pos (by omega), if_pos (by omega), smul_zero]
  · simp
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
    rw [if_neg (by omega), if_neg (by omega), PowerSeries.coeff_derivative, zsmul_eq_mul, mul_comm]
    norm_cast

end Laurent

/-- A ring with the discrete uniform structure. -/
def DiscreteRing (A : Type*) : Type _ := A

namespace DiscreteRing

instance (A : Type*) [CommRing A] : CommRing (DiscreteRing A) := inferInstanceAs (CommRing A)

instance (k A : Type*) [CommRing k] [CommRing A] [Algebra k A] : Algebra k (DiscreteRing A) :=
  inferInstanceAs (Algebra k A)

instance (A : Type*) : UniformSpace (DiscreteRing A) := ⊥

instance (A : Type*) : DiscreteUniformity (DiscreteRing A) := ⟨rfl⟩

/-- An algebra map as a map between the discrete rings. -/
def map {k A B : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (φ : A →ₐ[k] B) : DiscreteRing A →ₐ[k] DiscreteRing B := φ

end DiscreteRing

/-! ### The modes on the disc -/

section Disc

variable {k A : Type*} [CommRing k] [Algebra ℚ k] [CommRing A] [Algebra k A] (T : Derivation k A A)

/-- The modes of the series `e^{wT} a = Σ a_{(n)} w^{-n-1}`: `a_{(-n-1)} = Tⁿ a / n!` for `n ≥ 0`, and
the others are zero. -/
def discMode : A →ₗ[k] ℤ → DiscreteRing A where
  toFun a n := (flowSeries T a : LaurentSeries A).coeff (-n - 1)
  map_add' a b := by
    refine funext fun n => ?_
    rw [flowSeries_add, PowerSeries.coe_add]
    rfl
  map_smul' c a := by
    have h : flowSeries T (c • a) = c • flowSeries T a := by
      ext n
      have hT : (T^[n]) (c • a) = c • (T^[n]) a := by
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply', ih, T.map_smul, Function.iterate_succ_apply']
      rw [coeff_flowSeries, hT, smul_comm, ← coeff_flowSeries]
      rfl
    refine funext fun n => ?_
    rw [h, PowerSeries.coe_smul]
    rfl

theorem discMode_of_nonneg (a : A) {n : ℤ} (hn : 0 ≤ n) : discMode T a n = 0 :=
  (PowerSeries.coeff_coe ..).trans (if_pos (by omega))

theorem discMode_neg (a : A) (n : ℕ) :
    discMode T a (-n - 1) = algebraMap ℚ k (n.factorial : ℚ)⁻¹ • (T^[n]) a := by
  rw [← coeff_flowSeries]
  change (flowSeries T a : LaurentSeries A).coeff (-(-n - 1) - 1) = _
  rw [show -(-(n : ℤ) - 1) - 1 = n by ring, PowerSeries.coeff_coe, if_neg (by omega),
    Int.natAbs_natCast]

theorem discMode_neg_one (a : A) : discMode T a (-1) = a := by
  simpa using discMode_neg T a 0

theorem discMode_vacuum (n : ℤ) : discMode T 1 n = if n = -1 then 1 else 0 := by
  rcases le_or_gt 0 n with hn | hn
  · rw [discMode_of_nonneg T 1 hn, if_neg (by omega)]
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = -(j : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
    rw [discMode_neg]
    cases j with
    | zero => simp; rfl
    | succ j =>
      rw [Function.iterate_succ_apply, T.map_one_eq_zero, iterate_map_zero, smul_zero,
        if_neg (by omega)]
      rfl

theorem discMode_translation (a : A) (n : ℤ) : discMode T (T a) n = -n • discMode T a (n - 1) := by
  change (flowSeries T (T a) : LaurentSeries A).coeff (-n - 1) =
    -n • (flowSeries T a : LaurentSeries A).coeff (-(n - 1) - 1)
  rw [← derivative_flowSeries, coeff_coe_derivative]
  congr 2 <;> ring_nf

theorem hasSum_discMode (a b : A) (n : ℤ) :
    HasSum (fun i : ℤ => discMode T a i * discMode T b (n - 1 - i)) (discMode T (a * b) n) := by
  have h := hasSum_coeff_mul (R := DiscreteRing A) (flowSeries T a : LaurentSeries A)
    (flowSeries T b : LaurentSeries A) (-n - 1)
  rw [← (Equiv.subLeft (-1 : ℤ)).hasSum_iff] at h
  have e : discMode T (a * b) n =
      ((flowSeries T a : LaurentSeries A) * (flowSeries T b : LaurentSeries A)).coeff (-n - 1) := by
    rw [← PowerSeries.coe_mul, ← flowSeries_mul]
    rfl
  rw [e]
  refine h.congr_fun fun i => ?_
  change (flowSeries T a : LaurentSeries A).coeff (-i - 1) *
    (flowSeries T b : LaurentSeries A).coeff (-(n - 1 - i) - 1) =
    (flowSeries T a : LaurentSeries A).coeff (-1 - i) *
    (flowSeries T b : LaurentSeries A).coeff (-n - 1 - (-1 - i))
  congr 2 <;> ring_nf

end Disc

/-! ### The modes of an expansion at infinity -/

section Infinity

/-- The series `1/(w - 1) = t/(1 - t)` in the coordinate `t = 1/w` at infinity. -/
def atInfinity : PowerSeries ℚ := .mk 1 - 1

/-- `t² d/dt (t/(1 - t)) = (t/(1 - t))²`. -/
theorem X_sq_mul_derivative_atInfinity :
    PowerSeries.X ^ 2 * PowerSeries.derivative ℚ atInfinity = atInfinity ^ 2 := by
  have h := PowerSeries.mk_one_mul_one_sub_eq_one ℚ
  have h1 := congrArg (PowerSeries.derivative ℚ) h
  rw [Derivation.leibniz, map_sub, PowerSeries.derivative_X, PowerSeries.derivative_one,
    smul_eq_mul, smul_eq_mul] at h1
  have h2 : PowerSeries.derivative ℚ atInfinity = PowerSeries.derivative ℚ (.mk 1) := by
    rw [atInfinity, map_sub, PowerSeries.derivative_one, sub_zero]
  rw [h2, atInfinity]
  set g : PowerSeries ℚ := .mk 1
  linear_combination (-PowerSeries.X ^ 2 * PowerSeries.derivative ℚ g -
    (PowerSeries.X * g + g - 1)) * h + PowerSeries.X ^ 2 * g * h1

/-- The derivation `-u² d/du` of the polynomial ring in `u`; it is `d/dw` for `u = 1/(w - 1)`. -/
def inverseDerivation : Derivation ℚ (Polynomial ℚ) (Polynomial ℚ) :=
  Polynomial.mkDerivation ℚ (-Polynomial.X ^ 2)

/-- The modes of the polynomials in `u = 1/(w - 1) = Σ w^{-n-1}`, expanded at infinity. -/
def infinityMode : Polynomial ℚ →ₗ[ℚ] ℤ → DiscreteRing ℚ where
  toFun p n := (Polynomial.aeval atInfinity p : LaurentSeries ℚ).coeff (n + 1)
  map_add' p q := by
    refine funext fun n => ?_
    rw [map_add, PowerSeries.coe_add]
    rfl
  map_smul' c p := by
    refine funext fun n => ?_
    rw [map_smul, PowerSeries.coe_smul]
    rfl

/-- All nonnegative modes of `u` are `1`. -/
theorem infinityMode_X (n : ℕ) : infinityMode .X n = 1 := by
  change (Polynomial.aeval atInfinity Polynomial.X : LaurentSeries ℚ).coeff (n + 1) = 1
  rw [Polynomial.aeval_X, ← Nat.cast_succ, PowerSeries.coeff_coe, if_neg (by omega),
    Int.natAbs_natCast, atInfinity, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one,
    if_neg n.succ_ne_zero, sub_zero]
  rfl

theorem infinityMode_vacuum (n : ℤ) : infinityMode 1 n = if n = -1 then 1 else 0 := by
  change (Polynomial.aeval atInfinity 1 : LaurentSeries ℚ).coeff (n + 1) = _
  rw [map_one, PowerSeries.coe_one, HahnSeries.coeff_one]
  split_ifs
  · rfl
  · omega
  · omega
  · rfl

theorem infinityMode_translation (p : Polynomial ℚ) (n : ℤ) :
    infinityMode (inverseDerivation p) n = -n • infinityMode p (n - 1) := by
  have h : Polynomial.aeval atInfinity (inverseDerivation p) =
      -(PowerSeries.X ^ 2 * PowerSeries.derivative ℚ (Polynomial.aeval atInfinity p)) := by
    rw [inverseDerivation, Polynomial.mkDerivation_apply, Derivation.map_aeval, smul_eq_mul,
      smul_eq_mul, map_mul, map_neg, map_pow, Polynomial.aeval_X, ← X_sq_mul_derivative_atInfinity]
    ring
  change (Polynomial.aeval atInfinity (inverseDerivation p) : LaurentSeries ℚ).coeff (n + 1) =
    -n • (Polynomial.aeval atInfinity p : LaurentSeries ℚ).coeff (n - 1 + 1)
  rw [h, PowerSeries.coe_neg, HahnSeries.coeff_neg, PowerSeries.coe_mul, PowerSeries.coe_pow,
    PowerSeries.coe_X, HahnSeries.single_pow, HahnSeries.coeff_single_mul, coeff_coe_derivative]
  simp
  ring_nf

theorem hasSum_infinityMode (p q : Polynomial ℚ) (n : ℤ) :
    HasSum (fun i : ℤ => infinityMode p i * infinityMode q (n - 1 - i)) (infinityMode (p * q) n) := by
  have h := hasSum_coeff_mul (R := DiscreteRing ℚ) (Polynomial.aeval atInfinity p : LaurentSeries ℚ)
    (Polynomial.aeval atInfinity q : LaurentSeries ℚ) (n + 1)
  rw [← (Equiv.addRight (1 : ℤ)).hasSum_iff] at h
  have e : infinityMode (p * q) n = ((Polynomial.aeval atInfinity p : LaurentSeries ℚ) *
      (Polynomial.aeval atInfinity q : LaurentSeries ℚ)).coeff (n + 1) := by
    rw [← PowerSeries.coe_mul, ← map_mul]
    rfl
  rw [e]
  refine h.congr_fun fun i => ?_
  change (Polynomial.aeval atInfinity p : LaurentSeries ℚ).coeff (i + 1) *
    (Polynomial.aeval atInfinity q : LaurentSeries ℚ).coeff (n - 1 - i + 1) =
    (Polynomial.aeval atInfinity p : LaurentSeries ℚ).coeff (i + 1) *
    (Polynomial.aeval atInfinity q : LaurentSeries ℚ).coeff (n + 1 - (i + 1))
  congr 2
  ring

end Infinity

end ComplementaryLemmas.CommutativeModes
