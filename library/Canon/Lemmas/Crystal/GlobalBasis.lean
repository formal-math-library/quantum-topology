/-
Scalars, the unit and the highest weight vector in the four conditions of a global basis.
-/
import Mathlib.Algebra.Polynomial.Reverse
import Canon.QuantumGroup.IntegralForm
import Canon.QuantumGroup.LusztigIntegralForm
import Canon.QuantumGroup.LusztigCanonicalBasis
import Canon.Crystal.Infinity
import Canon.Lemmas.Crystal.Infinity
import Canon.Lemmas.Crystal.HighestWeight
import Canon.Lemmas.Crystal.LusztigString
import Canon.Lemmas.QuantumGroup.IntegrableForm
import Canon.Lemmas.QuantumGroup.LaurentExpansion
import Canon.Lemmas.Crystal.InfinityImage
import Canon.Lemmas.Crystal.HighestWeightImage

/-!
# Scalar multiples in the conditions of a global basis

Kashiwara's lower global basis is cut out by four conditions: membership in the form over
`ℚ[q, q⁻¹]`, membership in the crystal lattice, invariance under the bar involution, and a class
modulo `q` in the crystal basis.  This file decides each of the four conditions for the scalar
multiples `a • 1` of the unit of the negative part `f`, with `a` in `ℚ(q)`:

* `a • 1` lies in the `S`-form if and only if `a ∈ S`;
* `a • 1` lies in `L(∞)` if and only if `a` is regular at `q = 0`;
* `a • 1` is fixed by the bar involution if and only if `a` is;
* the class of `a • 1` belongs to `B(∞)` if and only if `a ∈ 1 + q A₀`.

A Laurent polynomial in `q` that is fixed by the bar involution and lies in `1 + q A₀` is `1`.
-/

namespace QuantumGroup

open Polynomial

/-- The bar involution of `ℚ(q)` sends the polynomial `p(q)` to `p(q⁻¹)`. -/
theorem ratFuncBar_algebraMap (p : ℚ[X]) :
    ratFuncBar (algebraMap ℚ[X] (RatFunc ℚ) p) =
      eval₂ (RatFunc.C : ℚ →+* RatFunc ℚ) (RatFunc.X : RatFunc ℚ)⁻¹ p := by
  rw [ratFuncBar, RatFunc.liftRingHom_algebraMap]
  rfl

/-- The value at `q` of a polynomial over `ℚ`, formed with any ring homomorphism from `ℚ` to
`ℚ(q)`, is the polynomial seen as a rational function. -/
theorem eval₂_ratFunc_X (f : ℚ →+* RatFunc ℚ) (p : ℚ[X]) :
    eval₂ f (RatFunc.X : RatFunc ℚ) p = algebraMap ℚ[X] (RatFunc ℚ) p := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => rw [eval₂_add, map_add, hp, hr]
  | monomial n a =>
    rw [eval₂_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
      RatFunc.algebraMap_X, eq_ratCast f, eq_ratCast RatFunc.C]

/-- A polynomial in `q` that is fixed by the bar involution of `ℚ(q)` is constant. -/
theorem eq_C_of_ratFuncBar_algebraMap_eq {p : ℚ[X]}
    (h : ratFuncBar (algebraMap ℚ[X] (RatFunc ℚ) p) = algebraMap ℚ[X] (RatFunc ℚ) p) :
    p = C (p.coeff 0) := by
  by_cases hp : p = 0
  · rw [hp, coeff_zero, map_zero]
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  let _ : Invertible ((RatFunc.X : RatFunc ℚ)⁻¹) := invertibleOfNonzero (inv_ne_zero hX)
  have h1 := eval₂_reverse_mul_pow (RatFunc.C : ℚ →+* RatFunc ℚ) ((RatFunc.X : RatFunc ℚ)⁻¹) p
  rw [invOf_eq_inv, inv_inv, ← ratFuncBar_algebraMap, h, eval₂_ratFunc_X] at h1
  have h3 : p.reverse = p * X ^ p.natDegree := by
    apply RatFunc.algebraMap_injective ℚ
    rw [map_mul, map_pow, RatFunc.algebraMap_X, ← h1, mul_assoc, ← mul_pow,
      inv_mul_cancel₀ hX, one_pow, mul_one]
  have h4 : p.natDegree + p.natDegree ≤ p.natDegree := by
    have h5 := reverse_natDegree_le p
    rwa [h3, natDegree_mul_X_pow _ hp] at h5
  exact eq_C_of_natDegree_eq_zero (by omega)

/-- If `a` is regular at `q = 0` and `a qⁿ` is a polynomial in `q`, then `a` is a polynomial
in `q`. -/
theorem exists_algebraMap_eq_of_mul_X_pow {a : RatFunc ℚ} (ha : a ∈ Crystal.regularAtZero)
    (n : ℕ) (p : ℚ[X]) (h : algebraMap ℚ[X] (RatFunc ℚ) p = a * RatFunc.X ^ n) :
    ∃ r : ℚ[X], algebraMap ℚ[X] (RatFunc ℚ) r = a := by
  induction n generalizing p with
  | zero => exact ⟨p, by rw [h, pow_zero, mul_one]⟩
  | succ n ih =>
    have hy : a * RatFunc.X ^ n ∈ Crystal.regularAtZero :=
      mul_mem ha (pow_mem Crystal.X_mem_regularAtZero n)
    have h1 : algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) 1 =
        RatFunc.X * (a * RatFunc.X ^ n) := by
      rw [map_one, div_one, h]
      ring
    have h2 : p.coeff 0 = 0 := by
      rw [coeff_zero_eq_eval_zero]
      exact Crystal.eval_zero_eq_zero_of_div_eq_X_mul (by simp) hy h1
    obtain ⟨r, rfl⟩ := X_dvd_iff.mpr h2
    refine ih r ?_
    have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
    apply mul_left_cancel₀ hX
    rw [← RatFunc.algebraMap_X, ← map_mul, h, RatFunc.algebraMap_X]
    ring

/-- The variable `q` is a Laurent polynomial in `q`. -/
theorem X_mem_laurentSubalgebra (R₀ : Type*) [CommRing R₀] [Algebra R₀ ℚ]
    [FaithfulSMul R₀ ℚ] : (RatFunc.X : RatFunc ℚ) ∈ laurentSubalgebra R₀ ℚ :=
  Algebra.subset_adjoin (Or.inl rfl)

/-- A Laurent polynomial in `q` over `ℚ` that is regular at `q = 0` is a polynomial in `q`. -/
theorem exists_algebraMap_eq_of_mem_laurentSubalgebra {a : RatFunc ℚ}
    (ha : a ∈ laurentSubalgebra ℚ ℚ)
    (h0 : a ∈ Crystal.regularAtZero) : ∃ r : ℚ[X], algebraMap ℚ[X] (RatFunc ℚ) r = a := by
  let _ : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
  rw [laurentSubalgebra, ← range_laurentAEval] at ha
  obtain ⟨f, hf⟩ := ha
  change laurentAEval _ f = a at hf
  subst hf
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow f
  refine exists_algebraMap_eq_of_mul_X_pow h0 n p ?_
  have h1 := congrArg (laurentAEval (R₀ := ℚ)
    (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)) hp
  rw [map_mul, laurentAEval_T, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mk0] at h1
  rw [← h1, ← eval₂_ratFunc_X (algebraMap ℚ (RatFunc ℚ))]
  exact (LaurentPolynomial.eval₂_toLaurent (algebraMap ℚ (RatFunc ℚ))
    (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) p).symm

/-- A Laurent polynomial in `q` over `ℚ` that is fixed by the bar involution and regular at
`q = 0` is a constant. -/
theorem exists_rat_eq_of_mem_laurentSubalgebra {a : RatFunc ℚ}
    (ha : a ∈ laurentSubalgebra ℚ ℚ)
    (hbar : ratFuncBar a = a) (h0 : a ∈ Crystal.regularAtZero) :
    ∃ c : ℚ, a = algebraMap ℚ (RatFunc ℚ) c := by
  obtain ⟨r, rfl⟩ := exists_algebraMap_eq_of_mem_laurentSubalgebra ha h0
  refine ⟨r.coeff 0, ?_⟩
  conv_lhs => rw [eq_C_of_ratFuncBar_algebraMap_eq hbar]
  rw [RatFunc.algebraMap_C, eq_ratCast RatFunc.C, eq_ratCast (algebraMap ℚ (RatFunc ℚ))]

/-- A Laurent polynomial in `q` over `ℚ` that is fixed by the bar involution and congruent to
the rational number `c` modulo `q A₀` is equal to `c`. -/
theorem eq_rat_of_mem_laurentSubalgebra {a : RatFunc ℚ}
    (ha : a ∈ laurentSubalgebra ℚ ℚ)
    (hbar : ratFuncBar a = a) {c : ℚ} {y : RatFunc ℚ} (hy : y ∈ Crystal.regularAtZero)
    (h : a = algebraMap ℚ (RatFunc ℚ) c + RatFunc.X * y) : a = algebraMap ℚ (RatFunc ℚ) c := by
  have h0 : a ∈ Crystal.regularAtZero := by
    rw [h]
    exact add_mem (Subalgebra.algebraMap_mem _ c) (mul_mem Crystal.X_mem_regularAtZero hy)
  obtain ⟨c', hc'⟩ := exists_rat_eq_of_mem_laurentSubalgebra ha hbar h0
  have h1 : algebraMap ℚ (RatFunc ℚ) (c' - c) = RatFunc.X * y := by
    rw [map_sub, ← hc', h, add_sub_cancel_left]
  have h2 : c' = c := sub_eq_zero.mp (Crystal.rat_eq_zero_of_eq_X_mul hy h1)
  rw [hc', h2]

/-- `1 + q²` is not zero in `ℚ(q)`. -/
theorem one_add_ratFunc_X_sq_ne_zero : (1 + RatFunc.X ^ 2 : RatFunc ℚ) ≠ 0 := by
  have h4 := ratFunc_one_sub_X_pow_ne_zero (n := 4) (by norm_num)
  intro h5
  apply h4
  have h6 : (1 - RatFunc.X ^ 4 : RatFunc ℚ) = (1 - RatFunc.X ^ 2) * (1 + RatFunc.X ^ 2) := by
    ring
  rw [h6, h5, mul_zero]

/-- `(1 + q²)⁻¹` is regular at `q = 0`. -/
theorem inv_one_add_X_sq_mem_regularAtZero :
    (1 + RatFunc.X ^ 2 : RatFunc ℚ)⁻¹ ∈ Crystal.regularAtZero := by
  have h := Crystal.div_mem_regularAtZero 1 (r := 1 + X ^ 2) (by simp)
  rwa [map_one, one_div, map_add, map_one, map_pow, RatFunc.algebraMap_X] at h

/-- `(1 + q + q²) / (1 + q²) = 1 + q (1 + q²)⁻¹`. -/
theorem symmetricQuotient_eq :
    ((1 + RatFunc.X + RatFunc.X ^ 2) / (1 + RatFunc.X ^ 2) : RatFunc ℚ) =
      1 + RatFunc.X * (1 + RatFunc.X ^ 2)⁻¹ := by
  have h := one_add_ratFunc_X_sq_ne_zero
  field_simp
  ring

/-- The bar involution of `ℚ(q)` fixes `(1 + q + q²) / (1 + q²)`. -/
theorem ratFuncBar_symmetricQuotient :
    ratFuncBar ((1 + RatFunc.X + RatFunc.X ^ 2) / (1 + RatFunc.X ^ 2) : RatFunc ℚ) =
      (1 + RatFunc.X + RatFunc.X ^ 2) / (1 + RatFunc.X ^ 2) := by
  have h := one_add_ratFunc_X_sq_ne_zero
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h' : (1 + (RatFunc.X⁻¹) ^ 2 : RatFunc ℚ) ≠ 0 := by
    have h1 : (1 + (RatFunc.X⁻¹) ^ 2 : RatFunc ℚ) = (1 + RatFunc.X ^ 2) / RatFunc.X ^ 2 := by
      field_simp
      ring
    rw [h1]
    exact div_ne_zero h (pow_ne_zero 2 hX)
  rw [map_div₀, map_add, map_add, map_add, map_pow, map_one, ratFuncBar_X, div_eq_div_iff h' h]
  field_simp
  ring

/-- `(1 + q + q²) / (1 + q²)` is not `1`. -/
theorem symmetricQuotient_ne_one :
    ((1 + RatFunc.X + RatFunc.X ^ 2) / (1 + RatFunc.X ^ 2) : RatFunc ℚ) ≠ 1 := by
  intro h2
  rw [div_eq_one_iff_eq one_add_ratFunc_X_sq_ne_zero] at h2
  exact RatFunc.X_ne_zero (by linear_combination h2)

namespace LusztigAlgebraB

open scoped Pointwise

variable {I : Type*} (C : CartanDatum I)

/-- The scalar `a` is the constant term `(1, a • 1)` of `a • 1`. -/
theorem form_one_smul_one (a : RatFunc ℚ) : form C 1 (a • (1 : LusztigAlgebraB C)) = a := by
  rw [map_smul, form_one_one, smul_eq_mul, mul_one]

/-- The scalar multiples of `1` in `f` determine their scalars. -/
theorem smul_one_injective :
    Function.Injective fun a : RatFunc ℚ => a • (1 : LusztigAlgebraB C) := by
  intro a b h
  have h1 := congrArg (form C 1) h
  rwa [form_one_smul_one, form_one_smul_one] at h1

/-- `a • 1` lies in the `S`-form of `f` if and only if `a` lies in `S`. -/
theorem smul_one_mem_integralForm_iff {R₀ : Type*} [CommRing R₀] {_ : Algebra R₀ (RatFunc ℚ)}
    (S : Subalgebra R₀ (RatFunc ℚ)) (a : RatFunc ℚ) :
    a • (1 : LusztigAlgebraB C) ∈ dividedPowerSubalgebra C S ↔ a ∈ S := by
  constructor
  · intro h
    have h1 := form_one_mem_of_mem_integralForm C S h
    rwa [form_one_smul_one] at h1
  · intro h
    exact (dividedPowerSubalgebra C S).smul_mem (one_mem _) (⟨a, h⟩ : S)

/-- `a • 1` lies in `L(∞)` if and only if `a` is regular at `q = 0`. -/
theorem smul_one_mem_crystalLattice_iff (a : RatFunc ℚ) :
    a • (1 : LusztigAlgebraB C) ∈ crystalLattice C ↔ a ∈ Crystal.regularAtZero := by
  constructor
  · intro h
    have h1 := form_one_mem_regularAtZero C h
    rwa [form_one_smul_one] at h1
  · intro h
    exact (crystalLattice C).smul_mem (⟨a, h⟩ : Crystal.regularAtZero)
      (Crystal.mem_monomialSpan_self (kashiwaraF C) 1)

/-- `a • 1` lies in `q L(∞)` if and only if `a` lies in `q A₀`. -/
theorem smul_one_mem_smul_crystalLattice_iff (a : RatFunc ℚ) :
    a • (1 : LusztigAlgebraB C) ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C ↔
      ∃ y ∈ Crystal.regularAtZero, a = RatFunc.X * y := by
  constructor
  · intro h
    obtain ⟨y, hy, hxy⟩ := form_one_of_mem_smul C h
    rw [form_one_smul_one] at hxy
    exact ⟨y, hy, hxy⟩
  · rintro ⟨y, hy, rfl⟩
    rw [mul_smul]
    exact Submodule.smul_mem_pointwise_smul _ _ _ ((smul_one_mem_crystalLattice_iff C y).mpr hy)

/-- The class of `a • 1` modulo `q L(∞)` belongs to `B(∞)` if and only if `a` lies in
`1 + q A₀`; it is then the class of `1`. -/
theorem mk_smul_one_mem_crystalImage_iff (a : RatFunc ℚ) :
    (Submodule.Quotient.mk (a • (1 : LusztigAlgebraB C)) :
      LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C) ∈ crystalImage C ↔
      ∃ y ∈ Crystal.regularAtZero, a = 1 + RatFunc.X * y := by
  classical
  constructor
  · rintro ⟨hne, l, hl⟩
    have hl' : a • (1 : LusztigAlgebraB C) - (l.map (kashiwaraF C)).prod 1 ∈
        (RatFunc.X : RatFunc ℚ) • crystalLattice C := (Submodule.Quotient.eq _).mp hl
    obtain ⟨y, hy, hxy⟩ := form_one_of_mem_smul C hl'
    rw [map_sub, form_one_smul_one, form_one_kashiwaraF_monomial] at hxy
    split_ifs at hxy with h
    · exact ⟨y, hy, by rw [← hxy]; ring⟩
    · exfalso
      rw [sub_zero] at hxy
      exact hne ((Submodule.Quotient.mk_eq_zero _).mpr
        ((smul_one_mem_smul_crystalLattice_iff C a).mpr ⟨y, hy, hxy⟩))
  · rintro ⟨y, hy, rfl⟩
    have h : (Submodule.Quotient.mk ((1 + RatFunc.X * y) • (1 : LusztigAlgebraB C)) :
        LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C) =
        Submodule.Quotient.mk 1 := by
      rw [Submodule.Quotient.eq, add_smul, one_smul, add_sub_cancel_left]
      exact (smul_one_mem_smul_crystalLattice_iff C _).mpr ⟨y, hy, rfl⟩
    rw [h]
    exact mk_one_mem_monomialResidues C

/-- The bar involution of `f` on the scalar multiples of `1`. -/
theorem bar_smul_one (a : RatFunc ℚ) :
    bar C (a • (1 : LusztigAlgebraB C)) = ratFuncBar a • (1 : LusztigAlgebraB C) := by
  rw [bar_smul, map_one]

/-- `a • 1` is fixed by the bar involution of `f` if and only if `a` is fixed by the bar
involution of `ℚ(q)`. -/
theorem bar_smul_one_eq_iff (a : RatFunc ℚ) :
    bar C (a • (1 : LusztigAlgebraB C)) = a • (1 : LusztigAlgebraB C) ↔ ratFuncBar a = a := by
  rw [bar_smul_one]
  exact ⟨fun h => smul_one_injective C h, fun h => by rw [h]⟩

/-- The unit `1` belongs to Lusztig's canonical basis of `f`. -/
theorem one_mem_canonicalBasis : (1 : LusztigAlgebraB C) ∈ canonicalBasis C :=
  fun _ hS => hS.1

open Classical in
/-- The divided powers `θ_i^(n)` belong to Lusztig's signed basis of `f`. -/
theorem dividedPower_theta_mem_signedBasis (i : I) (n : ℕ) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n ∈
      signedBasis C := by
  have h := isOnePlusExpansion_form_dividedPower_theta C i n
  exact ⟨⟨_, dividedPower_theta_mem_weightSpace C _ i n⟩,
    dividedPower_theta_mem_integralForm C _ i n, bar_dividedPower_theta C i n,
    by simpa [IsAlmostOrthonormal, IsOnePlusExpansion] using h⟩

/-- The divided powers `θ_i^(n)` belong to Lusztig's canonical basis of `f`. -/
theorem dividedPower_theta_mem_canonicalBasis (i : I) (n : ℕ) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n ∈
      canonicalBasis C := by
  intro S hS
  have h1 : ¬ ∃ y, (1 : LusztigAlgebraB C) = theta C i * y := by
    rintro ⟨y, hy⟩
    have h := congrArg (form C 1) hy
    rw [form_one_one, form_one_theta_mul] at h
    exact one_ne_zero h
  refine hS.2 i n _ 1 hS.1 h1 (dividedPower_theta_mem_signedBasis C i n) ⟨0, ?_⟩
  rw [mul_one, sub_self, mul_zero]

/-- The generators `θ_i` belong to Lusztig's canonical basis of `f`. -/
theorem theta_mem_canonicalBasis (i : I) : theta C i ∈ canonicalBasis C := by
  have h := dividedPower_theta_mem_canonicalBasis C i 1
  rwa [dividedPower_one] at h

open Classical in
/-- Lusztig's canonical basis of `f` lies in the signed basis: its elements are homogeneous,
lie in the form over `ℤ[q, q⁻¹]`, are fixed by the bar involution and have square length in
`1 + q ℤ[[q]]`. -/
theorem canonicalBasis_subset_signedBasis : canonicalBasis C ⊆ signedBasis C := by
  have h1 : IsAlmostOrthonormal C {1} := by
    have h := isOnePlusExpansion_one
    rw [← form_one_one C] at h
    simpa [IsAlmostOrthonormal, IsOnePlusExpansion] using h
  exact fun _ hb => hb (signedBasis C)
    ⟨⟨⟨0, one_mem_weightSpace C⟩, one_mem _, map_one _, h1⟩, fun _ _ _ _ _ _ hb _ => hb⟩

/-- The elements of Lusztig's canonical basis of `f` are fixed by the bar involution. -/
theorem bar_eq_of_mem_canonicalBasis {b : LusztigAlgebraB C} (hb : b ∈ canonicalBasis C) :
    bar C b = b :=
  (canonicalBasis_subset_signedBasis C hb).2.2.1

/-- The elements of Lusztig's canonical basis of `f` lie in the form over `ℤ[q, q⁻¹]`. -/
theorem mem_integralForm_of_mem_canonicalBasis {b : LusztigAlgebraB C}
    (hb : b ∈ canonicalBasis C) :
    b ∈ integralForm C :=
  (canonicalBasis_subset_signedBasis C hb).2.1

/-- The constant term `(1, b)` of an element `b` of Lusztig's canonical basis of `f` is `0`
or `1`. -/
theorem form_one_eq_zero_or_one_of_mem_canonicalBasis {b : LusztigAlgebraB C}
    (hb : b ∈ canonicalBasis C) : form C 1 b = 0 ∨ form C 1 b = 1 := by
  refine hb {x | form C 1 x = 0 ∨ form C 1 x = 1} ⟨Or.inr (form_one_one C), ?_⟩
  intro i n b b' hb' _ _ ⟨y, hy⟩
  have hb : b = dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (theta C i) n * b' + theta C i ^ (n + 1) * y := by
    rw [← hy]
    abel
  change form C 1 b = 0 ∨ form C 1 b = 1
  rw [hb, map_add, pow_succ', mul_assoc, form_one_theta_mul, add_zero]
  rcases n with _ | m
  · rw [dividedPower_zero, one_mul]
    exact hb'
  · rw [dividedPowerB, smul_mul_assoc, map_smul, pow_succ', mul_assoc, form_one_theta_mul,
      smul_zero]
    exact Or.inl rfl

end LusztigAlgebraB

namespace IntegrableModule.RootForm

open scoped Pointwise

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The scalar multiples of the highest weight vector determine their scalars. -/
theorem ratFunc_smul_vector_injective :
    Function.Injective fun a : RatFunc ℚ => a • vector C n := by
  intro a b h
  have h1 := congrArg (counit C n) h
  rwa [counit_ratFunc_smul_vector, counit_ratFunc_smul_vector] at h1

/-- `a • v_λ` lies in `q L(λ)` if and only if `a` lies in `q A₀`. -/
theorem ratFunc_smul_vector_mem_smul_crystalLattice_iff (a : RatFunc ℚ) :
    a • vector C n ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n ↔
      ∃ y ∈ Crystal.regularAtZero, a = RatFunc.X * y := by
  constructor
  · intro h
    obtain ⟨y, hy, hxy⟩ := counit_of_mem_smul C n h
    rw [counit_ratFunc_smul_vector] at hxy
    exact ⟨y, hy, hxy⟩
  · rintro ⟨y, hy, rfl⟩
    rw [mul_smul]
    exact Submodule.smul_mem_pointwise_smul _ _ _
      ((ratFunc_smul_vector_mem_crystalLattice_iff C n y).mpr hy)

/-- The class of `a • v_λ` modulo `q L(λ)` belongs to `B(λ)` if and only if `a` lies in
`1 + q A₀`; it is then the class of `v_λ`. -/
theorem mk_ratFunc_smul_vector_mem_crystalImage_iff (a : RatFunc ℚ) :
    (Submodule.Quotient.mk (a • vector C n) :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈ crystalImage C n ↔
      ∃ y ∈ Crystal.regularAtZero, a = 1 + RatFunc.X * y := by
  classical
  constructor
  · rintro ⟨hne, l, hl⟩
    have hl' : a • vector C n - (l.map (kashiwaraF C n)).prod (vector C n) ∈
        (RatFunc.X : RatFunc ℚ) • crystalLattice C n := (Submodule.Quotient.eq _).mp hl
    obtain ⟨y, hy, hxy⟩ := counit_of_mem_smul C n hl'
    rw [map_sub, counit_ratFunc_smul_vector, counit_monomial] at hxy
    split_ifs at hxy with h
    · exact ⟨y, hy, by rw [← hxy]; ring⟩
    · exfalso
      rw [sub_zero] at hxy
      exact hne ((Submodule.Quotient.mk_eq_zero _).mpr
        ((ratFunc_smul_vector_mem_smul_crystalLattice_iff C n a).mpr ⟨y, hy, hxy⟩))
  · rintro ⟨y, hy, rfl⟩
    have h : (Submodule.Quotient.mk ((1 + RatFunc.X * y) • vector C n) :
        IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) =
        Submodule.Quotient.mk (vector C n) := by
      rw [Submodule.Quotient.eq, add_smul, one_smul, add_sub_cancel_left]
      exact (ratFunc_smul_vector_mem_smul_crystalLattice_iff C n _).mpr ⟨y, hy, rfl⟩
    rw [h]
    exact mk_vector_mem_crystalImage C n

/-- `a • v_λ` is fixed by the bar involution of `V(λ)` if and only if `a` is fixed by the bar
involution of `ℚ(q)`. -/
theorem bar_ratFunc_smul_vector_eq_iff (a : RatFunc ℚ) :
    bar C n (a • vector C n) = a • vector C n ↔ ratFuncBar a = a := by
  rw [bar_smul, bar_vector]
  exact ⟨fun h => ratFunc_smul_vector_injective C n h, fun h => by rw [h]⟩

end IntegrableModule.RootForm

end QuantumGroup
