/-
The local ring of rational functions regular at zero: residue, order, Nakayama, sums of squares.
-/
import Canon.Lemmas.Crystal.MonomialSpan
import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# The local ring `A₀`

Tools on the ring `A₀ = Crystal.regularAtZero` of rational functions in `q` over `ℚ` that are
regular at `q = 0`, for the study of lattices over `A₀` modulo `q`.

* `Crystal.residue`: the value at `q = 0`, a homomorphism of `ℚ`-algebras `A₀ → ℚ` whose
  kernel consists of the multiples of `q`; an element of `A₀` is invertible in `A₀` exactly
  when its residue is not zero.  `Crystal.evalZero` is the same value as a function on `ℚ(q)`,
  equal to `0` at the rational functions with a pole at `0`.
* `Crystal.ord`: the order at `q = 0` of a rational function; every `x ≠ 0` is
  `q ^ ord x` times an invertible element of `A₀`.
* `Crystal.le_of_le_sup_X_smul`: Nakayama's lemma for `A₀`-submodules of a `ℚ(q)`-vector space.
* `Crystal.mem_regularAtZero_of_sum_mul_sq_mem`: if `∑ c j * x j ^ 2` is regular at `0` with
  all `c j ∈ 1 + q A₀`, then every `x j` is regular at `0`.
-/

namespace Crystal

open Polynomial

open scoped Pointwise

/-! ### The residue -/

/-- Two decompositions `c + q y = c' + q y'` with `y, y'` regular at `0` have the same rational
part. -/
theorem rat_eq_of_add_X_mul_eq {c c' : ℚ} {y y' : RatFunc ℚ} (hy : y ∈ regularAtZero)
    (hy' : y' ∈ regularAtZero)
    (h : algebraMap ℚ (RatFunc ℚ) c + RatFunc.X * y =
      algebraMap ℚ (RatFunc ℚ) c' + RatFunc.X * y') : c = c' := by
  have h1 : algebraMap ℚ (RatFunc ℚ) (c - c') = RatFunc.X * (y' - y) := by
    rw [map_sub]
    linear_combination h
  exact sub_eq_zero.mp (rat_eq_zero_of_eq_X_mul (sub_mem hy' hy) h1)

/-- The value at `q = 0` of an element of `A₀`, as a function. -/
noncomputable def residueFun (x : regularAtZero) : ℚ :=
  Classical.choose (exists_rat_add_X_mul x.2)

/-- An element of `A₀` is its value at `q = 0` plus `q` times an element of `A₀`. -/
theorem residueFun_spec (x : regularAtZero) : ∃ y ∈ regularAtZero,
    (x : RatFunc ℚ) = algebraMap ℚ (RatFunc ℚ) (residueFun x) + RatFunc.X * y :=
  Classical.choose_spec (exists_rat_add_X_mul x.2)

/-- If `x = c + q y` with `y` regular at `0`, then the value of `x` at `q = 0` is `c`. -/
theorem residueFun_eq {x : regularAtZero} {c : ℚ} {y : RatFunc ℚ} (hy : y ∈ regularAtZero)
    (h : (x : RatFunc ℚ) = algebraMap ℚ (RatFunc ℚ) c + RatFunc.X * y) :
    residueFun x = c := by
  obtain ⟨y', hy', h'⟩ := residueFun_spec x
  exact rat_eq_of_add_X_mul_eq hy' hy (h'.symm.trans h)

/-- The residue: the value at `q = 0` of an element of `A₀`, a homomorphism of `ℚ`-algebras
from `A₀` to `ℚ`. -/
noncomputable def residue : regularAtZero →ₐ[ℚ] ℚ where
  toFun := residueFun
  map_one' := residueFun_eq (y := 0) (zero_mem _) (by simp)
  map_mul' x x' := by
    obtain ⟨y, hy, hx⟩ := residueFun_spec x
    obtain ⟨y', hy', hx'⟩ := residueFun_spec x'
    refine residueFun_eq (y := algebraMap ℚ (RatFunc ℚ) (residueFun x) * y' +
      y * algebraMap ℚ (RatFunc ℚ) (residueFun x') + RatFunc.X * y * y') ?_ ?_
    · exact add_mem (add_mem (mul_mem (Subalgebra.algebraMap_mem _ _) hy')
        (mul_mem hy (Subalgebra.algebraMap_mem _ _)))
        (mul_mem (mul_mem X_mem_regularAtZero hy) hy')
    · rw [Subalgebra.coe_mul, hx, hx', map_mul]
      ring
  map_zero' := residueFun_eq (y := 0) (zero_mem _) (by simp)
  map_add' x x' := by
    obtain ⟨y, hy, hx⟩ := residueFun_spec x
    obtain ⟨y', hy', hx'⟩ := residueFun_spec x'
    refine residueFun_eq (y := y + y') (add_mem hy hy') ?_
    rw [Subalgebra.coe_add, hx, hx', map_add]
    ring
  commutes' c := residueFun_eq (y := 0) (zero_mem _) (by simp)

/-- The residue of `x` is `c` exactly when `x = c + q y` with `y` regular at `0`. -/
theorem residue_eq_iff (x : regularAtZero) (c : ℚ) : residue x = c ↔
    ∃ y ∈ regularAtZero,
      (x : RatFunc ℚ) = algebraMap ℚ (RatFunc ℚ) c + RatFunc.X * y := by
  constructor
  · rintro rfl
    exact residueFun_spec x
  · rintro ⟨y, hy, h⟩
    exact residueFun_eq hy h

/-- The residue of `x` vanishes exactly when `x` is `q` times an element of `A₀`. -/
theorem residue_eq_zero_iff (x : regularAtZero) : residue x = 0 ↔
    ∃ y ∈ regularAtZero, (x : RatFunc ℚ) = RatFunc.X * y := by
  rw [residue_eq_iff]
  simp only [map_zero, zero_add]

/-- The residue of `x` is `1` exactly when `x ∈ 1 + q A₀`. -/
theorem residue_eq_one_iff (x : regularAtZero) : residue x = 1 ↔
    ∃ y ∈ regularAtZero, (x : RatFunc ℚ) = 1 + RatFunc.X * y := by
  rw [residue_eq_iff]
  simp only [map_one]

/-- The residue of `q` is `0`. -/
theorem residue_X : residue ⟨RatFunc.X, X_mem_regularAtZero⟩ = 0 :=
  (residue_eq_zero_iff _).mpr ⟨1, one_mem _, by simp⟩

/-- The residue of a quotient of polynomials is the quotient of the values at `0`. -/
theorem residue_div (p : ℚ[X]) {r : ℚ[X]} (hr : r.eval 0 ≠ 0) :
    residue ⟨algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) r,
      div_mem_regularAtZero p hr⟩ = p.eval 0 / r.eval 0 := by
  have hr0 : r ≠ 0 := fun h0 => hr (by rw [h0, eval_zero])
  have hr' : algebraMap ℚ[X] (RatFunc ℚ) r ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)]
  have hroot : (p - C (p.eval 0 / r.eval 0) * r).IsRoot 0 := by
    rw [IsRoot, eval_sub, eval_mul, eval_C, div_mul_cancel₀ _ hr, sub_self]
  obtain ⟨s, hs⟩ := dvd_iff_isRoot.mpr hroot
  rw [C_0, sub_zero] at hs
  refine (residue_eq_iff _ _).mpr
    ⟨algebraMap ℚ[X] (RatFunc ℚ) s / algebraMap ℚ[X] (RatFunc ℚ) r,
      div_mem_regularAtZero s hr, ?_⟩
  have h1 : algebraMap ℚ[X] (RatFunc ℚ) p =
      algebraMap ℚ (RatFunc ℚ) (p.eval 0 / r.eval 0) * algebraMap ℚ[X] (RatFunc ℚ) r +
        RatFunc.X * algebraMap ℚ[X] (RatFunc ℚ) s := by
    have h2 : p = C (p.eval 0 / r.eval 0) * r + X * s := by
      rw [← hs]
      ring
    conv_lhs => rw [h2]
    rw [map_add, map_mul, map_mul, RatFunc.algebraMap_X, C_eq_algebraMap,
      ← IsScalarTower.algebraMap_apply]
  show algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) r = _
  rw [h1, add_div, mul_div_cancel_right₀ _ hr', mul_div_assoc]

/-- An element of `A₀` with nonzero residue has its inverse in `A₀`. -/
theorem inv_mem_regularAtZero {x : RatFunc ℚ} (hx : x ∈ regularAtZero)
    (h : residue ⟨x, hx⟩ ≠ 0) : x⁻¹ ∈ regularAtZero := by
  obtain ⟨p, r, hr, rfl⟩ := exists_div_of_mem_regularAtZero hx
  have hp : p.eval 0 ≠ 0 := by
    intro h0
    apply h
    rw [residue_div p hr, h0, zero_div]
  rw [inv_div]
  exact div_mem_regularAtZero r hp

/-- An element of `A₀` whose inverse is in `A₀` has nonzero residue. -/
theorem residue_ne_zero_of_inv_mem {x : RatFunc ℚ} (hx : x ∈ regularAtZero) (h0 : x ≠ 0)
    (hx' : x⁻¹ ∈ regularAtZero) : residue ⟨x, hx⟩ ≠ 0 := by
  intro h
  have h1 : residue (⟨x, hx⟩ * ⟨x⁻¹, hx'⟩) = 1 := by
    have e : (⟨x, hx⟩ * ⟨x⁻¹, hx'⟩ : regularAtZero) = 1 := by
      ext
      simp [mul_inv_cancel₀ h0]
    rw [e, map_one]
  rw [map_mul, h, zero_mul] at h1
  exact zero_ne_one h1

/-- An element of `A₀` is invertible in `A₀` exactly when its residue is not zero. -/
theorem isUnit_iff_residue_ne_zero (x : regularAtZero) : IsUnit x ↔ residue x ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h
    have h1 : residue ((u : regularAtZero) * ((u⁻¹ : regularAtZeroˣ) : regularAtZero)) = 1 := by
      rw [Units.mul_inv, map_one]
    rw [map_mul, h, zero_mul] at h1
    exact zero_ne_one h1
  · intro h
    have hx0 : (x : RatFunc ℚ) ≠ 0 := by
      intro h0
      apply h
      have : x = 0 := Subtype.ext h0
      rw [this, map_zero]
    refine IsUnit.of_mul_eq_one
      (⟨(x : RatFunc ℚ)⁻¹, inv_mem_regularAtZero x.2 h⟩ : regularAtZero) ?_
    ext
    simp [mul_inv_cancel₀ hx0]

/-! ### Units of `A₀` inside `ℚ(q)` -/

/-- A rational function is a unit at `q = 0` when it is nonzero and both it and its inverse
are regular at `0`: it has neither a zero nor a pole at `q = 0`. -/
def IsRegularUnit (u : RatFunc ℚ) : Prop :=
  u ≠ 0 ∧ u ∈ regularAtZero ∧ u⁻¹ ∈ regularAtZero

/-- A unit at `q = 0` is not zero. -/
theorem IsRegularUnit.ne_zero {u : RatFunc ℚ} (hu : IsRegularUnit u) : u ≠ 0 := hu.1

/-- A unit at `q = 0` is regular at `0`. -/
theorem IsRegularUnit.mem {u : RatFunc ℚ} (hu : IsRegularUnit u) : u ∈ regularAtZero := hu.2.1

/-- The inverse of a unit at `q = 0` is regular at `0`. -/
theorem IsRegularUnit.inv_mem {u : RatFunc ℚ} (hu : IsRegularUnit u) : u⁻¹ ∈ regularAtZero :=
  hu.2.2

/-- `1` is a unit at `q = 0`. -/
theorem isRegularUnit_one : IsRegularUnit 1 :=
  ⟨one_ne_zero, one_mem _, by rw [inv_one]; exact one_mem _⟩

/-- Products of units at `q = 0` are units at `q = 0`. -/
theorem IsRegularUnit.mul {u w : RatFunc ℚ} (hu : IsRegularUnit u) (hw : IsRegularUnit w) :
    IsRegularUnit (u * w) :=
  ⟨mul_ne_zero hu.1 hw.1, mul_mem hu.2.1 hw.2.1, by rw [mul_inv]; exact mul_mem hu.2.2 hw.2.2⟩

/-- The inverse of a unit at `q = 0` is a unit at `q = 0`. -/
theorem IsRegularUnit.inv {u : RatFunc ℚ} (hu : IsRegularUnit u) : IsRegularUnit u⁻¹ :=
  ⟨inv_ne_zero hu.1, hu.2.2, by rw [inv_inv]; exact hu.2.1⟩

/-- The opposite of a unit at `q = 0` is a unit at `q = 0`. -/
theorem IsRegularUnit.neg {u : RatFunc ℚ} (hu : IsRegularUnit u) : IsRegularUnit (-u) :=
  ⟨neg_ne_zero.mpr hu.1, neg_mem hu.2.1, by rw [inv_neg]; exact neg_mem hu.2.2⟩

/-- The residue of a unit at `q = 0` is not zero. -/
theorem IsRegularUnit.residue_ne_zero {u : RatFunc ℚ} (hu : IsRegularUnit u) :
    residue ⟨u, hu.mem⟩ ≠ 0 :=
  residue_ne_zero_of_inv_mem hu.mem hu.ne_zero hu.inv_mem

/-- An element of `A₀` with nonzero residue is a unit at `q = 0`. -/
theorem isRegularUnit_of_residue_ne_zero {u : RatFunc ℚ} (hu : u ∈ regularAtZero)
    (h : residue ⟨u, hu⟩ ≠ 0) : IsRegularUnit u := by
  refine ⟨?_, hu, inv_mem_regularAtZero hu h⟩
  rintro rfl
  apply h
  have : (⟨0, hu⟩ : regularAtZero) = 0 := rfl
  rw [this, map_zero]

/-- Elements of `1 + q A₀` are units at `q = 0`. -/
theorem isRegularUnit_one_add_X_mul {y : RatFunc ℚ} (hy : y ∈ regularAtZero) :
    IsRegularUnit (1 + RatFunc.X * y) := by
  have hm : 1 + RatFunc.X * y ∈ regularAtZero :=
    add_mem (one_mem _) (mul_mem X_mem_regularAtZero hy)
  refine isRegularUnit_of_residue_ne_zero hm ?_
  rw [(residue_eq_one_iff ⟨_, hm⟩).mpr ⟨y, hy, rfl⟩]
  exact one_ne_zero

/-- A unit at `q = 0` is not `q` times an element of `A₀`. -/
theorem IsRegularUnit.ne_X_mul {u : RatFunc ℚ} (hu : IsRegularUnit u) {y : RatFunc ℚ}
    (hy : y ∈ regularAtZero) : u ≠ RatFunc.X * y := by
  intro h
  exact hu.residue_ne_zero ((residue_eq_zero_iff ⟨u, hu.mem⟩).mpr ⟨y, hy, h⟩)

/-! ### The order at `q = 0` -/

/-- Nonnegative powers of `q` are regular at `0`. -/
theorem X_zpow_mem_regularAtZero {k : ℤ} (hk : 0 ≤ k) :
    (RatFunc.X : RatFunc ℚ) ^ k ∈ regularAtZero := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  rw [zpow_natCast]
  exact pow_mem X_mem_regularAtZero n

/-- A nonzero polynomial is a power of `X` times a polynomial that does not vanish at `0`. -/
theorem exists_X_pow_mul_eval_ne_zero {p : ℚ[X]} (hp : p ≠ 0) :
    ∃ (a : ℕ) (p' : ℚ[X]), p'.eval 0 ≠ 0 ∧ p = X ^ a * p' := by
  obtain ⟨p', h1, h2⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  rw [C_0, sub_zero] at h1 h2
  refine ⟨p.rootMultiplicity 0, p', ?_, h1⟩
  rwa [X_dvd_iff, coeff_zero_eq_eval_zero] at h2

/-- Every nonzero rational function is a power of `q` times a unit at `q = 0`. -/
theorem exists_zpow_mul_unit {x : RatFunc ℚ} (hx : x ≠ 0) :
    ∃ (k : ℤ) (u : RatFunc ℚ), IsRegularUnit u ∧ x = RatFunc.X ^ k * u := by
  obtain ⟨a, p', hp', hp⟩ := exists_X_pow_mul_eval_ne_zero (RatFunc.num_ne_zero hx)
  obtain ⟨b, r', hr', hr⟩ := exists_X_pow_mul_eval_ne_zero (RatFunc.denom_ne_zero x)
  have hp0 : algebraMap ℚ[X] (RatFunc ℚ) p' ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)]
    rintro rfl
    exact hp' eval_zero
  have hr0 : algebraMap ℚ[X] (RatFunc ℚ) r' ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)]
    rintro rfl
    exact hr' eval_zero
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  refine ⟨(a : ℤ) - b, algebraMap ℚ[X] (RatFunc ℚ) p' / algebraMap ℚ[X] (RatFunc ℚ) r',
    ⟨div_ne_zero hp0 hr0, div_mem_regularAtZero p' hr', ?_⟩, ?_⟩
  · rw [inv_div]
    exact div_mem_regularAtZero r' hp'
  · conv_lhs => rw [← RatFunc.num_div_denom x, hp, hr]
    rw [map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_X, zpow_sub₀ hX, zpow_natCast,
      zpow_natCast]
    field_simp

/-- In a decomposition `q ^ k * u` with `u` a unit at `q = 0` the exponent is unique. -/
theorem zpow_mul_unit_unique {k l : ℤ} {u w : RatFunc ℚ} (hu : IsRegularUnit u)
    (hw : IsRegularUnit w) (h : (RatFunc.X : RatFunc ℚ) ^ k * u = RatFunc.X ^ l * w) : k = l := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have key : ∀ {k l : ℤ} {u w : RatFunc ℚ}, IsRegularUnit u → IsRegularUnit w →
      (RatFunc.X : RatFunc ℚ) ^ k * u = RatFunc.X ^ l * w → ¬ k < l := by
    intro k l u w hu hw h hkl
    have h1 : u = RatFunc.X * (RatFunc.X ^ (l - k - 1) * w) := by
      have h2 : (RatFunc.X : RatFunc ℚ) ^ l =
          RatFunc.X ^ k * (RatFunc.X * RatFunc.X ^ (l - k - 1)) := by
        rw [← zpow_one_add₀ hX, ← zpow_add₀ hX]
        congr 1
        ring
      rw [h2, mul_assoc] at h
      have h3 := mul_left_cancel₀ (zpow_ne_zero k hX) h
      rw [h3, mul_assoc]
    exact hu.ne_X_mul (mul_mem (X_zpow_mem_regularAtZero (by omega)) hw.mem) h1
  exact le_antisymm (not_lt.mp (key hw hu h.symm)) (not_lt.mp (key hu hw h))

open Classical in
/-- The order at `q = 0` of a rational function `x`: the integer `k` such that `x` is `q ^ k`
times a unit at `q = 0`; the order of `0` is set to `0`. -/
noncomputable def ord (x : RatFunc ℚ) : ℤ :=
  if h : x = 0 then 0 else Classical.choose (exists_zpow_mul_unit h)

/-- The order of `0` is `0` by convention. -/
@[simp] theorem ord_zero : ord 0 = 0 := dif_pos rfl

/-- A nonzero `x` is `q ^ ord x` times a unit at `q = 0`. -/
theorem exists_eq_X_zpow_ord_mul {x : RatFunc ℚ} (hx : x ≠ 0) :
    ∃ u : RatFunc ℚ, IsRegularUnit u ∧ x = RatFunc.X ^ ord x * u := by
  rw [ord, dif_neg hx]
  exact Classical.choose_spec (exists_zpow_mul_unit hx)

/-- The order of `q ^ k * u` is `k` for a unit `u` at `q = 0`. -/
theorem ord_X_zpow_mul (k : ℤ) {u : RatFunc ℚ} (hu : IsRegularUnit u) :
    ord (RatFunc.X ^ k * u) = k := by
  have hx : (RatFunc.X : RatFunc ℚ) ^ k * u ≠ 0 :=
    mul_ne_zero (zpow_ne_zero k RatFunc.X_ne_zero) hu.ne_zero
  obtain ⟨w, hw, h⟩ := exists_eq_X_zpow_ord_mul hx
  exact (zpow_mul_unit_unique hu hw h).symm

/-- Units at `q = 0` have order `0`. -/
theorem IsRegularUnit.ord_eq {u : RatFunc ℚ} (hu : IsRegularUnit u) : ord u = 0 := by
  have h := ord_X_zpow_mul 0 hu
  rwa [zpow_zero, one_mul] at h

/-- The order of `q ^ k` is `k`. -/
@[simp] theorem ord_X_zpow (k : ℤ) : ord ((RatFunc.X : RatFunc ℚ) ^ k) = k := by
  have h := ord_X_zpow_mul k isRegularUnit_one
  rwa [mul_one] at h

/-- The order of `q` is `1`. -/
@[simp] theorem ord_X : ord (RatFunc.X : RatFunc ℚ) = 1 := by
  have h := ord_X_zpow 1
  rwa [zpow_one] at h

/-- The order is additive on products of nonzero elements. -/
theorem ord_mul {x y : RatFunc ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ord (x * y) = ord x + ord y := by
  obtain ⟨u, hu, hxu⟩ := exists_eq_X_zpow_ord_mul hx
  obtain ⟨w, hw, hyw⟩ := exists_eq_X_zpow_ord_mul hy
  have h : x * y = RatFunc.X ^ (ord x + ord y) * (u * w) := by
    rw [zpow_add₀ RatFunc.X_ne_zero]
    conv_lhs => rw [hxu, hyw]
    ring
  rw [h, ord_X_zpow_mul _ (hu.mul hw)]

/-- The order of `q ^ k * x` is `k + ord x` for `x ≠ 0`. -/
theorem ord_X_zpow_mul' (k : ℤ) {x : RatFunc ℚ} (hx : x ≠ 0) :
    ord (RatFunc.X ^ k * x) = k + ord x := by
  rw [ord_mul (zpow_ne_zero k RatFunc.X_ne_zero) hx, ord_X_zpow]

/-- The order of the inverse is the opposite of the order. -/
theorem ord_inv (x : RatFunc ℚ) : ord x⁻¹ = -ord x := by
  by_cases hx : x = 0
  · simp [hx]
  · obtain ⟨u, hu, hxu⟩ := exists_eq_X_zpow_ord_mul hx
    have h : x⁻¹ = RatFunc.X ^ (-ord x) * u⁻¹ := by
      conv_lhs => rw [hxu]
      rw [mul_inv, zpow_neg]
    rw [h, ord_X_zpow_mul _ hu.inv]

/-- A nonzero rational function is regular at `0` exactly when its order is nonnegative. -/
theorem mem_regularAtZero_iff_ord {x : RatFunc ℚ} (hx : x ≠ 0) :
    x ∈ regularAtZero ↔ 0 ≤ ord x := by
  obtain ⟨u, hu, hxu⟩ := exists_eq_X_zpow_ord_mul hx
  constructor
  · intro h
    by_contra hneg
    rw [not_le] at hneg
    have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
    generalize ord x = k at hxu hneg
    subst hxu
    have h1 : u = RatFunc.X * (RatFunc.X ^ (-k - 1) * (RatFunc.X ^ k * u)) := by
      rw [← mul_assoc, ← mul_assoc, ← zpow_one_add₀ hX, ← zpow_add₀ hX]
      have : (1 + (-k - 1) + k) = 0 := by ring
      rw [this, zpow_zero, one_mul]
    exact hu.ne_X_mul (mul_mem (X_zpow_mem_regularAtZero (by omega)) h) h1
  · intro h
    rw [hxu]
    exact mul_mem (X_zpow_mem_regularAtZero h) hu.mem

/-- A nonzero rational function is a unit at `q = 0` exactly when its order is `0`. -/
theorem isRegularUnit_iff_ord {x : RatFunc ℚ} (hx : x ≠ 0) : IsRegularUnit x ↔ ord x = 0 := by
  constructor
  · exact fun h => h.ord_eq
  · intro h
    obtain ⟨u, hu, hxu⟩ := exists_eq_X_zpow_ord_mul hx
    rw [h, zpow_zero, one_mul] at hxu
    rwa [hxu]

/-- A nonzero rational function is `q` times an element of `A₀` exactly when its order is
positive. -/
theorem exists_eq_X_mul_iff_ord {x : RatFunc ℚ} (hx : x ≠ 0) :
    (∃ y ∈ regularAtZero, x = RatFunc.X * y) ↔ 1 ≤ ord x := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy0 : y ≠ 0 := right_ne_zero_of_mul hx
    rw [ord_mul hX hy0, ord_X]
    have := (mem_regularAtZero_iff_ord hy0).mp hy
    omega
  · intro h
    refine ⟨RatFunc.X⁻¹ * x, ?_, by rw [← mul_assoc, mul_inv_cancel₀ hX, one_mul]⟩
    have h0 : (RatFunc.X : RatFunc ℚ)⁻¹ * x ≠ 0 := mul_ne_zero (inv_ne_zero hX) hx
    rw [mem_regularAtZero_iff_ord h0, ord_mul (inv_ne_zero hX) hx, ord_inv, ord_X]
    omega

/-- A rational function that is not regular at `0` has its inverse in `q A₀`. -/
theorem exists_inv_eq_X_mul_of_not_mem {x : RatFunc ℚ} (hx : x ∉ regularAtZero) :
    ∃ y ∈ regularAtZero, x⁻¹ = RatFunc.X * y := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx (zero_mem _)
  rw [exists_eq_X_mul_iff_ord (inv_ne_zero hx0), ord_inv]
  have := (mem_regularAtZero_iff_ord hx0).not.mp hx
  omega


/-! ### The value at `q = 0` as a function on `ℚ(q)` -/

open Classical in
/-- The value at `q = 0` of a rational function that is regular at `0`, extended by `0` to the
rational functions with a pole at `0`. -/
noncomputable def evalZero (x : RatFunc ℚ) : ℚ :=
  if h : x ∈ regularAtZero then residue ⟨x, h⟩ else 0

/-- On `A₀` the value at `q = 0` is the residue. -/
theorem evalZero_of_mem {x : RatFunc ℚ} (hx : x ∈ regularAtZero) :
    evalZero x = residue ⟨x, hx⟩ := dif_pos hx

/-- The value at `q = 0` of `0` is `0`. -/
@[simp] theorem evalZero_zero : evalZero 0 = 0 := by
  rw [evalZero_of_mem (zero_mem _)]
  exact map_zero residue

/-- The value at `q = 0` of `1` is `1`. -/
@[simp] theorem evalZero_one : evalZero 1 = 1 := by
  rw [evalZero_of_mem (one_mem _)]
  exact map_one residue

/-- The value at `q = 0` is additive on `A₀`. -/
theorem evalZero_add {x y : RatFunc ℚ} (hx : x ∈ regularAtZero) (hy : y ∈ regularAtZero) :
    evalZero (x + y) = evalZero x + evalZero y := by
  rw [evalZero_of_mem hx, evalZero_of_mem hy, evalZero_of_mem (add_mem hx hy)]
  exact map_add residue ⟨x, hx⟩ ⟨y, hy⟩

/-- The value at `q = 0` is multiplicative on `A₀`. -/
theorem evalZero_mul {x y : RatFunc ℚ} (hx : x ∈ regularAtZero) (hy : y ∈ regularAtZero) :
    evalZero (x * y) = evalZero x * evalZero y := by
  rw [evalZero_of_mem hx, evalZero_of_mem hy, evalZero_of_mem (mul_mem hx hy)]
  exact map_mul residue ⟨x, hx⟩ ⟨y, hy⟩

/-- The value at `q = 0` of `-x` is the opposite of the value of `x`. -/
theorem evalZero_neg (x : RatFunc ℚ) : evalZero (-x) = -evalZero x := by
  by_cases hx : x ∈ regularAtZero
  · rw [evalZero_of_mem hx, evalZero_of_mem (neg_mem hx)]
    exact map_neg residue ⟨x, hx⟩
  · have hx' : -x ∉ regularAtZero := fun h => hx (by simpa using neg_mem h)
    have e1 : evalZero x = 0 := dif_neg hx
    have e2 : evalZero (-x) = 0 := dif_neg hx'
    rw [e1, e2, neg_zero]

/-- The value at `q = 0` of a difference of elements of `A₀`. -/
theorem evalZero_sub {x y : RatFunc ℚ} (hx : x ∈ regularAtZero) (hy : y ∈ regularAtZero) :
    evalZero (x - y) = evalZero x - evalZero y := by
  rw [sub_eq_add_neg, evalZero_add hx (neg_mem hy), evalZero_neg, sub_eq_add_neg]

/-- The value at `q = 0` of a power of an element of `A₀`. -/
theorem evalZero_pow {x : RatFunc ℚ} (hx : x ∈ regularAtZero) (n : ℕ) :
    evalZero (x ^ n) = evalZero x ^ n := by
  rw [evalZero_of_mem hx, evalZero_of_mem (pow_mem hx n)]
  exact map_pow residue ⟨x, hx⟩ n

/-- The value at `q = 0` of a finite sum of elements of `A₀`. -/
theorem evalZero_sum {ι : Type*} (s : Finset ι) (f : ι → RatFunc ℚ)
    (hf : ∀ j ∈ s, f j ∈ regularAtZero) :
    evalZero (∑ j ∈ s, f j) = ∑ j ∈ s, evalZero (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      evalZero_add (hf j (Finset.mem_insert_self j s))
        (sum_mem fun k hk => hf k (Finset.mem_insert_of_mem hk)),
      ih fun k hk => hf k (Finset.mem_insert_of_mem hk)]

/-- The value at `q = 0` of a rational number is itself. -/
@[simp] theorem evalZero_algebraMap (c : ℚ) : evalZero (algebraMap ℚ (RatFunc ℚ) c) = c := by
  rw [evalZero_of_mem (Subalgebra.algebraMap_mem _ _)]
  exact residue.commutes c

/-- For `x` regular at `0`: the value at `q = 0` is `c` exactly when `x ∈ c + q A₀`. -/
theorem evalZero_eq_iff {x : RatFunc ℚ} (hx : x ∈ regularAtZero) (c : ℚ) :
    evalZero x = c ↔
      ∃ y ∈ regularAtZero, x = algebraMap ℚ (RatFunc ℚ) c + RatFunc.X * y := by
  rw [evalZero_of_mem hx, residue_eq_iff]

/-- For `x` regular at `0`: the value at `q = 0` vanishes exactly when `x ∈ q A₀`. -/
theorem evalZero_eq_zero_iff {x : RatFunc ℚ} (hx : x ∈ regularAtZero) :
    evalZero x = 0 ↔ ∃ y ∈ regularAtZero, x = RatFunc.X * y := by
  rw [evalZero_of_mem hx, residue_eq_zero_iff]

/-- For `x` regular at `0`: the value at `q = 0` is `1` exactly when `x ∈ 1 + q A₀`. -/
theorem evalZero_eq_one_iff {x : RatFunc ℚ} (hx : x ∈ regularAtZero) :
    evalZero x = 1 ↔ ∃ y ∈ regularAtZero, x = 1 + RatFunc.X * y := by
  rw [evalZero_of_mem hx, residue_eq_one_iff]

/-- The value at `q = 0` of an element of `q A₀` is `0`. -/
theorem evalZero_X_mul {y : RatFunc ℚ} (hy : y ∈ regularAtZero) :
    evalZero (RatFunc.X * y) = 0 :=
  (evalZero_eq_zero_iff (mul_mem X_mem_regularAtZero hy)).mpr ⟨y, hy, rfl⟩

/-- The value at `q = 0` of `q` is `0`. -/
@[simp] theorem evalZero_X : evalZero (RatFunc.X : RatFunc ℚ) = 0 := by
  have h := evalZero_X_mul (one_mem regularAtZero)
  rwa [mul_one] at h

/-- The value at `q = 0` of an element of `1 + q A₀` is `1`. -/
theorem evalZero_one_add_X_mul {y : RatFunc ℚ} (hy : y ∈ regularAtZero) :
    evalZero (1 + RatFunc.X * y) = 1 :=
  (evalZero_eq_one_iff (add_mem (one_mem _) (mul_mem X_mem_regularAtZero hy))).mpr ⟨y, hy, rfl⟩

/-- The value at `q = 0` of a unit at `q = 0` is not zero. -/
theorem IsRegularUnit.evalZero_ne_zero {u : RatFunc ℚ} (hu : IsRegularUnit u) :
    evalZero u ≠ 0 := by
  rw [evalZero_of_mem hu.mem]
  exact hu.residue_ne_zero

/-- An element of `A₀` is a unit at `q = 0` exactly when its value at `q = 0` is not zero. -/
theorem isRegularUnit_iff_evalZero_ne_zero {u : RatFunc ℚ} (hu : u ∈ regularAtZero) :
    IsRegularUnit u ↔ evalZero u ≠ 0 := by
  constructor
  · exact fun h => h.evalZero_ne_zero
  · intro h
    rw [evalZero_of_mem hu] at h
    exact isRegularUnit_of_residue_ne_zero hu h

/-! ### Nakayama's lemma -/

/-- `q` lies in the Jacobson radical of `A₀`. -/
theorem X_mem_jacobson_bot : (⟨RatFunc.X, X_mem_regularAtZero⟩ : regularAtZero) ∈
    Ideal.jacobson (⊥ : Ideal regularAtZero) := by
  rw [Ideal.mem_jacobson_bot]
  intro y
  rw [isUnit_iff_residue_ne_zero, map_add, map_mul, residue_X, zero_mul, zero_add, map_one]
  exact one_ne_zero

section Nakayama

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]

/-- `q L` is the product of `L` with the ideal of `A₀` generated by `q`. -/
theorem X_smul_eq_span_smul (L : Submodule regularAtZero V) :
    (RatFunc.X : RatFunc ℚ) • L =
      (Ideal.span {(⟨RatFunc.X, X_mem_regularAtZero⟩ : regularAtZero)}) • L := by
  rw [Submodule.ideal_span_singleton_smul]
  ext x
  rw [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_smul_pointwise_iff_exists]
  rfl

/-- **Nakayama's lemma** over `A₀`: a finitely generated `A₀`-submodule `L` with
`L ≤ N + q L` is contained in `N`. -/
theorem le_of_le_sup_X_smul {L N : Submodule regularAtZero V} (hL : L.FG)
    (h : L ≤ N ⊔ (RatFunc.X : RatFunc ℚ) • L) : L ≤ N := by
  rw [X_smul_eq_span_smul] at h
  refine Submodule.le_of_le_smul_of_le_jacobson_bot hL ?_ h
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact X_mem_jacobson_bot

/-- Nakayama's lemma over `A₀`: a submodule `N` of a finitely generated `A₀`-module `L` with
`L ≤ N + q L` is all of `L`. -/
theorem eq_of_le_of_le_sup_X_smul {L N : Submodule regularAtZero V} (hL : L.FG) (hN : N ≤ L)
    (h : L ≤ N ⊔ (RatFunc.X : RatFunc ℚ) • L) : N = L :=
  le_antisymm hN (le_of_le_sup_X_smul hL h)

end Nakayama

/-! ### Sums of squares -/

/-- If `∑ c j * x j ^ 2` is regular at `0` with all `c j ∈ 1 + q A₀`, then every `x j` is
regular at `0`: at a pole of highest order the leading coefficients would give a vanishing sum
of squares of rational numbers. -/
theorem mem_regularAtZero_of_sum_mul_sq_mem {ι : Type*} (s : Finset ι) (c x : ι → RatFunc ℚ)
    (hc : ∀ j ∈ s, ∃ y ∈ regularAtZero, c j = 1 + RatFunc.X * y)
    (h : ∑ j ∈ s, c j * x j ^ 2 ∈ regularAtZero) : ∀ j ∈ s, x j ∈ regularAtZero := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨j₁, hj₁, hx₁⟩ := hcon
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hx₁0 : x j₁ ≠ 0 := by
    intro h0
    exact hx₁ (h0 ▸ zero_mem _)
  -- the least order `m` among the nonzero `x j`
  set t := s.filter fun j => x j ≠ 0 with ht
  have hj₁t : j₁ ∈ t := Finset.mem_filter.mpr ⟨hj₁, hx₁0⟩
  obtain ⟨j₂, hj₂t, hmin⟩ :=
    Finset.exists_min_image t (fun j => ord (x j)) ⟨j₁, hj₁t⟩
  set m := ord (x j₂) with hm
  have hm_neg : m < 0 := by
    have h1 := hmin j₁ hj₁t
    have h2 := (mem_regularAtZero_iff_ord hx₁0).not.mp hx₁
    omega
  have hj₂s : j₂ ∈ s := (Finset.mem_filter.mp hj₂t).1
  have hx₂0 : x j₂ ≠ 0 := (Finset.mem_filter.mp hj₂t).2
  -- rescale
  have hy : ∀ j ∈ s, RatFunc.X ^ (-m) * x j ∈ regularAtZero := by
    intro j hj
    by_cases h0 : x j = 0
    · rw [h0, mul_zero]
      exact zero_mem _
    · rw [mem_regularAtZero_iff_ord (mul_ne_zero (zpow_ne_zero _ hX) h0), ord_X_zpow_mul' _ h0]
      have := hmin j (Finset.mem_filter.mpr ⟨hj, h0⟩)
      omega
  have hy₂ : IsRegularUnit (RatFunc.X ^ (-m) * x j₂) := by
    rw [isRegularUnit_iff_ord (mul_ne_zero (zpow_ne_zero _ hX) hx₂0), ord_X_zpow_mul' _ hx₂0]
    omega
  have hcm : ∀ j ∈ s, c j ∈ regularAtZero := by
    intro j hj
    obtain ⟨y, hy, hcy⟩ := hc j hj
    rw [hcy]
    exact add_mem (one_mem _) (mul_mem X_mem_regularAtZero hy)
  have hc1 : ∀ j ∈ s, evalZero (c j) = 1 := by
    intro j hj
    obtain ⟨y, hy, hcy⟩ := hc j hj
    rw [hcy]
    exact evalZero_one_add_X_mul hy
  have hsum : ∑ j ∈ s, c j * (RatFunc.X ^ (-m) * x j) ^ 2 =
      RatFunc.X * (RatFunc.X ^ (-2 * m - 1) * ∑ j ∈ s, c j * x j ^ 2) := by
    rw [← mul_assoc, ← zpow_one_add₀ hX, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : (1 + (-2 * m - 1) : ℤ) = -m + -m := by ring
    rw [e, zpow_add₀ hX]
    ring
  have h0 : evalZero (∑ j ∈ s, c j * (RatFunc.X ^ (-m) * x j) ^ 2) = 0 := by
    rw [hsum]
    exact evalZero_X_mul (mul_mem (X_zpow_mem_regularAtZero (by omega)) h)
  rw [evalZero_sum s _ fun j hj => mul_mem (hcm j hj) (pow_mem (hy j hj) 2)] at h0
  have h1 : ∑ j ∈ s, evalZero (RatFunc.X ^ (-m) * x j) ^ 2 = 0 := by
    rw [← h0]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [evalZero_mul (hcm j hj) (pow_mem (hy j hj) 2), hc1 j hj, one_mul, evalZero_pow (hy j hj)]
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp h1 j₂ hj₂s
  exact hy₂.evalZero_ne_zero ((pow_eq_zero_iff two_ne_zero).mp h2)

/-- If `∑ c j * x j ^ 2 ∈ 1 + q A₀` with all `c j ∈ 1 + q A₀` and the value at `q = 0` of
`x j₀` has square `1`, then every other `x j` lies in `q A₀`. -/
theorem exists_eq_X_mul_of_sum_mul_sq {ι : Type*} (s : Finset ι) (c x : ι → RatFunc ℚ)
    (hc : ∀ j ∈ s, ∃ y ∈ regularAtZero, c j = 1 + RatFunc.X * y)
    (h : ∃ y ∈ regularAtZero, ∑ j ∈ s, c j * x j ^ 2 = 1 + RatFunc.X * y)
    {j₀ : ι} (hj₀ : j₀ ∈ s) (h₀ : evalZero (x j₀) ^ 2 = 1) :
    ∀ j ∈ s, j ≠ j₀ → ∃ y ∈ regularAtZero, x j = RatFunc.X * y := by
  classical
  obtain ⟨y, hy, hsum⟩ := h
  have hmem : ∑ j ∈ s, c j * x j ^ 2 ∈ regularAtZero := by
    rw [hsum]
    exact add_mem (one_mem _) (mul_mem X_mem_regularAtZero hy)
  have hx := mem_regularAtZero_of_sum_mul_sq_mem s c x hc hmem
  have hcm : ∀ j ∈ s, c j ∈ regularAtZero := by
    intro j hj
    obtain ⟨y, hy, hcy⟩ := hc j hj
    rw [hcy]
    exact add_mem (one_mem _) (mul_mem X_mem_regularAtZero hy)
  have hc1 : ∀ j ∈ s, evalZero (c j) = 1 := by
    intro j hj
    obtain ⟨y, hy, hcy⟩ := hc j hj
    rw [hcy]
    exact evalZero_one_add_X_mul hy
  have h1 : ∑ j ∈ s, evalZero (x j) ^ 2 = 1 := by
    have h2 : evalZero (∑ j ∈ s, c j * x j ^ 2) = 1 := by
      rw [hsum]
      exact evalZero_one_add_X_mul hy
    rw [evalZero_sum s _ fun j hj => mul_mem (hcm j hj) (pow_mem (hx j hj) 2)] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [evalZero_mul (hcm j hj) (pow_mem (hx j hj) 2), hc1 j hj, one_mul, evalZero_pow (hx j hj)]
  rw [← Finset.add_sum_erase s _ hj₀, h₀, add_eq_left] at h1
  intro j hj hne
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp h1 j
    (Finset.mem_erase.mpr ⟨hne, hj⟩)
  exact (evalZero_eq_zero_iff (hx j hj)).mp ((pow_eq_zero_iff two_ne_zero).mp h2)


end Crystal
