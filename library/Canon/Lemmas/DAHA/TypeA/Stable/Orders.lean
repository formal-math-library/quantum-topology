/-
The orders at `q = 0` and at `t = 0` through expansions in Laurent series.
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Orders of rational functions in `r` and `v`

A field homomorphism into Laurent series bounds an element from below when its image has no
coefficients before a degree; the coefficient at that degree is then multiplicative.  A bound on
the values at `a = t^N`, for all large `N`, of a polynomial in `a` is a bound on its coefficients
when the image of `t` is a constant of infinite order, and the values tend to the constant
coefficient when it has positive order.

## Main definitions

* `DAHA.TypeA.HasOrderGE`: the lower bounds.
* `DAHA.TypeA.leftOrderHom`, `DAHA.TypeA.rightOrderHom`: the expansions in the first and in the
  second variable.

## Main results

* `DAHA.TypeA.coeff_mul_of_hasOrderGE`: leading coefficients multiply.
* `DAHA.TypeA.hasOrderGE_coeff_of_eval`: bounds of values bound the coefficients.
* `DAHA.TypeA.exists_coeff_eval_eq_coeff_zero`: the values tend to the constant coefficient.
-/

noncomputable section

namespace DAHA.TypeA

variable {K F : Type*} [Field K] [Field F] {φ : K →+* LaurentSeries F} {d e : ℤ} {x y : K}

/-- The image of `x` has no coefficient before the degree `d`. -/
def HasOrderGE (φ : K →+* LaurentSeries F) (d : ℤ) (x : K) : Prop :=
  ∀ i < d, (φ x).coeff i = 0

/-- Zero has every bound. -/
theorem hasOrderGE_zero (φ : K →+* LaurentSeries F) (d : ℤ) : HasOrderGE φ d 0 :=
  fun i _ => by simp

/-- A smaller bound follows. -/
theorem HasOrderGE.mono (h : HasOrderGE φ d x) (hed : e ≤ d) : HasOrderGE φ e x :=
  fun i hi => h i (lt_of_lt_of_le hi hed)

/-- The bound of a sum. -/
theorem HasOrderGE.add (hx : HasOrderGE φ d x) (hy : HasOrderGE φ d y) :
    HasOrderGE φ d (x + y) :=
  fun i hi => by simp [map_add, hx i hi, hy i hi]

/-- The bound of a negative. -/
theorem HasOrderGE.neg (hx : HasOrderGE φ d x) : HasOrderGE φ d (-x) :=
  fun i hi => by simp [map_neg, hx i hi]

/-- The bound of a difference. -/
theorem HasOrderGE.sub (hx : HasOrderGE φ d x) (hy : HasOrderGE φ d y) :
    HasOrderGE φ d (x - y) :=
  fun i hi => by simp [map_sub, hx i hi, hy i hi]

/-- The bound of a finite sum. -/
theorem HasOrderGE.sum {ι : Type*} {s : Finset ι} {f : ι → K}
    (h : ∀ j ∈ s, HasOrderGE φ d (f j)) : HasOrderGE φ d (∑ j ∈ s, f j) :=
  fun i hi => by
    rw [map_sum, HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun j hj => h j hj i hi

/-- The bound of a product. -/
theorem HasOrderGE.mul (hx : HasOrderGE φ d x) (hy : HasOrderGE φ e y) :
    HasOrderGE φ (d + e) (x * y) := fun i hi => by
  rw [map_mul, HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hp
  rcases lt_or_ge p.1 d with h | h
  · exact absurd (hx _ h) h1
  · exact absurd (hy _ (by omega)) h2

/-- **The leading coefficient of a product** is the product of the leading coefficients. -/
theorem coeff_mul_of_hasOrderGE (hx : HasOrderGE φ d x) (hy : HasOrderGE φ e y) :
    (φ (x * y)).coeff (d + e) = (φ x).coeff d * (φ y).coeff e := by
  rw [map_mul, HahnSeries.coeff_mul]
  rw [Finset.sum_eq_single (d, e)]
  · intro p hp hne
    obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hp
    rcases lt_or_ge p.1 d with h | h
    · exact absurd (hx _ h) h1
    rcases lt_or_ge p.2 e with h' | h'
    · exact absurd (hy _ h') h2
    · exact absurd (Prod.ext (by omega) (by omega)) hne
  · intro h
    by_contra hne
    exact h (Finset.mem_antidiagonal.2 ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne, rfl⟩)

/-- An element whose image is a monomial has its degree as a bound. -/
theorem hasOrderGE_of_eq_single {c : F} (h : φ x = HahnSeries.single d c) : HasOrderGE φ d x :=
  fun i hi => by rw [h, HahnSeries.coeff_single_of_ne hi.ne]

/-- The bound of a finite product. -/
theorem HasOrderGE.prod {ι : Type*} {s : Finset ι} {f : ι → K} {g : ι → ℤ}
    (h : ∀ j ∈ s, HasOrderGE φ (g j) (f j)) :
    HasOrderGE φ (∑ j ∈ s, g j) (∏ j ∈ s, f j) ∧
      (φ (∏ j ∈ s, f j)).coeff (∑ j ∈ s, g j) = ∏ j ∈ s, (φ (f j)).coeff (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [Finset.prod_empty, map_one, HahnSeries.coeff_one, if_neg]
      simpa using hi.ne
    · simp
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have ha' := h a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨ha'.mul h1, by rw [coeff_mul_of_hasOrderGE ha' h1, h2]⟩

/-- The bound of an inverse. -/
theorem HasOrderGE.inv (hx : HasOrderGE φ d x) (h0 : (φ x).coeff d ≠ 0) :
    HasOrderGE φ (-d) x⁻¹ ∧ (φ x⁻¹).coeff (-d) = ((φ x).coeff d)⁻¹ := by
  have hx0 : x ≠ 0 := fun e => h0 (by simp [e])
  have hone : ∀ i, (φ (x * x⁻¹)).coeff i = if i = 0 then 1 else 0 := fun i => by
    simp [mul_inv_cancel₀ hx0, HahnSeries.coeff_one]
  set j := (φ x⁻¹).order with hj
  have hy : HasOrderGE φ j x⁻¹ := fun i hi => HahnSeries.coeff_eq_zero_of_lt_order hi
  have hj0 : (φ x⁻¹).coeff j ≠ 0 :=
    HahnSeries.coeff_order_eq_zero.not.2 (by simpa using hx0)
  have hkey := coeff_mul_of_hasOrderGE hx hy
  rw [hone] at hkey
  have hsum : d + j = 0 := by
    by_contra hne
    rw [if_neg hne] at hkey
    exact mul_ne_zero h0 hj0 hkey.symm
  rw [if_pos hsum] at hkey
  rw [show j = -d by omega] at hy hkey
  exact ⟨hy, eq_inv_of_mul_eq_one_right hkey.symm⟩

/-! ### Polynomials in `a = t^N` -/

variable {Q : Polynomial K} {t : K}

/-- The coefficients of the values at powers of `t` when the image of `t` is a constant. -/
theorem coeff_eval_pow {s : F} (ht : φ t = HahnSeries.C s) (N : ℕ) (j : ℤ) :
    (φ (Q.eval (t ^ N))).coeff j =
      ∑ i ∈ Finset.range (Q.natDegree + 1), (φ (Q.coeff i)).coeff j * (s ^ N) ^ i := by
  rw [Polynomial.eval_eq_sum_range, map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, map_pow, ht, ← map_pow, ← map_pow, mul_comm, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, smul_eq_mul, mul_comm]

/-- Values equal in one degree for large `N` give equal coefficients in that degree. -/
theorem coeff_eq_of_eval {P : Polynomial F} {j : ℤ} {s : F} (ht : φ t = HahnSeries.C s)
    (hs : Function.Injective fun N : ℕ => s ^ N) (N₀ : ℕ)
    (h : ∀ N ≥ N₀, (φ (Q.eval (t ^ N))).coeff j = P.eval (s ^ N)) (i : ℕ) :
    (φ (Q.coeff i)).coeff j = P.coeff i := by
  classical
  set R : Polynomial F :=
    ∑ k ∈ Finset.range (Q.natDegree + 1), Polynomial.C ((φ (Q.coeff k)).coeff j) * Polynomial.X ^ k
    with hR
  have hRP : R = P := by
    refine Polynomial.eq_of_infinite_eval_eq R P (Set.infinite_of_injective_forall_mem
      (f := fun N => s ^ (N₀ + N)) (fun a b hab => by simpa using hs hab) fun N => ?_)
    simp only [Set.mem_ofPred_eq, hR, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← h _ (Nat.le_add_right _ _), coeff_eval_pow ht]
  rw [← hRP, hR, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hi
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hi)]
    simp

/-- **Bounds of the values bound the coefficients.** -/
theorem hasOrderGE_coeff_of_eval {s : F} (ht : φ t = HahnSeries.C s)
    (hs : Function.Injective fun N : ℕ => s ^ N) (N₀ : ℕ)
    (h : ∀ N ≥ N₀, HasOrderGE φ d (Q.eval (t ^ N))) (i : ℕ) : HasOrderGE φ d (Q.coeff i) :=
  fun j hj => by
    rw [coeff_eq_of_eval (P := 0) ht hs N₀ (fun N hN => by simp [h N hN j hj]) i]
    simp

/-- **The values tend to the constant coefficient** when the image of `t` has positive order. -/
theorem exists_coeff_eval_eq_coeff_zero (ht : HasOrderGE φ 1 t) (j : ℤ) :
    ∃ N₀, ∀ N ≥ N₀, (φ (Q.eval (t ^ N))).coeff j = (φ (Q.coeff 0)).coeff j := by
  obtain ⟨b, hb⟩ : ∃ b : ℤ, ∀ i ∈ Finset.range Q.natDegree,
      HasOrderGE φ b (Q.coeff (i + 1)) := by
    obtain ⟨b, hb⟩ : ∃ b : ℤ, ∀ i ∈ Finset.range Q.natDegree,
        b ≤ (φ (Q.coeff (i + 1))).order :=
      ⟨-∑ i ∈ Finset.range Q.natDegree, |(φ (Q.coeff (i + 1))).order|, fun i hi => by
        have h1 := Finset.single_le_sum (f := fun i => |(φ (Q.coeff (i + 1))).order|)
          (fun k _ => abs_nonneg _) hi
        have h2 := neg_abs_le (φ (Q.coeff (i + 1))).order
        omega⟩
    exact ⟨b, fun i hi k hk =>
      HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hk (hb i hi))⟩
  refine ⟨(j - b).toNat + 1, fun N hN => ?_⟩
  have hpow : ∀ k : ℕ, HasOrderGE φ (k : ℤ) (t ^ k) := by
    intro k
    have h := (HasOrderGE.prod (φ := φ) (s := Finset.range k) (f := fun _ => t)
      (g := fun _ => 1) fun _ _ => ht).1
    simpa using h
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ', map_add, HahnSeries.coeff_add,
    HasOrderGE.sum (fun i hi => ?_) j (lt_add_one j), zero_add, pow_zero, mul_one]
  refine ((hb i hi).mul (hpow (N * (i + 1)))).mono ?_ |> fun h => by rwa [← pow_mul]
  have : N ≤ N * (i + 1) := Nat.le_mul_of_pos_right N (by omega)
  omega

/-! ### The two expansions -/

/-- The ring map of polynomials in two variables that expands in the variable `i`. -/
def expansionHom (i : Fin 2) : MvPolynomial (Fin 2) ℚ →+* LaurentSeries (RatFunc ℚ) :=
  MvPolynomial.eval₂Hom ((HahnSeries.C).comp (algebraMap ℚ (RatFunc ℚ))) fun j =>
    if j = i then HahnSeries.single 1 1 else HahnSeries.C RatFunc.X

/-- The expansion in a variable is injective. -/
theorem expansionHom_injective (i : Fin 2) : Function.Injective (expansionHom i) := by
  set e : MvPolynomial (Fin 2) ℚ →+* LaurentSeries (RatFunc ℚ) :=
    (HahnSeries.ofPowerSeries ℤ (RatFunc ℚ)).comp
      ((Polynomial.coeToPowerSeries.ringHom).comp
        ((Polynomial.mapRingHom ((algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp
          (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)).toRingEquiv.toRingHom)).comp
          ((MvPolynomial.finSuccEquiv ℚ 1).toRingEquiv.toRingHom.comp
            (MvPolynomial.rename (Equiv.swap i 0)).toRingHom)))
  have he : e = expansionHom i := by
    refine MvPolynomial.ringHom_ext' (RingHom.ext_rat _ _) fun j => ?_
    rcases eq_or_ne j i with rfl | h
    · simp [e, expansionHom, MvPolynomial.finSuccEquiv_X_zero, HahnSeries.ofPowerSeries_X]
    · have hsw : Equiv.swap i 0 j = Fin.succ (0 : Fin 1) := by
        revert h
        revert i j
        decide
      simp only [e, expansionHom, MvPolynomial.eval₂Hom_X', if_neg h, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X, hsw]
      have h1 := MvPolynomial.finSuccEquiv_X_succ (R := ℚ) (j := (0 : Fin 1))
      rw [Fin.succ_zero_eq_one] at h1
      simp [h1]
  intro x y hxy
  rw [← he] at hxy
  simp only [e, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_mapRingHom] at hxy
  have h1 := Polynomial.coe_injective _ (HahnSeries.ofPowerSeries_injective hxy)
  have h2 := Polynomial.map_injective _ (fun a b h =>
    (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)).injective (RatFunc.algebraMap_injective ℚ h)) h1
  exact MvPolynomial.rename_injective _ (Equiv.swap i 0).injective
    ((MvPolynomial.finSuccEquiv ℚ 1).injective h2)

/-- The expansion in the first variable. -/
def leftOrderHom : FractionRing (MvPolynomial (Fin 2) ℚ) →+* LaurentSeries (RatFunc ℚ) :=
  IsFractionRing.lift (expansionHom_injective 0)

/-- The expansion in the second variable. -/
def rightOrderHom : FractionRing (MvPolynomial (Fin 2) ℚ) →+* LaurentSeries (RatFunc ℚ) :=
  IsFractionRing.lift (expansionHom_injective 1)

variable {r v : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
  (hr : (r : FractionRing (MvPolynomial (Fin 2) ℚ)) =
    algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 0))
  (hv : (v : FractionRing (MvPolynomial (Fin 2) ℚ)) =
    algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 1))
include hr hv

/-- The monomials in the expansion in the first variable. -/
theorem leftOrderHom_monomial (a b : ℤ) :
    leftOrderHom ((r ^ a * v ^ b : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) :
      FractionRing (MvPolynomial (Fin 2) ℚ)) = HahnSeries.single a (RatFunc.X ^ b) := by
  rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀,
    map_zpow₀, hr, hv, leftOrderHom, IsFractionRing.lift_algebraMap,
    IsFractionRing.lift_algebraMap]
  simp only [expansionHom, MvPolynomial.eval₂Hom_X', if_true,
    if_neg (show (1 : Fin 2) ≠ 0 by decide)]
  rw [← RatFunc.single_zpow, ← map_zpow₀, HahnSeries.C_apply, HahnSeries.single_mul_single]
  simp

/-- The monomials in the expansion in the second variable. -/
theorem rightOrderHom_monomial (a b : ℤ) :
    rightOrderHom ((r ^ a * v ^ b : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) :
      FractionRing (MvPolynomial (Fin 2) ℚ)) = HahnSeries.single b (RatFunc.X ^ a) := by
  rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀,
    map_zpow₀, hr, hv, rightOrderHom, IsFractionRing.lift_algebraMap,
    IsFractionRing.lift_algebraMap]
  simp only [expansionHom, MvPolynomial.eval₂Hom_X', if_true,
    if_neg (show (0 : Fin 2) ≠ 1 by decide)]
  rw [← RatFunc.single_zpow, ← map_zpow₀, HahnSeries.C_apply, HahnSeries.single_mul_single]
  simp

end DAHA.TypeA
