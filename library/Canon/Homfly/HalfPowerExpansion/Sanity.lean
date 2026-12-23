/-
Tests of the expansion in powers of the square root of `q` and of monomial substitution.
-/
import Canon.Homfly.HalfPowerExpansion
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Tests of `Homfly.halfPowerExpansion` and `Homfly.IsMonomialSubstitution`

The expansion has the values `a ↦ X`, `q ↦ v ^ 2`, the geometric series at `q = 0` and the series
of the unknot. The substitution is computed on monomials, is single-valued, adds monomials that
land on one power, is empty where it is undefined, and gives back the expansion of a rational
function from its series in `q`.
-/

noncomputable section

namespace Homfly.HalfPowerSanity

open scoped LaurentPolynomial

/-- The monomial series `c q ^ j a ^ l`. -/
def monomial (c j l : ℤ) : LaurentSeries (LaurentPolynomial ℤ) :=
  HahnSeries.single j (LaurentPolynomial.C c * LaurentPolynomial.T l)

/-- The coefficients of a monomial series. -/
theorem coeff_monomial (c j l i m : ℤ) :
    ((monomial c j l).coeff i).coeff m = if i = j ∧ m = l then c else 0 := by
  rw [monomial, HahnSeries.coeff_single, ← LaurentPolynomial.single_eq_C_mul_T]
  by_cases h : i = j
  · rw [if_pos h, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hm : l = m
    · rw [if_pos hm, if_pos ⟨h, hm.symm⟩]
    · rw [if_neg hm, if_neg fun h' => hm h'.2.symm]
  · rw [if_neg h, if_neg fun h' => h h'.1]
    simp

/-- The geometric series `1 + q + q ^ 2 + …`. -/
def geometric : LaurentSeries (LaurentPolynomial ℤ) :=
  HahnSeries.ofPowerSeries ℤ (LaurentPolynomial ℤ) (PowerSeries.mk fun _ => 1)

/-- The coefficients of the geometric series. -/
theorem coeff_geometric (i m : ℤ) :
    (geometric.coeff i).coeff m = if 0 ≤ i ∧ m = 0 then 1 else 0 := by
  by_cases h : 0 ≤ i
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [geometric, PowerSeries.coeff_coe, if_neg (by omega), Int.natAbs_natCast,
      PowerSeries.coeff_mk, ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
    simp [eq_comm]
  · rw [geometric, PowerSeries.coeff_coe, if_pos (by omega)]
    simp [h]

/-- The doubling of exponents that the expansion applies to series in `q`. -/
def double : LaurentSeries (RatFunc ℚ) →+* LaurentSeries (RatFunc ℚ) :=
  HahnSeries.embDomainRingHom doubleExponent (fun x y h => mul_left_cancel₀ two_ne_zero h)
    (fun x y => by simp [doubleExponent])

/-- Doubling as an order embedding. -/
def doubleEmb : ℤ ↪o ℤ :=
  OrderEmbedding.ofStrictMono (fun x => 2 * x) fun x y h => by dsimp; omega

/-- A doubled series is the series moved along the order embedding. -/
theorem double_apply (S : LaurentSeries (RatFunc ℚ)) :
    double S = HahnSeries.embDomain doubleEmb S :=
  rfl

/-- An even coefficient of a doubled series. -/
theorem double_coeff_even (S : LaurentSeries (RatFunc ℚ)) (i : ℤ) :
    (double S).coeff (2 * i) = S.coeff i := by
  rw [double_apply, show (2 : ℤ) * i = doubleEmb i from rfl, HahnSeries.embDomain_coeff]

/-- An odd coefficient of a doubled series. -/
theorem double_coeff_odd (S : LaurentSeries (RatFunc ℚ)) (i : ℤ) :
    (double S).coeff (2 * i + 1) = 0 := by
  rw [double_apply, HahnSeries.embDomain_of_notMem_range]
  rintro ⟨y, hy⟩
  have : 2 * y = 2 * i + 1 := hy
  omega

/-- A doubled monomial. -/
theorem double_single (i : ℤ) (r : RatFunc ℚ) :
    double (HahnSeries.single i r) = HahnSeries.single (2 * i) r := by
  rw [double_apply, HahnSeries.embDomain_single]
  rfl

/-- The expansion is the doubled expansion at `q = 0`. -/
theorem halfPowerExpansion_eq (x : AQField) :
    halfPowerExpansion x = double (DAHA.TypeA.rightOrderHom x) :=
  rfl

/-- The variable `a` goes to `X`, in degree zero. -/
theorem halfPowerExpansion_a :
    halfPowerExpansion (AQField.a : AQField) = HahnSeries.C RatFunc.X := by
  rw [halfPowerExpansion_eq, AQField.a, AQField.var, Units.val_mk0, DAHA.TypeA.rightOrderHom,
    IsFractionRing.lift_algebraMap]
  simp [DAHA.TypeA.expansionHom, HahnSeries.C_apply, double_single]

/-- The variable `q` goes to `v ^ 2`. -/
theorem halfPowerExpansion_q :
    halfPowerExpansion (AQField.q : AQField) = HahnSeries.single 2 1 := by
  rw [halfPowerExpansion_eq, AQField.q, AQField.var, Units.val_mk0, DAHA.TypeA.rightOrderHom,
    IsFractionRing.lift_algebraMap]
  simp [DAHA.TypeA.expansionHom, double_single]

/-- Odd powers of `v` do not occur. -/
theorem halfPowerExpansion_coeff_odd (x : AQField) {e : ℤ} (he : Odd e) :
    (halfPowerExpansion x).coeff e = 0 := by
  obtain ⟨t, rfl⟩ := he
  rw [halfPowerExpansion_eq, double_coeff_odd]

/-- The expansion loses nothing. -/
theorem halfPowerExpansion_injective : Function.Injective halfPowerExpansion :=
  halfPowerExpansion.injective

/-- The series `1 + v ^ 2 + v ^ 4 + …` of `1 / (1 - q)`. -/
theorem halfPowerExpansion_geometric_coeff (e : ℤ) :
    (halfPowerExpansion (1 - (AQField.q : AQField))⁻¹).coeff e =
      if 0 ≤ e ∧ Even e then 1 else 0 := by
  have hq : double (HahnSeries.ofPowerSeries ℤ (RatFunc ℚ) (1 - PowerSeries.X)) =
      1 - HahnSeries.single (2 : ℤ) (1 : RatFunc ℚ) := by
    rw [map_sub, map_sub, map_one, map_one, HahnSeries.ofPowerSeries_X, double_single, mul_one]
  have h1 : halfPowerExpansion (1 - (AQField.q : AQField))⁻¹ =
      double (HahnSeries.ofPowerSeries ℤ (RatFunc ℚ) (PowerSeries.mk 1)) := by
    rw [map_inv₀, map_sub, map_one, halfPowerExpansion_q]
    refine inv_eq_of_mul_eq_one_left ?_
    rw [← hq, ← map_mul, ← map_mul, PowerSeries.mk_one_mul_one_sub_eq_one, map_one, map_one]
  rw [h1]
  rcases Int.even_or_odd' e with ⟨t, rfl | rfl⟩
  · rw [double_coeff_even, PowerSeries.coeff_coe]
    by_cases ht : 0 ≤ t
    · rw [if_neg (by omega), if_pos ⟨by omega, ⟨t, by ring⟩⟩, PowerSeries.coeff_mk, Pi.one_apply]
    · rw [if_pos (by omega), if_neg fun h => by omega]
  · rw [double_coeff_odd, if_neg]
    rintro ⟨-, s, hs⟩
    omega

/-- The series of the unknot `(a - a⁻¹) / (q - q⁻¹)` starts with `(a⁻¹ - a) v ^ 2`. -/
theorem halfPowerExpansion_unknot_coeff_two :
    (halfPowerExpansion (((AQField.a : AQField) - (AQField.a : AQField)⁻¹) /
      ((AQField.q : AQField) - (AQField.q : AQField)⁻¹))).coeff 2 = RatFunc.X⁻¹ - RatFunc.X := by
  set x := halfPowerExpansion (((AQField.a : AQField) - (AQField.a : AQField)⁻¹) /
    ((AQField.q : AQField) - (AQField.q : AQField)⁻¹)) with hx
  have hinv : (HahnSeries.single (2 : ℤ) (1 : RatFunc ℚ))⁻¹ = HahnSeries.single (-2) 1 :=
    inv_eq_of_mul_eq_one_left (by simp [HahnSeries.single_mul_single])
  have hne : HahnSeries.single (2 : ℤ) (1 : RatFunc ℚ) - HahnSeries.single (-2) 1 ≠ 0 := by
    intro h
    simpa using congrArg (fun s => s.coeff 2) h
  have hmul : x * (HahnSeries.single (2 : ℤ) (1 : RatFunc ℚ) - HahnSeries.single (-2) 1) =
      HahnSeries.C (RatFunc.X - RatFunc.X⁻¹) := by
    rw [hx, map_div₀, map_sub, map_sub, map_inv₀, map_inv₀, halfPowerExpansion_a,
      halfPowerExpansion_q, hinv, div_mul_cancel₀ _ hne, map_sub, map_inv₀]
  have hcoeff : ∀ e, x.coeff (e - 2) - x.coeff (e + 2) =
      (HahnSeries.C (RatFunc.X - RatFunc.X⁻¹) : LaurentSeries (RatFunc ℚ)).coeff e := by
    intro e
    rw [← hmul, mul_sub, HahnSeries.coeff_sub]
    conv_rhs =>
      congr
      · rw [show e = (e - 2) + 2 by ring, HahnSeries.coeff_mul_single_add, mul_one]
      · rw [show e = (e + 2) + (-2) by ring, HahnSeries.coeff_mul_single_add, mul_one]
  have hlow : x.coeff (-2) = 0 := by
    by_contra hc
    have key : ∀ n : ℕ, x.coeff (-2 - 4 * (n : ℤ)) = x.coeff (-2) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have := hcoeff (-4 - 4 * (n : ℤ))
        rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega), sub_eq_zero] at this
        rw [← ih, show -2 - 4 * ((n + 1 : ℕ) : ℤ) = -4 - 4 * (n : ℤ) - 2 by push_cast; ring,
          show -2 - 4 * (n : ℤ) = -4 - 4 * (n : ℤ) + 2 by ring]
        exact this
    obtain ⟨n, hn⟩ : ∃ n : ℕ, -2 - 4 * (n : ℤ) < x.order :=
      ⟨(-2 - x.order).toNat + 1, by push_cast; omega⟩
    exact hc (key n ▸ HahnSeries.coeff_eq_zero_of_lt_order hn)
  have h := hcoeff 0
  rw [HahnSeries.C_apply, HahnSeries.coeff_single_same, zero_sub, zero_add, hlow, zero_sub] at h
  rw [← neg_sub, ← h, neg_neg]

/-- A substitution has at most one result. -/
theorem isMonomialSubstitution_unique {A B : ℤˣ × ℤ × ℤ}
    {χ : LaurentSeries (LaurentPolynomial ℤ)} {S S' : LaurentSeries (RatFunc ℚ)}
    (h : IsMonomialSubstitution A B χ S) (h' : IsMonomialSubstitution A B χ S') : S = S' :=
  HahnSeries.ext (funext fun e => by rw [(h e).2, (h' e).2])

/-- A monomial goes to the product of the powers of the images, with its coefficient and the
signs. -/
theorem isMonomialSubstitution_monomial (A B : ℤˣ × ℤ × ℤ) (c j l : ℤ) :
    IsMonomialSubstitution A B (monomial c j l)
      (HahnSeries.single (A.2.2 * j + B.2.2 * l)
        (((c * ((A.1 ^ j * B.1 ^ l : ℤˣ) : ℤ) : ℤ) : RatFunc ℚ) *
          RatFunc.X ^ (A.2.1 * j + B.2.1 * l))) := by
  intro e
  constructor
  · refine (Set.finite_singleton (j, l)).subset ?_
    rintro ⟨i, m⟩ ⟨-, hm⟩
    rw [coeff_monomial] at hm
    by_contra hne
    exact hm (if_neg fun h => hne (Prod.ext h.1 h.2))
  · rw [finsum_eq_single _ (j, l) fun p hp => ?_]
    · by_cases he : A.2.2 * j + B.2.2 * l = e
      · subst he
        rw [finsum_eq_if, if_pos rfl, coeff_monomial, if_pos ⟨rfl, rfl⟩, HahnSeries.coeff_single_same]
      · rw [finsum_eq_if, if_neg he, HahnSeries.coeff_single_of_ne (Ne.symm he)]
    · rw [coeff_monomial, if_neg fun h => hp (Prod.ext h.1 h.2), finsum_eq_if]
      simp

/-- The example `q ↦ v ^ 2`, `a ↦ -a ^ (-2) v ^ (-4)`: the monomial `3 q a` goes to
`-3 a ^ (-2) v ^ (-2)`. -/
theorem isMonomialSubstitution_example :
    IsMonomialSubstitution (1, 0, 2) (-1, -2, -4) (monomial 3 1 1)
      (HahnSeries.single (-2) (-3 * RatFunc.X ^ (-2 : ℤ))) := by
  simpa using isMonomialSubstitution_monomial (1, 0, 2) (-1, -2, -4) 3 1 1

/-- Monomials that go to one power are added, with their signs: `q ^ 2 + a` is killed by
`q ↦ v ^ 2`, `a ↦ -v ^ 4`. -/
theorem isMonomialSubstitution_cancel :
    IsMonomialSubstitution (1, 0, 2) (-1, 0, 4) (monomial 1 2 0 + monomial 1 0 1) 0 := by
  have hc : ∀ p : ℤ × ℤ,
      (((monomial 1 2 0 + monomial 1 0 1).coeff p.1).coeff p.2 : ℤ) =
        if p = (2, 0) ∨ p = (0, 1) then 1 else 0 := by
    rintro ⟨i, m⟩
    simp only [HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_monomial, Prod.mk.injEq]
    split_ifs <;> omega
  intro e
  constructor
  · refine ((Set.finite_singleton ((0, 1) : ℤ × ℤ)).insert (2, 0)).subset fun p hp => ?_
    have := hp.2
    rw [hc] at this
    by_contra h
    exact this (if_neg (by simpa using h))
  · rw [HahnSeries.coeff_zero,
      finsum_eq_sum_of_support_subset _ (s := {((2, 0) : ℤ × ℤ), (0, 1)}) fun p hp => ?_]
    · rw [Finset.sum_insert (by decide), Finset.sum_singleton]
      by_cases he : (4 : ℤ) = e
      · rw [finsum_eq_if, if_pos (by simpa using he), finsum_eq_if, if_pos (by simpa using he), hc, hc]
        norm_num
      · rw [finsum_eq_if, if_neg (by simpa using he), finsum_eq_if, if_neg (by simpa using he), add_zero]
    · by_contra h
      refine hp ?_
      simp only [hc]
      rw [if_neg (by simpa using h), finsum_eq_if]
      simp

/-- Where infinitely many monomials go to one power there is no result. -/
theorem not_isMonomialSubstitution_geometric (S : LaurentSeries (RatFunc ℚ)) :
    ¬IsMonomialSubstitution (1, 0, 0) (1, 0, 0) geometric S := by
  intro h
  refine ((Set.infinite_range_of_injective (f := fun n : ℕ => (((n : ℤ), 0) : ℤ × ℤ))
    (by intro a b hab; simpa using hab)).mono ?_) (h 0).1
  rintro _ ⟨n, rfl⟩
  exact ⟨by simp, by rw [coeff_geometric, if_pos ⟨by simp, rfl⟩]; exact one_ne_zero⟩

/-- The series `1 + q t ^ 2 + q ^ 2 t ^ 4 + …`. -/
def diagonal : LaurentSeries (LaurentPolynomial ℤ) :=
  HahnSeries.ofPowerSeries ℤ (LaurentPolynomial ℤ)
    (PowerSeries.mk fun j => LaurentPolynomial.T (2 * j))

/-- On the series `1 + q t ^ 2 + …` the substitution `q ↦ v ^ 2`, `t ↦ v⁻¹` has no result, as every
monomial goes to `1`. -/
theorem not_isMonomialSubstitution_diagonal (S : LaurentSeries (RatFunc ℚ)) :
    ¬IsMonomialSubstitution (1, 0, 2) (1, 0, -1) diagonal S := by
  intro h
  refine ((Set.infinite_range_of_injective (f := fun n : ℕ => (((n : ℤ), 2 * (n : ℤ)) : ℤ × ℤ))
    (by intro a b hab; simpa using hab)).mono ?_) (h 0).1
  rintro _ ⟨n, rfl⟩
  refine ⟨by ring, ?_⟩
  change (diagonal.coeff n).coeff (2 * n) ≠ 0
  rw [diagonal, PowerSeries.coeff_coe, if_neg (by omega), Int.natAbs_natCast, PowerSeries.coeff_mk,
    LaurentPolynomial.T_apply, if_pos rfl]
  exact one_ne_zero

/-- On the series in `q` of a rational function, `q ↦ v ^ 2`, `a ↦ a` gives its expansion. -/
theorem isMonomialSubstitution_halfPowerExpansion :
    IsMonomialSubstitution (1, 0, 2) (1, 1, 0) geometric
      (halfPowerExpansion (1 - (AQField.q : AQField))⁻¹) := by
  intro e
  constructor
  · refine (Set.finite_singleton ((e / 2, 0) : ℤ × ℤ)).subset ?_
    rintro ⟨i, m⟩ ⟨hi, hm⟩
    rw [coeff_geometric] at hm
    have h : 0 ≤ i ∧ m = 0 := by
      by_contra h
      exact hm (if_neg h)
    simp only [mul_comm (2 : ℤ), zero_mul, add_zero] at hi
    simp [h.2, ← hi]
  · rw [halfPowerExpansion_geometric_coeff, finsum_eq_single _ ((e / 2, 0) : ℤ × ℤ) fun p hp => ?_]
    · rw [finsum_eq_if, coeff_geometric]
      simp only [zero_mul, mul_zero, add_zero, and_true, Int.even_iff]
      split_ifs <;> first | omega | simp
    · rw [finsum_eq_if]
      split_ifs with hpe
      · rw [coeff_geometric, if_neg fun h => hp (Prod.ext ?_ h.2)]
        · simp
        · simp only [zero_mul, add_zero] at hpe
          omega
      · rfl

end Homfly.HalfPowerSanity

end
