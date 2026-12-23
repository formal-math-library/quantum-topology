import Canon.Algebra.Polynomial.LaurentMonic
import Canon.Algebra.Polynomial.LaurentMonicAndDegree
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

namespace LaurentPolynomial.MonicSanity

open scoped LaurentPolynomial

section Coefficients

variable {R : Type*} [Semiring R]

/-- The coefficients of `C a * T n`: `a` at the exponent `n` and `0` elsewhere. -/
theorem coeff_C_mul_T (a : R) (n m : ℤ) :
    (C a * T n : R[T;T⁻¹]).coeff m = if n = m then a else 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- The coefficients of `T n`: `1` at the exponent `n` and `0` elsewhere. -/
theorem coeff_T (n m : ℤ) : (T n : R[T;T⁻¹]).coeff m = if n = m then 1 else 0 := by
  rw [T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- The coefficients of a constant: `a` at the exponent `0` and `0` elsewhere. -/
theorem coeff_C (a : R) (m : ℤ) : (C a : R[T;T⁻¹]).coeff m = if 0 = m then a else 0 := by
  rw [← single_eq_C, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- The coefficients of `1`. -/
theorem coeff_one (m : ℤ) : (1 : R[T;T⁻¹]).coeff m = if 0 = m then 1 else 0 := by
  rw [← T_zero, coeff_T]

/-- Multiplying by `C u * T k` shifts the exponents by `k` and multiplies the coefficients by
`u`. -/
theorem coeff_C_mul_T_mul (u : R) (k : ℤ) (f : R[T;T⁻¹]) (m : ℤ) :
    (C u * T k * f).coeff m = u * f.coeff (m - k) := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single_mul_apply, neg_add_eq_sub]

end Coefficients

section Characterisations

variable {R : Type*} [CommSemiring R]

/-- Being monic without the order vocabulary: some exponent `n` carries a non-zero coefficient,
every coefficient above it vanishes, and the coefficient at `n` is a unit. -/
theorem isTopMonic_iff_exists_coeff (f : R[T;T⁻¹]) :
    IsTopMonic f ↔
      ∃ n : ℤ, f.coeff n ≠ 0 ∧ (∀ m : ℤ, n < m → f.coeff m = 0) ∧ IsUnit (f.coeff n) := by
  constructor
  · rintro ⟨n, ⟨hn, hub⟩, hu⟩
    refine ⟨n, hn, fun m hm => ?_, hu⟩
    by_contra hc
    exact absurd (hub hc) (not_le.mpr hm)
  · rintro ⟨n, hn, h, hu⟩
    refine ⟨n, ⟨hn, fun m hm => ?_⟩, hu⟩
    by_contra hc
    exact hm (h m (not_le.mp hc))

/-- Being monic through Mathlib's `LaurentPolynomial.degree`: the degree is an integer `n`, and
the coefficient of `T n` is a unit. -/
theorem isTopMonic_iff_exists_degree_eq (f : R[T;T⁻¹]) :
    IsTopMonic f ↔ ∃ n : ℤ, f.degree = n ∧ IsUnit (f.coeff n) := by
  constructor
  · rintro ⟨n, ⟨hn, hub⟩, hu⟩
    refine ⟨n, le_antisymm (Finset.max_le fun m hm => ?_)
      (Finset.le_max (Finsupp.mem_support_iff.mpr hn)), hu⟩
    exact WithBot.coe_le_coe.mpr (hub (Finsupp.mem_support_iff.mp hm))
  · rintro ⟨n, hn, hu⟩
    refine ⟨n, ⟨Finsupp.mem_support_iff.mp (Finset.mem_of_max hn), fun m hm => ?_⟩, hu⟩
    have hle := Finset.le_max (Finsupp.mem_support_iff.mpr hm)
    rw [show f.coeff.support.max = f.degree from rfl, hn] at hle
    exact WithBot.coe_le_coe.mp hle

/-- The top coefficient does not depend on a choice: in a monic Laurent polynomial, every
non-zero coefficient with only zero coefficients above it is a unit. -/
theorem isUnit_coeff_of_isTopMonic {f : R[T;T⁻¹]} (hf : IsTopMonic f) {n : ℤ}
    (hn : f.coeff n ≠ 0) (h : ∀ m : ℤ, n < m → f.coeff m = 0) : IsUnit (f.coeff n) := by
  obtain ⟨k, ⟨hk, hub⟩, hu⟩ := hf
  have hkn : k ≤ n := by
    by_contra hc
    exact hk (h k (not_le.mp hc))
  rw [le_antisymm (hub hn) hkn]
  exact hu

/-- A non-zero coefficient that is not a unit, with only zero coefficients above it, shows that
a Laurent polynomial is not monic. -/
theorem not_isTopMonic_of_coeff {f : R[T;T⁻¹]} {n : ℤ} (hn : f.coeff n ≠ 0)
    (h : ∀ m : ℤ, n < m → f.coeff m = 0) (hu : ¬ IsUnit (f.coeff n)) : ¬ IsTopMonic f :=
  fun hf => hu (isUnit_coeff_of_isTopMonic hf hn h)

/-- The zero Laurent polynomial is not monic, over every commutative semiring. -/
theorem not_isTopMonic_zero : ¬ IsTopMonic (0 : R[T;T⁻¹]) := by
  rintro ⟨n, ⟨hn, -⟩, -⟩
  exact hn rfl

/-- Over the zero ring nothing is monic. -/
theorem not_isTopMonic_of_subsingleton [Subsingleton R] (f : R[T;T⁻¹]) : ¬ IsTopMonic f := by
  rintro ⟨n, ⟨hn, -⟩, -⟩
  exact hn (Subsingleton.elim _ _)

/-- The same predicate as the first component of `monicAndDegree`, which reads the top
coefficient at `highestExponent`. -/
theorem isTopMonic_iff_monicAndDegree_fst (f : R[T;T⁻¹]) :
    IsTopMonic f ↔ (monicAndDegree f).1 := by
  constructor
  · rintro ⟨n, hn, hu⟩
    refine ⟨fun h0 => hn.1 (by rw [h0]; rfl), ?_⟩
    rw [highestExponent, hn.csSup_eq]
    exact hu
  · rintro ⟨h0, hu⟩
    have hne : {i : ℤ | f.coeff i ≠ 0}.Nonempty := by
      by_contra hc
      refine h0 (LaurentPolynomial.ext fun a => ?_)
      by_contra ha
      exact hc ⟨a, ha⟩
    have hbdd : BddAbove {i : ℤ | f.coeff i ≠ 0} := by
      obtain ⟨b, hb⟩ := f.coeff.support.bddAbove
      exact ⟨b, fun i hi => hb (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hi))⟩
    exact ⟨_, ⟨Int.csSup_mem hne hbdd, fun i hi => le_csSup hbdd hi⟩, hu⟩

end Characterisations

section Monomials

variable {R : Type*} [CommSemiring R] [Nontrivial R]

/-- A monomial `a t^k` is monic exactly when `a` is a unit. -/
theorem isTopMonic_C_mul_T_iff (a : R) (k : ℤ) : IsTopMonic (C a * T k) ↔ IsUnit a := by
  rw [isTopMonic_iff_exists_coeff]
  constructor
  · rintro ⟨n, hn, -, hu⟩
    rw [coeff_C_mul_T] at hn hu
    by_cases hkn : k = n
    · rwa [if_pos hkn] at hu
    · rw [if_neg hkn] at hn
      exact absurd rfl hn
  · intro ha
    refine ⟨k, ?_, fun m hm => ?_, ?_⟩
    · rw [coeff_C_mul_T, if_pos rfl]
      exact ha.ne_zero
    · rw [coeff_C_mul_T, if_neg hm.ne]
    · rwa [coeff_C_mul_T, if_pos rfl]

/-- Every power `t^k` of the variable, of positive or negative exponent, is monic. -/
theorem isTopMonic_T (k : ℤ) : IsTopMonic (T k : R[T;T⁻¹]) := by
  have h := (isTopMonic_C_mul_T_iff (1 : R) k).mpr isUnit_one
  rwa [map_one, one_mul] at h

/-- The constant `1` is monic. -/
theorem isTopMonic_one : IsTopMonic (1 : R[T;T⁻¹]) := by
  rw [← T_zero]
  exact isTopMonic_T 0

/-- A constant is monic exactly when it is a unit of the coefficient ring. -/
theorem isTopMonic_C_iff (a : R) : IsTopMonic (C a : R[T;T⁻¹]) ↔ IsUnit a := by
  rw [← isTopMonic_C_mul_T_iff a 0, T_zero, mul_one]

end Monomials

/-- The polynomial `1 - t^d` of Lemma 2.8 (1) is monic exactly when `d ≠ 0`, over every
non-trivial commutative ring: for `d > 0` its top coefficient is `-1`, for `d < 0` it is `1`,
and for `d = 0` the polynomial is zero. -/
theorem isTopMonic_one_sub_T_iff {S : Type*} [CommRing S] [Nontrivial S] (d : ℤ) :
    IsTopMonic (1 - T d : S[T;T⁻¹]) ↔ d ≠ 0 := by
  have hc : ∀ m : ℤ, (1 - T d : S[T;T⁻¹]).coeff m =
      (if 0 = m then 1 else 0) - (if d = m then 1 else 0) := fun m => by
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_one, coeff_T]
  constructor
  · rintro hf rfl
    rw [T_zero, sub_self] at hf
    exact not_isTopMonic_zero hf
  · intro hd
    rw [isTopMonic_iff_exists_coeff]
    rcases lt_or_gt_of_ne hd with hneg | hpos
    · refine ⟨0, ?_, fun m hm => ?_, ?_⟩
      · rw [hc, if_pos rfl, if_neg hd, sub_zero]
        exact one_ne_zero
      · rw [hc, if_neg (by omega), if_neg (by omega), sub_zero]
      · rw [hc, if_pos rfl, if_neg hd, sub_zero]
        exact isUnit_one
    · refine ⟨d, ?_, fun m hm => ?_, ?_⟩
      · rw [hc, if_neg (Ne.symm hd), if_pos rfl, zero_sub]
        exact neg_ne_zero.mpr one_ne_zero
      · rw [hc, if_neg (by omega), if_neg (by omega), sub_zero]
      · rw [hc, if_neg (Ne.symm hd), if_pos rfl, zero_sub]
        exact isUnit_one.neg

/-- Over `ℤ`, `1 - t` is monic although its top coefficient is `-1` and not `1`. -/
theorem isTopMonic_one_sub_T_one_int : IsTopMonic (1 - T 1 : ℤ[T;T⁻¹]) :=
  (isTopMonic_one_sub_T_iff 1).mpr one_ne_zero

section Integers

/-- Over `ℤ`, `t + 2` is monic: the top coefficient is `1`, while the bottom coefficient `2` is
not a unit. -/
theorem isTopMonic_T_one_add_C_two_int : IsTopMonic (T 1 + C 2 : ℤ[T;T⁻¹]) := by
  have hc : ∀ m : ℤ, (T 1 + C 2 : ℤ[T;T⁻¹]).coeff m =
      (if 1 = m then 1 else 0) + (if 0 = m then 2 else 0) := fun m => by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_T, coeff_C]
  refine (isTopMonic_iff_exists_coeff _).mpr ⟨1, ?_, fun m hm => ?_, ?_⟩
  · rw [hc]
    norm_num
  · rw [hc, if_neg (by omega), if_neg (by omega), add_zero]
  · rw [hc]
    norm_num

/-- Over `ℤ`, `2t + 1` is not monic: the top coefficient is `2`, although the bottom
coefficient `1` is a unit. -/
theorem not_isTopMonic_C_two_mul_T_one_add_one_int :
    ¬ IsTopMonic (C 2 * T 1 + 1 : ℤ[T;T⁻¹]) := by
  have hc : ∀ m : ℤ, (C 2 * T 1 + 1 : ℤ[T;T⁻¹]).coeff m =
      (if 1 = m then 2 else 0) + (if 0 = m then 1 else 0) := fun m => by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul_T, coeff_one]
  refine not_isTopMonic_of_coeff (n := 1) ?_ (fun m hm => ?_) ?_
  · rw [hc]
    norm_num
  · rw [hc, if_neg (by omega), if_neg (by omega), add_zero]
  · rw [hc, Int.isUnit_iff]
    norm_num

/-- Over `ℤ`, `2t⁻² + t` is monic: the top exponent is `1`, with coefficient `1`, although the
exponent of largest absolute value is `-2`, with coefficient `2`. -/
theorem isTopMonic_C_two_mul_T_neg_two_add_T_one_int :
    IsTopMonic (C 2 * T (-2) + T 1 : ℤ[T;T⁻¹]) := by
  have hc : ∀ m : ℤ, (C 2 * T (-2) + T 1 : ℤ[T;T⁻¹]).coeff m =
      (if -2 = m then 2 else 0) + (if 1 = m then 1 else 0) := fun m => by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul_T, coeff_T]
  refine (isTopMonic_iff_exists_coeff _).mpr ⟨1, ?_, fun m hm => ?_, ?_⟩
  · rw [hc]
    norm_num
  · rw [hc, if_neg (by omega), if_neg (by omega), add_zero]
  · rw [hc]
    norm_num

/-- The Alexander polynomial `-t + 3 - t⁻¹` of the figure-eight knot, a fibered knot, is monic:
its top coefficient is `-1`. -/
theorem isTopMonic_figureEight : IsTopMonic (-T 1 + C 3 - T (-1) : ℤ[T;T⁻¹]) := by
  have hc : ∀ m : ℤ, (-T 1 + C 3 - T (-1) : ℤ[T;T⁻¹]).coeff m =
      -(if 1 = m then 1 else 0) + (if 0 = m then 3 else 0) - (if -1 = m then 1 else 0) :=
    fun m => by
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, coeff_T, coeff_C,
        coeff_T]
  refine (isTopMonic_iff_exists_coeff _).mpr ⟨1, ?_, fun m hm => ?_, ?_⟩
  · rw [hc]
    norm_num
  · rw [hc, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    norm_num
  · rw [hc, Int.isUnit_iff]
    norm_num

/-- The Alexander polynomial `2t - 3 + 2t⁻¹` of the knot `5_2`, which is not fibered, is not
monic: its top coefficient is `2`. -/
theorem not_isTopMonic_fiveTwo : ¬ IsTopMonic (C 2 * T 1 - C 3 + C 2 * T (-1) : ℤ[T;T⁻¹]) := by
  have hc : ∀ m : ℤ, (C 2 * T 1 - C 3 + C 2 * T (-1) : ℤ[T;T⁻¹]).coeff m =
      (if 1 = m then 2 else 0) - (if 0 = m then 3 else 0) + (if -1 = m then 2 else 0) :=
    fun m => by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_sub,
        Finsupp.sub_apply, coeff_C_mul_T, coeff_C, coeff_C_mul_T]
  refine not_isTopMonic_of_coeff (n := 1) ?_ (fun m hm => ?_) ?_
  · rw [hc]
    norm_num
  · rw [hc, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    norm_num
  · rw [hc, Int.isUnit_iff]
    norm_num

/-- Over `ℤ`, monic means that the top coefficient is `1` or `-1`, as the introduction of the
source glosses it. -/
theorem isTopMonic_int_iff (f : ℤ[T;T⁻¹]) :
    IsTopMonic f ↔ ∃ n : ℤ, f.degree = n ∧ (f.coeff n = 1 ∨ f.coeff n = -1) := by
  rw [isTopMonic_iff_exists_degree_eq]
  exact exists_congr fun n => and_congr_right fun _ => Int.isUnit_iff

end Integers

section Fields

/-- Over a field the monic Laurent polynomials are the non-zero ones. -/
theorem isTopMonic_iff_ne_zero {K : Type*} [Field K] (f : K[T;T⁻¹]) : IsTopMonic f ↔ f ≠ 0 := by
  constructor
  · rintro hf rfl
    exact not_isTopMonic_zero hf
  · intro hf
    obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.mp (mt degree_eq_bot_iff.mp hf)
    refine (isTopMonic_iff_exists_degree_eq f).mpr ⟨n, hn.symm, ?_⟩
    exact isUnit_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Finset.mem_of_max hn.symm))

/-- Over `ℚ` the constant `2` is monic: its top coefficient is a unit other than `1` and
`-1`. -/
theorem isTopMonic_C_two_rat : IsTopMonic (C 2 : ℚ[T;T⁻¹]) :=
  (isTopMonic_C_iff 2).mpr (isUnit_iff_ne_zero.mpr two_ne_zero)

/-- Over the field with five elements, `2t + 1` is monic, while over `ℤ` it is not. -/
theorem isTopMonic_C_two_mul_T_one_add_one_zmod_five :
    IsTopMonic (C 2 * T 1 + 1 : (ZMod 5)[T;T⁻¹]) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [isTopMonic_iff_ne_zero]
  intro h
  have h1 : (C 2 * T 1 + 1 : (ZMod 5)[T;T⁻¹]).coeff 0 = 1 := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul_T, coeff_one,
      if_neg one_ne_zero, if_pos rfl, zero_add]
  rw [h] at h1
  exact zero_ne_one h1

end Fields

section Units

variable {R : Type*} [CommSemiring R]

/-- Multiplying by a unit `u t^k` of the Laurent polynomial ring, `u` a unit of `R`, does not
change whether a Laurent polynomial is monic. Twisted Alexander polynomials are defined only up
to such factors, so the predicate makes sense for them. -/
theorem isTopMonic_C_mul_T_mul_iff (u : Rˣ) (k : ℤ) (f : R[T;T⁻¹]) :
    IsTopMonic (C (u : R) * T k * f) ↔ IsTopMonic f := by
  simp only [isTopMonic_iff_exists_coeff, coeff_C_mul_T_mul]
  constructor
  · rintro ⟨n, hn, h, hu⟩
    refine ⟨n - k, fun h0 => hn (by rw [h0, mul_zero]), fun m hm => ?_,
      (Units.isUnit_units_mul u _).mp hu⟩
    have := h (m + k) (by omega)
    rwa [add_sub_cancel_right, Units.mul_right_eq_zero] at this
  · rintro ⟨n, hn, h, hu⟩
    refine ⟨n + k, ?_, fun m hm => ?_, ?_⟩
    · rw [add_sub_cancel_right]
      exact fun h0 => hn ((Units.mul_right_eq_zero u).mp h0)
    · rw [h (m - k) (by omega), mul_zero]
    · rw [add_sub_cancel_right]
      exact (Units.isUnit_units_mul u _).mpr hu

/-- A product of monic Laurent polynomials is monic: the top coefficients multiply. In
particular the powers `(1 - t^d)^b` of Lemma 2.8 (2) are monic. -/
theorem isTopMonic_mul {f g : R[T;T⁻¹]} (hf : IsTopMonic f) (hg : IsTopMonic g) :
    IsTopMonic (f * g) := by
  classical
  obtain ⟨n, hn, hfn, hun⟩ := (isTopMonic_iff_exists_coeff f).mp hf
  obtain ⟨k, hk, hgk, huk⟩ := (isTopMonic_iff_exists_coeff g).mp hg
  have hzero : ∀ i j : ℤ, n + k < i + j → f.coeff i * g.coeff j = 0 := fun i j hij => by
    rcases lt_or_ge n i with hi | hi
    · rw [hfn i hi, zero_mul]
    · rw [hgk j (by omega), mul_zero]
  have htop : (f * g).coeff (n + k) = f.coeff n * g.coeff k := by
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_eq_single n]
    · rw [Finsupp.sum, Finset.sum_eq_single k]
      · rw [if_pos rfl]
      · intro j _ hj
        rw [if_neg (by omega)]
      · intro hk'
        exact absurd (Finsupp.mem_support_iff.mpr hk) hk'
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      change (if i + j = n + k then f.coeff i * g.coeff j else 0) = 0
      split_ifs with hij
      · rcases lt_or_gt_of_ne hi with hlt | hgt
        · rw [hgk j (by omega), mul_zero]
        · rw [hfn i hgt, zero_mul]
      · rfl
    · intro hn'
      exact absurd (Finsupp.mem_support_iff.mpr hn) hn'
  have hu : IsUnit (f.coeff n * g.coeff k) := hun.mul huk
  refine (isTopMonic_iff_exists_coeff _).mpr ⟨n + k, ?_, fun m hm => ?_, ?_⟩
  · rw [htop]
    have : Nontrivial R := ⟨⟨_, _, hn⟩⟩
    exact hu.ne_zero
  · rw [AddMonoidAlgebra.coeff_mul]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    change (if i + j = m then f.coeff i * g.coeff j else 0) = 0
    split_ifs with hij
    · exact hzero i j (by omega)
    · rfl
  · rwa [htop]

/-- Powers of a monic Laurent polynomial are monic, over a non-trivial ring. -/
theorem isTopMonic_pow [Nontrivial R] {f : R[T;T⁻¹]} (hf : IsTopMonic f) (b : ℕ) :
    IsTopMonic (f ^ b) := by
  induction b with
  | zero => rw [pow_zero]; exact isTopMonic_one
  | succ b ih => rw [pow_succ]; exact isTopMonic_mul ih hf

end Units

section Polynomials

open Polynomial in
/-- On ordinary polynomials, viewed as Laurent polynomials, monic means that Mathlib's leading
coefficient is a unit. -/
theorem isTopMonic_toLaurent_iff {R : Type*} [CommSemiring R] [Nontrivial R] (p : R[X]) :
    IsTopMonic (toLaurent p) ↔ IsUnit p.leadingCoeff := by
  have hcoeff : ∀ j : ℕ, (toLaurent p).coeff (j : ℤ) = p.coeff j := fun j => by
    rw [coeff_toLaurent]
    exact Finsupp.mapDomain_apply Nat.cast_injective _ _
  have hmem : ∀ m : ℤ, (toLaurent p).coeff m ≠ 0 → ∃ j : ℕ, (j : ℤ) = m ∧ p.coeff j ≠ 0 :=
    fun m hm => by
      have hm' := Finsupp.mem_support_iff.mpr hm
      rw [support_coeff_toLaurent, Finset.mem_map] at hm'
      obtain ⟨j, hj, rfl⟩ := hm'
      exact ⟨j, rfl, Polynomial.mem_support_iff.mp hj⟩
  constructor
  · rintro ⟨n, ⟨hn, hub⟩, hu⟩
    obtain ⟨j, rfl, hj⟩ := hmem n hn
    have hdeg : p.natDegree = j := by
      refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hj)
      have hp : p ≠ 0 := fun h0 => hj (by rw [h0, Polynomial.coeff_zero])
      have hlead : (toLaurent p).coeff (p.natDegree : ℤ) ≠ 0 := by
        rw [hcoeff]
        exact Polynomial.leadingCoeff_ne_zero.mpr hp
      exact Int.ofNat_le.mp (hub hlead)
    rw [hcoeff] at hu
    rwa [Polynomial.leadingCoeff, hdeg]
  · intro hu
    refine ⟨p.natDegree, ⟨?_, fun m hm => ?_⟩, ?_⟩
    · change (toLaurent p).coeff (p.natDegree : ℤ) ≠ 0
      rw [hcoeff]
      exact hu.ne_zero
    · obtain ⟨j, rfl, hj⟩ := hmem m hm
      exact Int.ofNat_le.mpr (Polynomial.le_natDegree_of_ne_zero hj)
    · rwa [hcoeff]

open Polynomial in
/-- A polynomial that is monic in Mathlib's sense is monic as a Laurent polynomial. -/
theorem isTopMonic_toLaurent_of_monic {R : Type*} [CommSemiring R] [Nontrivial R] {p : R[X]}
    (hp : p.Monic) : IsTopMonic (toLaurent p) := by
  rw [isTopMonic_toLaurent_iff, hp.leadingCoeff]
  exact isUnit_one

end Polynomials

section Wider

/-- Over the semiring `ℕ`, which the source does not consider, `t + 2` is monic. -/
theorem isTopMonic_T_one_add_C_two_nat : IsTopMonic (T 1 + C 2 : ℕ[T;T⁻¹]) := by
  have hc : ∀ m : ℤ, (T 1 + C 2 : ℕ[T;T⁻¹]).coeff m =
      (if 1 = m then 1 else 0) + (if 0 = m then 2 else 0) := fun m => by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_T, coeff_C]
  refine (isTopMonic_iff_exists_coeff _).mpr ⟨1, ?_, fun m hm => ?_, ?_⟩
  · rw [hc]
    norm_num
  · rw [hc, if_neg (by omega), if_neg (by omega), add_zero]
  · rw [hc]
    norm_num

/-- Over `ℕ`, `2t + 1` is not monic: the only unit of `ℕ` is `1`. -/
theorem not_isTopMonic_C_two_mul_T_one_add_one_nat :
    ¬ IsTopMonic (C 2 * T 1 + 1 : ℕ[T;T⁻¹]) := by
  have hc : ∀ m : ℤ, (C 2 * T 1 + 1 : ℕ[T;T⁻¹]).coeff m =
      (if 1 = m then 2 else 0) + (if 0 = m then 1 else 0) := fun m => by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul_T, coeff_one]
  refine not_isTopMonic_of_coeff (n := 1) ?_ (fun m hm => ?_) ?_
  · rw [hc]
    norm_num
  · rw [hc, if_neg (by omega), if_neg (by omega), add_zero]
  · rw [hc, Nat.isUnit_iff]
    norm_num

/-- Over `ℤ/4`, which is not a domain, `1 + 2t` is a unit of the Laurent polynomial ring, being
its own inverse, and it is not monic: its top coefficient `2` is a zero divisor. Over a domain
the units are the monomials `u t^k` with `u` a unit, and those are monic. -/
theorem isUnit_and_not_isTopMonic_one_add_C_two_mul_T_one_zmod_four :
    IsUnit (1 + C 2 * T 1 : (ZMod 4)[T;T⁻¹]) ∧
      ¬ IsTopMonic (1 + C 2 * T 1 : (ZMod 4)[T;T⁻¹]) := by
  have hc : ∀ m : ℤ, (1 + C 2 * T 1 : (ZMod 4)[T;T⁻¹]).coeff m =
      (if 0 = m then 1 else 0) + (if 1 = m then 2 else 0) := fun m => by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul_T, coeff_one]
  constructor
  · have hsq : (C 2 * T 1 : (ZMod 4)[T;T⁻¹]) * (C 2 * T 1) = 0 := by
      rw [mul_mul_mul_comm, ← map_mul, show (2 : ZMod 4) * 2 = 0 from by decide, map_zero,
        zero_mul]
    have hdbl : (C 2 * T 1 : (ZMod 4)[T;T⁻¹]) + C 2 * T 1 = 0 := by
      rw [← add_mul, ← map_add, show (2 : ZMod 4) + 2 = 0 from by decide, map_zero, zero_mul]
    refine IsUnit.of_mul_eq_one (1 + C 2 * T 1) ?_
    rw [mul_add, add_mul, add_mul, one_mul, one_mul, mul_one, hsq, add_zero, add_assoc, hdbl,
      add_zero]
  · refine not_isTopMonic_of_coeff (n := 1) ?_ (fun m hm => ?_) ?_
    · rw [hc, if_neg zero_ne_one, if_pos rfl, zero_add]
      decide
    · rw [hc, if_neg (by omega), if_neg (by omega), add_zero]
    · rw [hc, if_neg zero_ne_one, if_pos rfl, zero_add]
      intro hu
      obtain ⟨b, hb⟩ := hu.exists_right_inv
      revert b
      decide

end Wider

end LaurentPolynomial.MonicSanity
