import Canon.Algebra.Polynomial.MEssentiallyEqual
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Complex.Basic

noncomputable section

open Polynomial

namespace PolynomialMEssentiallyEqualSanity

/-- A polynomial in `ℂ[M][L]` whose value at `M = L = 0` is non-zero is non-zero. -/
lemma ne_zero_of_eval_eval {p : ℂ[X][X]} (h : (p.eval 0).eval 0 ≠ 0) : p ≠ 0 := by
  rintro rfl
  simp at h

/-- `L − 1` is non-zero in `ℂ[M][L]`. -/
lemma X_sub_one_ne_zero : (X - 1 : ℂ[X][X]) ≠ 0 :=
  ne_zero_of_eval_eval (by simp)

/-- `L − 1` written as `L − C 1`, the form `X - C p` of `isMEssentiallyEqual_X_sub_C_iff`. -/
lemma X_sub_one_eq : (X - 1 : ℂ[X][X]) = X - C 1 := by rw [map_one]

/-- The coefficient of `L²` in `L − 1` is `0`. -/
lemma coeff_two_X_sub_one : (X - 1 : ℂ[X][X]).coeff 2 = 0 := by
  simp [coeff_X, coeff_one]

/-- The coefficient of `L²` in `(L − 1)(L + 1)` is `1`. -/
lemma coeff_two_quad_one :
    ((X - 1) * (X + 1) : ℂ[X][X]).coeff 2 = 1 := by
  rw [show ((X - 1) * (X + 1) : ℂ[X][X]) = X ^ 2 - 1 by ring]
  simp [coeff_X_pow, coeff_one]

/-- The coefficient of `L²` in `L (L − 1)` is `1`. -/
lemma coeff_two_quad_two : (X * (X - 1) : ℂ[X][X]).coeff 2 = 1 := by
  rw [show (X * (X - 1) : ℂ[X][X]) = X ^ 2 - X by ring]
  simp [coeff_X_pow, coeff_X]

/-- The coefficient of `L²` in `(L − 1)²` is `1`. -/
lemma coeff_two_quad_three : ((X - 1) ^ 2 : ℂ[X][X]).coeff 2 = 1 := by
  rw [show ((X - 1) ^ 2 : ℂ[X][X]) = X ^ 2 - 2 * X + 1 by ring]
  simp [coeff_X_pow, coeff_X, coeff_one]

/-- Agreement with the elementary form: `f` and `g`
are M-essentially equal iff both are non-zero and `C a * f = C b * g` for non-zero `a, b ∈ ℂ[M]`.
Catalogue: qt-def-m-essentially-equal-polynomials. -/
theorem isMEssentiallyEqual_iff_exists (f g : ℂ[X][X]) :
    f.IsMEssentiallyEqual g ↔
      f ≠ 0 ∧ g ≠ 0 ∧ ∃ a b : ℂ[X], a ≠ 0 ∧ b ≠ 0 ∧ C a * f = C b * g := by
  have hinj : Function.Injective (Polynomial.map (algebraMap ℂ[X] (RatFunc ℂ))) :=
    map_injective _ (RatFunc.algebraMap_injective ℂ)
  constructor
  · rintro ⟨hf, hg, u, hu⟩
    obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
    have hd : algebraMap ℂ[X] (RatFunc ℂ) c.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero c)
    have hnd := RatFunc.num_div_denom c
    rw [div_eq_iff hd] at hnd
    refine ⟨hf, hg, c.num, c.denom, RatFunc.num_ne_zero hc.ne_zero,
      RatFunc.denom_ne_zero c, hinj ?_⟩
    rw [Polynomial.map_mul, Polynomial.map_mul, map_C, map_C, ← hu, ← hcu, hnd, C_mul]
    ring
  · rintro ⟨hf, hg, a, b, ha, hb, h⟩
    refine ⟨hf, hg, ?_⟩
    have ha' : algebraMap ℂ[X] (RatFunc ℂ) a ≠ 0 := RatFunc.algebraMap_ne_zero ha
    have hb' : algebraMap ℂ[X] (RatFunc ℂ) b ≠ 0 := RatFunc.algebraMap_ne_zero hb
    have h' := congrArg (Polynomial.map (algebraMap ℂ[X] (RatFunc ℂ))) h
    rw [Polynomial.map_mul, Polynomial.map_mul, map_C, map_C] at h'
    have hbb : C (algebraMap ℂ[X] (RatFunc ℂ) b) * C (algebraMap ℂ[X] (RatFunc ℂ) b)⁻¹ = 1 := by
      rw [← C_mul, mul_inv_cancel₀ hb', C_1]
    have hu : IsUnit (C (algebraMap ℂ[X] (RatFunc ℂ) a * (algebraMap ℂ[X] (RatFunc ℂ) b)⁻¹)) :=
      isUnit_C.mpr (mul_ne_zero ha' (inv_ne_zero hb')).isUnit
    refine (associated_mul_unit_right _ _ hu).trans (Associated.of_eq ?_)
    rw [C_mul]
    linear_combination C (algebraMap ℂ[X] (RatFunc ℂ) b)⁻¹ * h' +
      g.map (algebraMap ℂ[X] (RatFunc ℂ)) * hbb

/-- Cross-multiplication with non-zero `a, b ∈ ℂ[M]` and `g ≠ 0` gives M-essential equality
(`f ≠ 0` follows).
Catalogue: qt-def-m-essentially-equal-polynomials. -/
theorem isMEssentiallyEqual_of_C_mul_eq {f g : ℂ[X][X]} {a b : ℂ[X]} (ha : a ≠ 0) (hb : b ≠ 0)
    (hg : g ≠ 0) (h : C a * f = C b * g) : f.IsMEssentiallyEqual g := by
  refine (isMEssentiallyEqual_iff_exists f g).mpr ⟨?_, hg, a, b, ha, hb, h⟩
  rintro rfl
  rw [mul_zero, eq_comm, mul_eq_zero, C_eq_zero] at h
  exact h.elim hb hg

/-- Reflexivity: every non-zero polynomial is M-essentially equal to itself.
Catalogue: qt-def-m-essentially-equal-polynomials. -/
theorem isMEssentiallyEqual_refl {f : ℂ[X][X]} (hf : f ≠ 0) : f.IsMEssentiallyEqual f :=
  ⟨hf, hf, Associated.refl _⟩

/-- T6, symmetry.
Catalogue: qt-def-m-essentially-equal-polynomials. -/
theorem isMEssentiallyEqual_symm {f g : ℂ[X][X]} (h : f.IsMEssentiallyEqual g) :
    g.IsMEssentiallyEqual f :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Transitivity.
Catalogue: qt-def-m-essentially-equal-polynomials. -/
theorem isMEssentiallyEqual_trans {f g h : ℂ[X][X]} (hfg : f.IsMEssentiallyEqual g)
    (hgh : g.IsMEssentiallyEqual h) : f.IsMEssentiallyEqual h :=
  ⟨hfg.1, hgh.2.1, hfg.2.2.trans hgh.2.2⟩

/-- Polynomials associated in `ℂ[M][L]` itself, the first non-zero, are M-essentially equal.
Catalogue: qt-def-m-essentially-equal-polynomials. -/
theorem isMEssentiallyEqual_of_associated {f g : ℂ[X][X]} (hf : f ≠ 0) (h : Associated f g) :
    f.IsMEssentiallyEqual g :=
  ⟨hf, h.ne_zero_iff.mp hf, h.map (mapRingHom (algebraMap ℂ[X] (RatFunc ℂ)))⟩

/-- M-essentially equal polynomials have the same coefficients vanishing in each power of `L`
(in particular the same degree in `L`).
Catalogue: qt-def-m-essentially-equal-polynomials. -/
theorem coeff_eq_zero_iff_of_isMEssentiallyEqual {f g : ℂ[X][X]} (h : f.IsMEssentiallyEqual g)
    (n : ℕ) : f.coeff n = 0 ↔ g.coeff n = 0 := by
  obtain ⟨-, -, a, b, ha, hb, h⟩ := (isMEssentiallyEqual_iff_exists f g).mp h
  have hn := congrArg (coeff · n) h
  simp only [coeff_C_mul] at hn
  constructor
  · intro hf
    rw [hf, mul_zero, eq_comm, mul_eq_zero] at hn
    exact hn.resolve_left hb
  · intro hg
    rw [hg, mul_zero, mul_eq_zero] at hn
    exact hn.resolve_left ha

/-- Two monic linear polynomials `L − p`, `L − q` (with `p, q ∈ ℂ[M]`) are M-essentially equal
iff `p = q`: the factor `u ∈ ℂ(M)` is forced to be `1` by the leading coefficients.
Catalogue: qt-def-m-essentially-equal-polynomials. -/
theorem isMEssentiallyEqual_X_sub_C_iff (p q : ℂ[X]) :
    (X - C p).IsMEssentiallyEqual (X - C q) ↔ p = q := by
  constructor
  · intro h
    obtain ⟨-, -, a, b, ha, -, h⟩ := (isMEssentiallyEqual_iff_exists _ _).mp h
    have h1 := congrArg (coeff · 1) h
    have h0 := congrArg (coeff · 0) h
    simp only [coeff_C_mul, coeff_sub, coeff_X_one, coeff_X_zero, coeff_C_zero,
      coeff_C_succ] at h0 h1
    have hpq : a * (p - q) = 0 := by linear_combination -h0 - q * h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hpq).resolve_left ha)
  · rintro rfl
    exact isMEssentiallyEqual_refl (X_sub_C_ne_zero p)

/-- `(M² − 1)(L − 1)` and `L − 1` are M-essentially equal, in both orders.
Catalogue: qt-def-m-essentially-equal-polynomials. -/
theorem isMEssentiallyEqual_T1 :
    ((C X ^ 2 - 1) * (X - 1) : ℂ[X][X]).IsMEssentiallyEqual (X - 1) ∧
      (X - 1 : ℂ[X][X]).IsMEssentiallyEqual ((C X ^ 2 - 1) * (X - 1)) := by
  have h : ((C X ^ 2 - 1) * (X - 1) : ℂ[X][X]).IsMEssentiallyEqual (X - 1) :=
    isMEssentiallyEqual_of_C_mul_eq (a := 1) (b := X ^ 2 - 1) one_ne_zero
      (X_pow_sub_C_ne_zero two_pos 1) X_sub_one_ne_zero (by simp)
  exact ⟨h, isMEssentiallyEqual_symm h⟩

/-- A polynomial printed by Lê, pdf p. 3, as `ε(α_K)` for the right-handed trefoil:
`(M⁴ − 1)(L − 1)(L M⁶ + 1)` is M-essentially equal to `(L − 1)(L M⁶ + 1)`.
Catalogue: qt-def-m-essentially-equal-polynomials. -/
theorem isMEssentiallyEqual_trefoil :
    ((C X ^ 4 - 1) * (X - 1) * (X * C X ^ 6 + 1) : ℂ[X][X]).IsMEssentiallyEqual
      ((X - 1) * (X * C X ^ 6 + 1)) :=
  isMEssentiallyEqual_of_C_mul_eq (a := 1) (b := X ^ 4 - 1) one_ne_zero
    (X_pow_sub_C_ne_zero (by norm_num) 1) (ne_zero_of_eval_eval (by simp))
    (by simp only [map_one, one_mul, map_sub, map_pow]; ring)

/-- `L − 1` and `L + 1` are not M-essentially equal (characteristic `≠ 2`), and `L − 1` and
`(L − 1)(L + 1)` are not, in both orders (degrees `1` and `2`).
Catalogue: qt-def-m-essentially-equal-polynomials. -/
theorem not_isMEssentiallyEqual_T3 :
    ¬ (X - 1 : ℂ[X][X]).IsMEssentiallyEqual (X + 1) ∧
      ¬ (X - 1 : ℂ[X][X]).IsMEssentiallyEqual ((X - 1) * (X + 1)) ∧
      ¬ ((X - 1) * (X + 1) : ℂ[X][X]).IsMEssentiallyEqual (X - 1) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [X_sub_one_eq, show (X + 1 : ℂ[X][X]) = X - C (-1) by rw [map_neg, map_one,
      sub_neg_eq_add], isMEssentiallyEqual_X_sub_C_iff] at h
    have := congrArg (eval 0) h
    norm_num at this
  · have := (coeff_eq_zero_iff_of_isMEssentiallyEqual h 2).mp coeff_two_X_sub_one
    rw [coeff_two_quad_one] at this
    exact one_ne_zero this
  · have := (coeff_eq_zero_iff_of_isMEssentiallyEqual h 2).mpr coeff_two_X_sub_one
    rw [coeff_two_quad_one] at this
    exact one_ne_zero this

/-- `L − 1` and `L − M` are not M-essentially equal, in both orders.
Catalogue: qt-def-m-essentially-equal-polynomials. -/
theorem not_isMEssentiallyEqual_T4 :
    ¬ (X - 1 : ℂ[X][X]).IsMEssentiallyEqual (X - C X) ∧
      ¬ (X - C X : ℂ[X][X]).IsMEssentiallyEqual (X - 1) := by
  have h : ¬ (X - 1 : ℂ[X][X]).IsMEssentiallyEqual (X - C X) := by
    rw [X_sub_one_eq, isMEssentiallyEqual_X_sub_C_iff]
    intro h
    have := congrArg (coeff · 1) h
    simp [coeff_one] at this
  exact ⟨h, fun h' => h (isMEssentiallyEqual_symm h')⟩

/-- Degenerate case, our clause and not in the source: `0` is not M-essentially equal to `0`, nor to
`L − 1`, nor `L − 1` to `0`.
Catalogue: qt-def-m-essentially-equal-polynomials. -/
theorem not_isMEssentiallyEqual_zero :
    ¬ (0 : ℂ[X][X]).IsMEssentiallyEqual 0 ∧ ¬ (0 : ℂ[X][X]).IsMEssentiallyEqual (X - 1) ∧
      ¬ (X - 1 : ℂ[X][X]).IsMEssentiallyEqual 0 :=
  ⟨fun h => h.1 rfl, fun h => h.1 rfl, fun h => h.2.1 rfl⟩

/-- `(M − 1)(L − 1)` and `(M + 1)(L − 1)` ARE M-essentially equal (`a = M + 1`,
`b = M − 1`): the quotient is a genuine fraction in `M`, not a polynomial. Option (d) of the
conventions entry would fail here.
Catalogue: qt-def-m-essentially-equal-polynomials. -/
theorem isMEssentiallyEqual_T9 :
    ((C X - 1) * (X - 1) : ℂ[X][X]).IsMEssentiallyEqual ((C X + 1) * (X - 1)) ∧
      ((C X + 1) * (X - 1) : ℂ[X][X]).IsMEssentiallyEqual ((C X - 1) * (X - 1)) := by
  have h : ((C X - 1) * (X - 1) : ℂ[X][X]).IsMEssentiallyEqual ((C X + 1) * (X - 1)) :=
    isMEssentiallyEqual_of_C_mul_eq (a := X + 1) (b := X - 1) (X_add_C_ne_zero 1)
      (X_sub_C_ne_zero 1) (ne_zero_of_eval_eval (by simp))
      (by simp only [map_add, map_sub, map_one]; ring)
  exact ⟨h, isMEssentiallyEqual_symm h⟩

/-- `L (L − 1)` and `L − 1` are not M-essentially equal, in both orders (degrees `2` and
`1`). Associated up to powers of `L`, as over the Laurent ring, would relate them.
Catalogue: qt-def-m-essentially-equal-polynomials. -/
theorem not_isMEssentiallyEqual_T10 :
    ¬ (X * (X - 1) : ℂ[X][X]).IsMEssentiallyEqual (X - 1) ∧
      ¬ (X - 1 : ℂ[X][X]).IsMEssentiallyEqual (X * (X - 1)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (coeff_eq_zero_iff_of_isMEssentiallyEqual h 2).mpr coeff_two_X_sub_one
    rw [coeff_two_quad_two] at this
    exact one_ne_zero this
  · have := (coeff_eq_zero_iff_of_isMEssentiallyEqual h 2).mp coeff_two_X_sub_one
    rw [coeff_two_quad_two] at this
    exact one_ne_zero this

/-- `M (L − 1)` and `L − 1` ARE M-essentially equal, in both orders (`u = M`).
Catalogue: qt-def-m-essentially-equal-polynomials. -/
theorem isMEssentiallyEqual_T11 :
    (C X * (X - 1) : ℂ[X][X]).IsMEssentiallyEqual (X - 1) ∧
      (X - 1 : ℂ[X][X]).IsMEssentiallyEqual (C X * (X - 1)) := by
  have h : (C X * (X - 1) : ℂ[X][X]).IsMEssentiallyEqual (X - 1) :=
    isMEssentiallyEqual_of_C_mul_eq (a := 1) (b := X) one_ne_zero X_ne_zero X_sub_one_ne_zero
      (by rw [map_one, one_mul])
  exact ⟨h, isMEssentiallyEqual_symm h⟩

/-- `(L − 1)²` and `L − 1` are not M-essentially equal, in both orders, though they have
the same zero set.
Catalogue: qt-def-m-essentially-equal-polynomials. -/
theorem not_isMEssentiallyEqual_T12 :
    ¬ ((X - 1) ^ 2 : ℂ[X][X]).IsMEssentiallyEqual (X - 1) ∧
      ¬ (X - 1 : ℂ[X][X]).IsMEssentiallyEqual ((X - 1) ^ 2) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (coeff_eq_zero_iff_of_isMEssentiallyEqual h 2).mpr coeff_two_X_sub_one
    rw [coeff_two_quad_three] at this
    exact one_ne_zero this
  · have := (coeff_eq_zero_iff_of_isMEssentiallyEqual h 2).mp coeff_two_X_sub_one
    rw [coeff_two_quad_three] at this
    exact one_ne_zero this

/-- `L − M` and `L` are not M-essentially equal (they agree at `M = 0`); `L − M` and
`L − M²` are not (they agree at `M = 1`). Both in both orders.
Catalogue: qt-def-m-essentially-equal-polynomials. -/
theorem not_isMEssentiallyEqual_T13 :
    ¬ (X - C X : ℂ[X][X]).IsMEssentiallyEqual X ∧ ¬ (X : ℂ[X][X]).IsMEssentiallyEqual (X - C X) ∧
      ¬ (X - C X : ℂ[X][X]).IsMEssentiallyEqual (X - C X ^ 2) ∧
      ¬ (X - C X ^ 2 : ℂ[X][X]).IsMEssentiallyEqual (X - C X) := by
  have h1 : ¬ (X - C X : ℂ[X][X]).IsMEssentiallyEqual X := by
    have key := isMEssentiallyEqual_X_sub_C_iff (X : ℂ[X]) 0
    rw [map_zero, sub_zero] at key
    rw [key]
    exact X_ne_zero
  have h2 : ¬ (X - C X : ℂ[X][X]).IsMEssentiallyEqual (X - C X ^ 2) := by
    rw [← map_pow, isMEssentiallyEqual_X_sub_C_iff]
    intro h
    have := congrArg (coeff · 1) h
    simp [coeff_X_pow] at this
  exact ⟨h1, fun h => h1 (isMEssentiallyEqual_symm h), h2, fun h => h2 (isMEssentiallyEqual_symm h)⟩

end PolynomialMEssentiallyEqualSanity
