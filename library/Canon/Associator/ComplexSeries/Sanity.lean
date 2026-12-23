import Canon.Associator.ComplexSeries
import Canon.Lemmas.KashiwaraVergne.AssCoeffFamily
import Mathlib.Tactic.FinCases

/-!
# Tests for the algebra `ℂ⟨⟨A, B⟩⟩`

A series of `Associator.ComplexSeriesAB` is the same thing as a family of complex numbers
indexed by the words in two letters, with no finiteness condition; sums and complex multiples
are coefficientwise and the product is the concatenation product. The words are the series
with one coefficient `1`, the letters do not commute, the sum of all words is the inverse of
`1 - A - B`, the scalar `i` squares to `-1`, and there are exactly two letters: every series
is a constant plus a series times `A` plus a series times `B`, in exactly one way.

The last section states two of these facts inside the power series over the noncommutative
polynomials, where `ℂ⟨⟨A, B⟩⟩` lies: the inverse of `1 - A - B`, an infinite sum of words, is a
series, and every series is a constant plus a series times `A` plus a series times `B`, so
that only sums of words are series.
-/

namespace Associator.ComplexSeriesABSanity

open KV Finset

/-! ### A series is a family of complex coefficients on the words -/

/-- Taking coefficients is a bijection from `ℂ⟨⟨A, B⟩⟩` onto the families of complex numbers
indexed by the finite words in two letters: a series is determined by its coefficients, and
every family, with no finiteness condition, is the family of coefficients of a series. -/
theorem bijective_coeff :
    Function.Bijective fun (f : ComplexSeriesAB) (w : List (Fin 2)) => Ass.coeff w f :=
  Ass.bijective_coeff

/-- The sum of two series is taken coefficient by coefficient. -/
theorem coeff_add (f g : ComplexSeriesAB) (w : List (Fin 2)) :
    Ass.coeff w (f + g) = Ass.coeff w f + Ass.coeff w g :=
  map_add _ _ _

/-- The multiple of a series by a complex number is taken coefficient by coefficient. -/
theorem coeff_smul (c : ℂ) (f : ComplexSeriesAB) (w : List (Fin 2)) :
    Ass.coeff w (c • f) = c * Ass.coeff w f := by
  rw [map_smul, smul_eq_mul]

/-- The empty word is the unit: the series `1` has coefficient `1` on the empty word and `0`
on every other word. -/
theorem coeff_one (w : List (Fin 2)) :
    Ass.coeff w (1 : ComplexSeriesAB) = if w = [] then 1 else 0 :=
  Ass.coeff_one w

/-- A complex number `c`, as a series, is `c` times the empty word. -/
theorem coeff_algebraMap (c : ℂ) (w : List (Fin 2)) :
    Ass.coeff w (algebraMap ℂ ComplexSeriesAB c) = if w = [] then c else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, Ass.coeff_one]
  split_ifs <;> simp

/-! ### Words and the concatenation product -/

/-- The word `w`, the product of its letters in order, is the series with coefficient `1` on
`w` and `0` on every other word. -/
theorem coeff_prod_map_gen (w v : List (Fin 2)) :
    Ass.coeff v ((w.map Ass.gen).prod : ComplexSeriesAB) = if v = w then 1 else 0 := by
  induction w generalizing v with
  | nil => simpa [eq_comm] using Ass.coeff_one (K := ℂ) v
  | cons x w ih =>
    rw [List.map_cons, List.prod_cons, Ass.coeff_gen_mul]
    cases v with
    | nil => simp
    | cons y v =>
      by_cases hxy : y = x
      · subst hxy
        simp [ih]
      · simp [hxy]

/-- Words multiply by concatenation. -/
theorem prod_map_gen_append (u v : List (Fin 2)) :
    (((u ++ v).map Ass.gen).prod : ComplexSeriesAB) =
      (u.map Ass.gen).prod * (v.map Ass.gen).prod := by
  rw [List.map_append, List.prod_append]

/-- The product is the bilinear extension of concatenation: the coefficient of a word `w` in
`f * g` is the sum, over the finitely many ways of cutting `w` into a beginning and an end, of
the coefficient of the beginning in `f` times the coefficient of the end in `g`. -/
theorem coeff_mul (f g : ComplexSeriesAB) (w : List (Fin 2)) :
    Ass.coeff w (f * g) =
      ∑ i ∈ range (w.length + 1), Ass.coeff (w.take i) f * Ass.coeff (w.drop i) g :=
  Ass.coeff_mul f g w

/-- The product `A B` is the word `A B` and not the word `B A`. -/
theorem coeff_gen_mul_gen :
    Ass.coeff [0, 1] (Ass.gen 0 * Ass.gen 1 : ComplexSeriesAB) = 1 ∧
      Ass.coeff [1, 0] (Ass.gen 0 * Ass.gen 1 : ComplexSeriesAB) = 0 := by
  simp [Ass.coeff_gen_mul, Ass.coeff_gen]

/-- The two letters do not commute: `A B ≠ B A`. -/
theorem gen_mul_gen_ne :
    (Ass.gen 0 * Ass.gen 1 : ComplexSeriesAB) ≠ Ass.gen 1 * Ass.gen 0 := by
  intro h
  have h1 := congrArg (Ass.coeff [0, 1]) h
  simp [Ass.coeff_gen_mul, Ass.coeff_gen] at h1

/-- The square `(A + B) ^ 2 = A A + A B + B A + B B` has coefficient `1` on each of the four
words of length two. -/
theorem coeff_gen_add_gen_sq (w : List (Fin 2)) (hw : w.length = 2) :
    Ass.coeff w ((Ass.gen 0 + Ass.gen 1 : ComplexSeriesAB) ^ 2) = 1 := by
  match w, hw with
  | [a, b], _ =>
    fin_cases a <;> fin_cases b <;>
      simp [pow_two, mul_add, add_mul, Ass.coeff_gen_mul, Ass.coeff_gen]

/-! ### Infinite sums, complex coefficients, two letters -/

/-- The sum of all words in `A` and `B`, an infinite sum, is a series of `ℂ⟨⟨A, B⟩⟩`: it is
the inverse of `1 - A - B`. -/
theorem exists_one_sub_gen_sub_gen_mul_eq_one :
    ∃ f : ComplexSeriesAB, (1 - Ass.gen 0 - Ass.gen 1) * f = 1 ∧ ∀ w, Ass.coeff w f = 1 := by
  obtain ⟨f, hf⟩ := Ass.exists_coeff_eq (K := ℂ) (X := Fin 2) fun _ => 1
  refine ⟨f, Ass.ext fun w => ?_, hf⟩
  rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, Ass.coeff_gen_mul, Ass.coeff_gen_mul, hf, hf,
    Ass.coeff_one]
  cases w with
  | nil => simp
  | cons y w => fin_cases y <;> simp

/-- The coefficients are complex numbers: the constant series `i` squares to `-1`. -/
theorem exists_mul_self_eq_neg_one : ∃ f : ComplexSeriesAB, f * f = -1 :=
  ⟨algebraMap ℂ ComplexSeriesAB Complex.I, by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]⟩

/-- There are exactly two letters: every series is a constant plus a series times `A` plus a
series times `B`. -/
theorem exists_decomposition (f : ComplexSeriesAB) :
    ∃ (c : ℂ) (a b : ComplexSeriesAB),
      f = algebraMap ℂ ComplexSeriesAB c + a * Ass.gen 0 + b * Ass.gen 1 := by
  obtain ⟨a, ha⟩ := Ass.exists_coeff_eq (K := ℂ) (X := Fin 2) fun w => Ass.coeff (w ++ [0]) f
  obtain ⟨b, hb⟩ := Ass.exists_coeff_eq (K := ℂ) (X := Fin 2) fun w => Ass.coeff (w ++ [1]) f
  refine ⟨Ass.coeff [] f, a, b, Ass.ext fun w => ?_⟩
  rw [map_add, map_add, coeff_algebraMap, Ass.coeff_mul_gen, Ass.coeff_mul_gen, ha, hb]
  rcases List.eq_nil_or_concat w with rfl | ⟨l, y, rfl⟩
  · simp
  · fin_cases y <;> simp

/-- The decomposition of a series as a constant plus a series times `A` plus a series times
`B` is unique: the two letters are independent. -/
theorem eq_of_decomposition_eq {c c' : ℂ} {a a' b b' : ComplexSeriesAB}
    (h : algebraMap ℂ ComplexSeriesAB c + a * Ass.gen 0 + b * Ass.gen 1 =
      algebraMap ℂ ComplexSeriesAB c' + a' * Ass.gen 0 + b' * Ass.gen 1) :
    c = c' ∧ a = a' ∧ b = b' := by
  have key : ∀ (c : ℂ) (a b : ComplexSeriesAB) (w : List (Fin 2)),
      Ass.coeff w (algebraMap ℂ ComplexSeriesAB c + a * Ass.gen 0 + b * Ass.gen 1) =
        (if w = [] then c else 0) +
          (if w.getLast? = some 0 then Ass.coeff w.dropLast a else 0) +
          (if w.getLast? = some 1 then Ass.coeff w.dropLast b else 0) := by
    intro c a b w
    rw [map_add, map_add, coeff_algebraMap, Ass.coeff_mul_gen, Ass.coeff_mul_gen]
  refine ⟨?_, Ass.ext fun w => ?_, Ass.ext fun w => ?_⟩
  · have h0 := congrArg (Ass.coeff []) h
    simpa [key] using h0
  · have h0 := congrArg (Ass.coeff (w ++ [0])) h
    simpa [key] using h0
  · have h0 := congrArg (Ass.coeff (w ++ [1])) h
    simpa [key] using h0

/-! ### The algebra inside the power series over the noncommutative polynomials -/

/-- The letters `A` and `B`, the one-letter words placed in degree one, are series of
`ℂ⟨⟨A, B⟩⟩`. -/
theorem monomial_one_ι_mem (x : Fin 2) :
    PowerSeries.monomial 1 (FreeAlgebra.ι ℂ x) ∈ ComplexSeriesAB :=
  (Ass.gen x : ComplexSeriesAB).2

/-- Infinite sums of words are series: `1 - A - B` has an inverse in `ℂ⟨⟨A, B⟩⟩`, the sum of all
words, which is no noncommutative polynomial. -/
theorem exists_one_sub_letters_mul_val_eq_one :
    ∃ f : ComplexSeriesAB,
      (1 - PowerSeries.monomial 1 (FreeAlgebra.ι ℂ (0 : Fin 2)) -
          PowerSeries.monomial 1 (FreeAlgebra.ι ℂ (1 : Fin 2))) *
        (f : PowerSeries (FreeAlgebra ℂ (Fin 2))) = 1 := by
  obtain ⟨f, hf, -⟩ := exists_one_sub_gen_sub_gen_mul_eq_one
  exact ⟨f, congrArg Subtype.val hf⟩

/-- Every series is a sum of words: it is a constant plus a series times the letter `A` plus a
series times the letter `B`. In particular the term of degree `d` is a combination of words of
`d` letters, and the variable of the power series, the empty word placed in degree one, is not
a series. -/
theorem exists_val_eq_const_add_mul_letters (f : ComplexSeriesAB) :
    ∃ (c : ℂ) (a b : ComplexSeriesAB),
      (f : PowerSeries (FreeAlgebra ℂ (Fin 2))) =
        PowerSeries.C (algebraMap ℂ (FreeAlgebra ℂ (Fin 2)) c) +
          (a : PowerSeries (FreeAlgebra ℂ (Fin 2))) *
            PowerSeries.monomial 1 (FreeAlgebra.ι ℂ (0 : Fin 2)) +
          (b : PowerSeries (FreeAlgebra ℂ (Fin 2))) *
            PowerSeries.monomial 1 (FreeAlgebra.ι ℂ (1 : Fin 2)) := by
  obtain ⟨c, a, b, h⟩ := exists_decomposition f
  have h' := congrArg Subtype.val h
  rw [Subalgebra.coe_add, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul,
    Subalgebra.coe_algebraMap, PowerSeries.algebraMap_apply] at h'
  exact ⟨c, a, b, h'⟩

end Associator.ComplexSeriesABSanity
