import Canon.Complexity.Encoding
import Canon.Lemmas.Complexity.Words
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.PowerBasis
import Mathlib.Tactic

/-!
# Tests for the words that write numbers, coordinate vectors and Laurent polynomials

* Reading a word back: the number, the integer and the list of integers that a word denotes
  (`numeralValue`, `intValue`, `readInts`).
* Computed words: vectors of `ℚ³`, rationals and Gaussian rationals, plain and padded; the
  HOMFLY-PT polynomials of the unknot, of the unlink of two components and of the Hopf link.
* Binary numerals, integers and lists: computed values, the value that a word denotes, length,
  leading digit, injectivity, and the link with Mathlib's `Computability.encodeNat`.
* The code of a vector: the integers read from the word, recovery of the vector, injectivity,
  length, the zero vector, power bases of number fields, words that are no code.
* The padded code: width zero, the integers read from the word, the fixed length and when it
  is reached, injectivity.
* The code of a polynomial: sums of monomials in increasing order, the polynomials of the
  figure-eight knot and of the trefoil, recovery of the polynomial, injectivity.
-/

namespace Complexity

open Computability

/-! ### Reading a word back -/

/-- The number that a word denotes when it is read as a binary numeral with the most
significant digit first; a symbol other than the bit `1` counts as the digit `0`. -/
def numeralValue (s : List Γ') : ℕ :=
  s.foldl (fun acc c => 2 * acc + if c = Γ'.bit true then 1 else 0) 0

/-- The integer that a word in sign and magnitude form denotes: the first symbol is the sign
bit, the rest is read by `numeralValue`. -/
def intValue : List Γ' → ℤ
  | [] => 0
  | c :: s => if c = Γ'.bit true then -(numeralValue s : ℤ) else numeralValue s

/-- The list of integers that a word denotes: the word is cut at its commas, and each piece
before a comma is read by `intValue`.  What follows the last comma is not read. -/
def readInts (s : List Γ') : List ℤ :=
  (s.splitOn Γ'.comma).dropLast.map intValue

/-! ### Words of vectors, computed -/

/-- In `ℚ³` with the standard basis, the vector `(1/2, 0, -3/4)` is written
`01,010,00,01,111,0100,`. -/
theorem coordinateCode_basisFun :
    coordinateCode (Pi.basisFun ℚ (Fin 3)) ![mkRat 1 2, 0, mkRat (-6) 8] =
      [Γ'.bit false, Γ'.bit true, Γ'.comma, Γ'.bit false, Γ'.bit true, Γ'.bit false, Γ'.comma,
       Γ'.bit false, Γ'.bit false, Γ'.comma, Γ'.bit false, Γ'.bit true, Γ'.comma,
       Γ'.bit true, Γ'.bit true, Γ'.bit true, Γ'.comma,
       Γ'.bit false, Γ'.bit true, Γ'.bit false, Γ'.bit false, Γ'.comma] := by
  have h : coordinateList (Pi.basisFun ℚ (Fin 3)) ![mkRat 1 2, 0, mkRat (-6) 8] =
      [1, 2, 0, 1, -3, 4] := by
    simp only [coordinateList, List.finRange_succ, List.finRange_zero, List.map_nil,
      List.map_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, Pi.basisFun_repr]
    decide
  rw [coordinateCode, h]
  decide

/-- In the Gaussian rationals `ℚ(i)`, the quadratic algebra over `ℚ` with `i² = -1`, with the
basis `1, i`, the number `-(3/4) i` is written `00,01,111,0100,`. -/
theorem coordinateCode_gaussian :
    coordinateCode (QuadraticAlgebra.basis (-1 : ℚ) 0) ⟨0, mkRat (-6) 8⟩ =
      [Γ'.bit false, Γ'.bit false, Γ'.comma, Γ'.bit false, Γ'.bit true, Γ'.comma,
       Γ'.bit true, Γ'.bit true, Γ'.bit true, Γ'.comma,
       Γ'.bit false, Γ'.bit true, Γ'.bit false, Γ'.bit false, Γ'.comma] := by
  have h : coordinateList (QuadraticAlgebra.basis (-1 : ℚ) 0) ⟨0, mkRat (-6) 8⟩ =
      [0, 1, -3, 4] := by
    simp only [coordinateList, List.finRange_succ, List.finRange_zero, List.map_nil,
      List.map_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, QuadraticAlgebra.basis_repr_apply]
    decide
  rw [coordinateCode, h]
  decide

/-- In the real quadratic field `ℚ(√2)`, the quadratic algebra over `ℚ` with `ω² = 2`, with
the basis `1, √2`, the number `-(5/2) √2` is written `00,01,1101,010,`. -/
theorem coordinateCode_sqrtTwo :
    coordinateCode (QuadraticAlgebra.basis (2 : ℚ) 0) ⟨0, mkRat (-10) 4⟩ =
      [Γ'.bit false, Γ'.bit false, Γ'.comma,
       Γ'.bit false, Γ'.bit true, Γ'.comma,
       Γ'.bit true, Γ'.bit true, Γ'.bit false, Γ'.bit true, Γ'.comma,
       Γ'.bit false, Γ'.bit true, Γ'.bit false, Γ'.comma] := by
  have h : coordinateList (QuadraticAlgebra.basis (2 : ℚ) 0) ⟨0, mkRat (-10) 4⟩ =
      [0, 1, -5, 2] := by
    simp only [coordinateList, List.finRange_succ, List.finRange_zero, List.map_nil,
      List.map_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, QuadraticAlgebra.basis_repr_apply]
    decide
  rw [coordinateCode, h]
  decide

/-- The number field `ℚ` with the basis `1`: the rational `-6/4 = -3/2` is written `111,010,`. -/
theorem coordinateCode_rat :
    coordinateCode (Module.Basis.singleton (Fin 1) ℚ) (mkRat (-6) 4) =
      [Γ'.bit true, Γ'.bit true, Γ'.bit true, Γ'.comma,
       Γ'.bit false, Γ'.bit true, Γ'.bit false, Γ'.comma] := by
  have h : coordinateList (Module.Basis.singleton (Fin 1) ℚ) (mkRat (-6) 4) = [-3, 2] := by
    simp only [coordinateList, List.finRange_succ, List.finRange_zero, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, Module.Basis.singleton_repr]
    decide
  rw [coordinateCode, h]
  decide

/-- The rational `0` is the fraction `0/1`, written `00,01,`. -/
theorem coordinateCode_rat_zero :
    coordinateCode (Module.Basis.singleton (Fin 1) ℚ) 0 =
      [Γ'.bit false, Γ'.bit false, Γ'.comma, Γ'.bit false, Γ'.bit true, Γ'.comma] := by
  have h : coordinateList (Module.Basis.singleton (Fin 1) ℚ) 0 = [0, 1] := by
    simp [coordinateList, List.finRange_succ]
  rw [coordinateCode, h]
  decide

/-- With width `3`, the vector `(1/2, 0, -3/4)` of `ℚ³` is written
`0001,0010,0000,0001,1011,0100,`: every block has a sign bit, three digits and a comma. -/
theorem paddedCoordinateCode_basisFun :
    paddedCoordinateCode (Pi.basisFun ℚ (Fin 3)) 3 ![mkRat 1 2, 0, mkRat (-6) 8] =
      [Γ'.bit false, Γ'.bit false, Γ'.bit false, Γ'.bit true, Γ'.comma,
       Γ'.bit false, Γ'.bit false, Γ'.bit true, Γ'.bit false, Γ'.comma,
       Γ'.bit false, Γ'.bit false, Γ'.bit false, Γ'.bit false, Γ'.comma,
       Γ'.bit false, Γ'.bit false, Γ'.bit false, Γ'.bit true, Γ'.comma,
       Γ'.bit true, Γ'.bit false, Γ'.bit true, Γ'.bit true, Γ'.comma,
       Γ'.bit false, Γ'.bit true, Γ'.bit false, Γ'.bit false, Γ'.comma] := by
  have h : coordinateList (Pi.basisFun ℚ (Fin 3)) ![mkRat 1 2, 0, mkRat (-6) 8] =
      [1, 2, 0, 1, -3, 4] := by
    simp only [coordinateList, List.finRange_succ, List.finRange_zero, List.map_nil,
      List.map_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, Pi.basisFun_repr]
    decide
  rw [paddedCoordinateCode, h]
  decide

/-- With width `2`, the numerals `1`, `2`, `0`, `1`, `3` get two digits and the numeral `4`
keeps its three digits: the vector `(1/2, 0, -3/4)` is written `001,010,000,001,111,0100,`. -/
theorem paddedCoordinateCode_basisFun_narrow :
    paddedCoordinateCode (Pi.basisFun ℚ (Fin 3)) 2 ![mkRat 1 2, 0, mkRat (-6) 8] =
      [Γ'.bit false, Γ'.bit false, Γ'.bit true, Γ'.comma,
       Γ'.bit false, Γ'.bit true, Γ'.bit false, Γ'.comma,
       Γ'.bit false, Γ'.bit false, Γ'.bit false, Γ'.comma,
       Γ'.bit false, Γ'.bit false, Γ'.bit true, Γ'.comma,
       Γ'.bit true, Γ'.bit true, Γ'.bit true, Γ'.comma,
       Γ'.bit false, Γ'.bit true, Γ'.bit false, Γ'.bit false, Γ'.comma] := by
  have h : coordinateList (Pi.basisFun ℚ (Fin 3)) ![mkRat 1 2, 0, mkRat (-6) 8] =
      [1, 2, 0, 1, -3, 4] := by
    simp only [coordinateList, List.finRange_succ, List.finRange_zero, List.map_nil,
      List.map_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, Pi.basisFun_repr]
    decide
  rw [paddedCoordinateCode, h]
  decide

/-- With width `3`, the Gaussian rational `-(3/4) i` is written `0000,0001,1011,0100,`. -/
theorem paddedCoordinateCode_gaussian :
    paddedCoordinateCode (QuadraticAlgebra.basis (-1 : ℚ) 0) 3 ⟨0, mkRat (-6) 8⟩ =
      [Γ'.bit false, Γ'.bit false, Γ'.bit false, Γ'.bit false, Γ'.comma,
       Γ'.bit false, Γ'.bit false, Γ'.bit false, Γ'.bit true, Γ'.comma,
       Γ'.bit true, Γ'.bit false, Γ'.bit true, Γ'.bit true, Γ'.comma,
       Γ'.bit false, Γ'.bit true, Γ'.bit false, Γ'.bit false, Γ'.comma] := by
  have h : coordinateList (QuadraticAlgebra.basis (-1 : ℚ) 0) ⟨0, mkRat (-6) 8⟩ =
      [0, 1, -3, 4] := by
    simp only [coordinateList, List.finRange_succ, List.finRange_zero, List.map_nil,
      List.map_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, QuadraticAlgebra.basis_repr_apply]
    decide
  rw [paddedCoordinateCode, h]
  decide

/-- With width `4`, the number `-(5/2) √2` of `ℚ(√2)` is written
`00000,00001,10101,00010,`. -/
theorem paddedCoordinateCode_sqrtTwo :
    paddedCoordinateCode (QuadraticAlgebra.basis (2 : ℚ) 0) 4 ⟨0, mkRat (-10) 4⟩ =
      [Γ'.bit false, Γ'.bit false, Γ'.bit false, Γ'.bit false, Γ'.bit false, Γ'.comma,
       Γ'.bit false, Γ'.bit false, Γ'.bit false, Γ'.bit false, Γ'.bit true, Γ'.comma,
       Γ'.bit true, Γ'.bit false, Γ'.bit true, Γ'.bit false, Γ'.bit true, Γ'.comma,
       Γ'.bit false, Γ'.bit false, Γ'.bit false, Γ'.bit true, Γ'.bit false, Γ'.comma] := by
  have h : coordinateList (QuadraticAlgebra.basis (2 : ℚ) 0) ⟨0, mkRat (-10) 4⟩ =
      [0, 1, -5, 2] := by
    simp only [coordinateList, List.finRange_succ, List.finRange_zero, List.map_nil,
      List.map_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, QuadraticAlgebra.basis_repr_apply]
    decide
  rw [paddedCoordinateCode, h]
  decide

/-- With width `4`, the rational `-3/2` is written `10011,00010,`. -/
theorem paddedCoordinateCode_rat :
    paddedCoordinateCode (Module.Basis.singleton (Fin 1) ℚ) 4 (mkRat (-6) 4) =
      [Γ'.bit true, Γ'.bit false, Γ'.bit false, Γ'.bit true, Γ'.bit true, Γ'.comma,
       Γ'.bit false, Γ'.bit false, Γ'.bit false, Γ'.bit true, Γ'.bit false, Γ'.comma] := by
  have h : coordinateList (Module.Basis.singleton (Fin 1) ℚ) (mkRat (-6) 4) = [-3, 2] := by
    simp only [coordinateList, List.finRange_succ, List.finRange_zero, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, Module.Basis.singleton_repr]
    decide
  rw [paddedCoordinateCode, h]
  decide

/-! ### Words of polynomials, computed -/

section Monomials

open LaurentPolynomial

/-- If a polynomial is written as a sum of terms `dⱼ z^(mⱼ)` with strictly increasing exponents
`mⱼ`, each `dⱼ` a non-empty sum of terms `c a^i` with strictly increasing exponents `i` and
non-zero coefficients `c`, then its monomial list consists of the triples `mⱼ, i, c` in the
order in which they are given. -/
theorem monomialList_sum (L : List (ℤ × List (ℤ × ℤ)))
    (hr : (L.map Prod.fst).Pairwise (· < ·))
    (hs : ∀ q ∈ L, (q.2.map Prod.fst).Pairwise (· < ·))
    (hc : ∀ q ∈ L, ∀ m ∈ q.2, m.2 ≠ 0) (hne : ∀ q ∈ L, q.2 ≠ []) :
    monomialList (L.map fun q => C (q.2.map fun m => C m.2 * T m.1).sum * T q.1).sum =
      L.flatMap fun q => q.2.flatMap fun m => [q.1, m.1, m.2] := by
  have h := AddMonoidAlgebra.flatMap_sort_support_sum_map_single (R := ℤ) (· ≤ ·) (· ≤ ·)
    (fun j i c => [j, i, c]) L (hr.imp le_of_lt) (hr.imp ne_of_lt)
    (fun q hq => (hs q hq).imp le_of_lt) (fun q hq => (hs q hq).imp ne_of_lt) hc hne
  have e1 : ∀ c i : ℤ, (C c * T i : LaurentPolynomial ℤ) = AddMonoidAlgebra.single i c :=
    fun c i => (single_eq_C_mul_T c i).symm
  have e2 : ∀ (d : LaurentPolynomial ℤ) (j : ℤ),
      (C d * T j : LaurentPolynomial (LaurentPolynomial ℤ)) = AddMonoidAlgebra.single j d :=
    fun d j => (single_eq_C_mul_T d j).symm
  simp only [e1, e2]
  exact h

/-- The constant polynomial `1`, the HOMFLY-PT polynomial of the unknot, is written
`00,00,01,`. -/
theorem monomialCode_one :
    monomialCode 1 = [Γ'.bit false, Γ'.bit false, Γ'.comma, Γ'.bit false, Γ'.bit false,
      Γ'.comma, Γ'.bit false, Γ'.bit true, Γ'.comma] := by
  have h := monomialList_sum [(0, [(0, 1)])] (by decide) (by decide) (by decide) (by decide)
  have e : (1 : LaurentPolynomial (LaurentPolynomial ℤ)) =
      ([((0 : ℤ), [((0 : ℤ), (1 : ℤ))])].map fun q =>
        C (q.2.map fun m => C m.2 * T m.1).sum * T q.1).sum := by
    simp
  rw [monomialCode, e, h]
  decide

/-- The inner variable `a` alone is written `00,01,01,`. -/
theorem monomialCode_inner :
    monomialCode (C (T 1)) = [Γ'.bit false, Γ'.bit false, Γ'.comma, Γ'.bit false, Γ'.bit true,
      Γ'.comma, Γ'.bit false, Γ'.bit true, Γ'.comma] := by
  have h := monomialList_sum [(0, [(1, 1)])] (by decide) (by decide) (by decide) (by decide)
  have e : (C (T 1) : LaurentPolynomial (LaurentPolynomial ℤ)) =
      ([((0 : ℤ), [((1 : ℤ), (1 : ℤ))])].map fun q =>
        C (q.2.map fun m => C m.2 * T m.1).sum * T q.1).sum := by
    simp
  rw [monomialCode, e, h]
  decide

/-- The outer variable `z` alone is written `01,00,01,`: the two variables are told apart. -/
theorem monomialCode_outer :
    monomialCode (T 1) = [Γ'.bit false, Γ'.bit true, Γ'.comma, Γ'.bit false, Γ'.bit false,
      Γ'.comma, Γ'.bit false, Γ'.bit true, Γ'.comma] := by
  have h := monomialList_sum [(1, [(0, 1)])] (by decide) (by decide) (by decide) (by decide)
  have e : (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) =
      ([((1 : ℤ), [((0 : ℤ), (1 : ℤ))])].map fun q =>
        C (q.2.map fun m => C m.2 * T m.1).sum * T q.1).sum := by
    simp
  rw [monomialCode, e, h]
  decide

/-- The polynomial `a + z` is written `00,01,01,01,00,01,`: the monomial `a`, without `z`,
comes before the monomial `z`. -/
theorem monomialCode_inner_add_outer :
    monomialCode (C (T 1) + T 1) =
      [Γ'.bit false, Γ'.bit false, Γ'.comma, Γ'.bit false, Γ'.bit true, Γ'.comma,
       Γ'.bit false, Γ'.bit true, Γ'.comma, Γ'.bit false, Γ'.bit true, Γ'.comma,
       Γ'.bit false, Γ'.bit false, Γ'.comma, Γ'.bit false, Γ'.bit true, Γ'.comma] := by
  have h := monomialList_sum [(0, [(1, 1)]), (1, [(0, 1)])] (by decide) (by decide)
    (by decide) (by decide)
  have e : (C (T 1) + T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) =
      ([((0 : ℤ), [((1 : ℤ), (1 : ℤ))]), (1, [(0, 1)])].map fun q =>
        C (q.2.map fun m => C m.2 * T m.1).sum * T q.1).sum := by
    simp
  rw [monomialCode, e, h]
  decide

/-- The polynomial `(a - a⁻¹) z⁻¹`, the HOMFLY-PT polynomial of the unlink of two components,
is written `11,11,11,11,01,01,`: the monomial `-a⁻¹ z⁻¹` and then the monomial `a z⁻¹`. -/
theorem monomialCode_unlink :
    monomialCode (C (T 1 - T (-1)) * T (-1)) =
      [Γ'.bit true, Γ'.bit true, Γ'.comma, Γ'.bit true, Γ'.bit true, Γ'.comma,
       Γ'.bit true, Γ'.bit true, Γ'.comma, Γ'.bit true, Γ'.bit true, Γ'.comma,
       Γ'.bit false, Γ'.bit true, Γ'.comma, Γ'.bit false, Γ'.bit true, Γ'.comma] := by
  have h := monomialList_sum [(-1, [(-1, -1), (1, 1)])] (by decide) (by decide) (by decide)
    (by decide)
  have e : (C (T 1 - T (-1)) * T (-1) : LaurentPolynomial (LaurentPolynomial ℤ)) =
      ([((-1 : ℤ), [((-1 : ℤ), (-1 : ℤ)), (1, 1)])].map fun q =>
        C (q.2.map fun m => C m.2 * T m.1).sum * T q.1).sum := by
    simp [sub_eq_neg_add]
  rw [monomialCode, e, h]
  decide

/-- The polynomial `(a⁻¹ - a⁻³) z⁻¹ + a⁻¹ z`, the HOMFLY-PT polynomial of the Hopf link with
linking number `1` for the skein relation `a P(L₊) - a⁻¹ P(L₋) = z P(L₀)`, is written
`11,111,11,11,11,01,01,11,01,`: the monomials `-a⁻³ z⁻¹`, `a⁻¹ z⁻¹`, `a⁻¹ z` in this order. -/
theorem monomialCode_hopf :
    monomialCode (C (T (-1) - T (-3)) * T (-1) + C (T (-1)) * T 1) =
      [Γ'.bit true, Γ'.bit true, Γ'.comma, Γ'.bit true, Γ'.bit true, Γ'.bit true, Γ'.comma,
       Γ'.bit true, Γ'.bit true, Γ'.comma, Γ'.bit true, Γ'.bit true, Γ'.comma,
       Γ'.bit true, Γ'.bit true, Γ'.comma, Γ'.bit false, Γ'.bit true, Γ'.comma,
       Γ'.bit false, Γ'.bit true, Γ'.comma, Γ'.bit true, Γ'.bit true, Γ'.comma,
       Γ'.bit false, Γ'.bit true, Γ'.comma] := by
  have h := monomialList_sum [(-1, [(-3, -1), (-1, 1)]), (1, [(-1, 1)])] (by decide)
    (by decide) (by decide) (by decide)
  have e : (C (T (-1) - T (-3)) * T (-1) + C (T (-1)) * T 1 :
      LaurentPolynomial (LaurentPolynomial ℤ)) =
      ([((-1 : ℤ), [((-3 : ℤ), (-1 : ℤ)), (-1, 1)]), (1, [(-1, 1)])].map fun q =>
        C (q.2.map fun m => C m.2 * T m.1).sum * T q.1).sum := by
    simp [sub_eq_neg_add]
  rw [monomialCode, e, h]
  decide

end Monomials

/-! ### Binary numerals -/

theorem binaryNat_zero : binaryNat 0 = [Γ'.bit false] := by decide

theorem binaryNat_one : binaryNat 1 = [Γ'.bit true] := by decide

theorem binaryNat_two : binaryNat 2 = [Γ'.bit true, Γ'.bit false] := by decide

theorem binaryNat_six : binaryNat 6 = [Γ'.bit true, Γ'.bit true, Γ'.bit false] := by decide

theorem binaryNat_eleven :
    binaryNat 11 = [Γ'.bit true, Γ'.bit false, Γ'.bit true, Γ'.bit true] := by decide

theorem binaryNat_of_ne_zero {n : ℕ} (h : n ≠ 0) :
    binaryNat n = (n.bits.map Γ'.bit).reverse := by
  simp [binaryNat, h]

/-- Appending the digit `0` doubles a nonzero number. -/
theorem binaryNat_two_mul {n : ℕ} (h : n ≠ 0) :
    binaryNat (2 * n) = binaryNat n ++ [Γ'.bit false] := by
  have h2 : 2 * n ≠ 0 := by omega
  rw [binaryNat_of_ne_zero h2, binaryNat_of_ne_zero h, Nat.bit0_bits n h]
  simp

/-- Appending the digit `1` sends a nonzero number `n` to `2 * n + 1`. -/
theorem binaryNat_two_mul_add_one {n : ℕ} (h : n ≠ 0) :
    binaryNat (2 * n + 1) = binaryNat n ++ [Γ'.bit true] := by
  have h2 : 2 * n + 1 ≠ 0 := by omega
  rw [binaryNat_of_ne_zero h2, binaryNat_of_ne_zero h, Nat.bit1_bits n]
  simp

theorem numeralValue_append_singleton (s : List Γ') (c : Γ') :
    numeralValue (s ++ [c]) = 2 * numeralValue s + if c = Γ'.bit true then 1 else 0 := by
  simp [numeralValue, List.foldl_append]

/-- The numeral of `n` denotes `n`. -/
theorem numeralValue_binaryNat (n : ℕ) : numeralValue (binaryNat n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> decide
    · obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
      · have hm : m ≠ 0 := by omega
        rw [binaryNat_two_mul hm, numeralValue_append_singleton, ih m (by omega)]
        simp
      · have hm : m ≠ 0 := by omega
        rw [binaryNat_two_mul_add_one hm, numeralValue_append_singleton, ih m (by omega)]
        simp

theorem binaryNat_injective : Function.Injective binaryNat := fun a b h => by
  rw [← numeralValue_binaryNat a, ← numeralValue_binaryNat b, h]

/-- The number of digits: `⌊log₂ n⌋ + 1`, which is `1` at zero. -/
theorem length_binaryNat (n : ℕ) : (binaryNat n).length = Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> decide
    · obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
      · have hm : m ≠ 0 := by omega
        rw [binaryNat_two_mul hm, List.length_append, ih m (by omega)]
        have : Nat.log 2 (2 * m) = Nat.log 2 m + 1 := by
          rw [mul_comm, Nat.log_mul_base (by norm_num) hm]
        simp [this]
      · have hm : m ≠ 0 := by omega
        rw [binaryNat_two_mul_add_one hm, List.length_append, ih m (by omega)]
        have : Nat.log 2 (2 * m + 1) = Nat.log 2 m + 1 := by
          rw [Nat.log_of_one_lt_of_le (by norm_num) (by omega)]
          congr 2
          omega
        simp [this]

/-- No leading zero: the numeral of a nonzero number begins with the digit `1`. -/
theorem head_binaryNat {n : ℕ} (h : n ≠ 0) : (binaryNat n).head? = some (Γ'.bit true) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · interval_cases n
      · exact absurd rfl h
      · decide
    · obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
      · have hm : m ≠ 0 := by omega
        rw [binaryNat_two_mul hm, List.head?_append, ih m (by omega) hm]
        rfl
      · have hm : m ≠ 0 := by omega
        rw [binaryNat_two_mul_add_one hm, List.head?_append, ih m (by omega) hm]
        rfl

/-- A numeral consists of bit symbols only. -/
theorem mem_binaryNat {n : ℕ} {c : Γ'} (h : c ∈ binaryNat n) : ∃ b, c = Γ'.bit b := by
  unfold binaryNat at h
  split_ifs at h
  · exact ⟨false, by simpa using h⟩
  · simp only [List.mem_reverse, List.mem_map] at h
    obtain ⟨b, -, rfl⟩ := h
    exact ⟨b, rfl⟩

/-! ### The link with Mathlib's binary code -/

/-- The numeral of a nonzero number is Mathlib's binary code `Computability.encodeNat` read
backwards: Mathlib writes the least significant bit first, and zero as the empty word. -/
theorem binaryNat_eq_reverse_encodeNat {n : ℕ} (h : n ≠ 0) :
    binaryNat n = ((encodeNat n).map Γ'.bit).reverse := by
  rw [encodeNat_eq_bits, binaryNat_of_ne_zero h]

/-! ### Integers and lists -/

theorem binaryInt_zero : binaryInt 0 = [Γ'.bit false, Γ'.bit false] := by decide

theorem binaryInt_five :
    binaryInt 5 = [Γ'.bit false, Γ'.bit true, Γ'.bit false, Γ'.bit true] := by decide

theorem binaryInt_neg_five :
    binaryInt (-5) = [Γ'.bit true, Γ'.bit true, Γ'.bit false, Γ'.bit true] := by decide

/-- A natural number gets the sign bit `0`. -/
theorem binaryInt_natCast (n : ℕ) : binaryInt n = Γ'.bit false :: binaryNat n := by
  simp [binaryInt]

/-- A negative integer gets the sign bit `1`, before the numeral of its absolute value. -/
theorem binaryInt_neg_succ (n : ℕ) :
    binaryInt (-((n + 1 : ℕ) : ℤ)) = Γ'.bit true :: binaryNat (n + 1) := by
  have h : -((n + 1 : ℕ) : ℤ) < 0 := by omega
  have h' : (-((n + 1 : ℕ) : ℤ)).natAbs = n + 1 := by omega
  simp only [binaryInt, h, h', decide_true]

/-- The word of an integer denotes that integer. -/
theorem intValue_binaryInt (z : ℤ) : intValue (binaryInt z) = z := by
  rcases lt_or_ge z 0 with h | h
  · have : ¬ (0 ≤ z) := by omega
    simp only [binaryInt, intValue, h, decide_true, if_true, numeralValue_binaryNat]
    omega
  · have : ¬ (z < 0) := by omega
    simp only [binaryInt, intValue, this, decide_false, numeralValue_binaryNat]
    simp
    omega

theorem binaryInt_injective : Function.Injective binaryInt := fun a b h => by
  rw [← intValue_binaryInt a, ← intValue_binaryInt b, h]

theorem mem_binaryInt {z : ℤ} {c : Γ'} (h : c ∈ binaryInt z) : ∃ b, c = Γ'.bit b := by
  rcases List.mem_cons.1 h with rfl | h
  · exact ⟨_, rfl⟩
  · exact mem_binaryNat h

theorem comma_notMem_binaryNat (n : ℕ) : Γ'.comma ∉ binaryNat n := fun h => by
  obtain ⟨b, hb⟩ := mem_binaryNat h
  cases hb

theorem comma_notMem_binaryInt (z : ℤ) : Γ'.comma ∉ binaryInt z := fun h => by
  obtain ⟨b, hb⟩ := mem_binaryInt h
  cases hb

theorem natListCode_example :
    natListCode [2, 0, 5] = [Γ'.bit true, Γ'.bit false, Γ'.comma, Γ'.bit false, Γ'.comma,
      Γ'.bit true, Γ'.bit false, Γ'.bit true, Γ'.comma] := by decide

theorem natListCode_injective : Function.Injective natListCode :=
  List.flatMap_append_singleton_injective binaryNat Γ'.comma binaryNat_injective
    comma_notMem_binaryNat

theorem natListCode_cons (n : ℕ) (l : List ℕ) :
    natListCode (n :: l) = binaryNat n ++ Γ'.comma :: natListCode l := by
  simp [natListCode]

theorem natListCode_append (l₁ l₂ : List ℕ) :
    natListCode (l₁ ++ l₂) = natListCode l₁ ++ natListCode l₂ := by
  simp [natListCode]

/-- Each member `n` takes `⌊log₂ n⌋ + 1` digits and one comma. -/
theorem length_natListCode (l : List ℕ) :
    (natListCode l).length = (l.map fun n => Nat.log 2 n + 2).sum := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    rw [natListCode_cons, List.length_append, List.length_cons, ih, length_binaryNat]
    simp only [List.map_cons, List.sum_cons]
    omega

/-- One comma for each member of the list. -/
theorem count_comma_natListCode (l : List ℕ) : (natListCode l).count Γ'.comma = l.length := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    rw [natListCode_cons, List.count_append, List.count_cons_self, ih,
      List.count_eq_zero_of_not_mem (comma_notMem_binaryNat n)]
    simp

theorem intListCode_nil : intListCode [] = [] := rfl

theorem intListCode_cons (z : ℤ) (l : List ℤ) :
    intListCode (z :: l) = binaryInt z ++ Γ'.comma :: intListCode l := by
  simp [intListCode]

theorem intListCode_append (l₁ l₂ : List ℤ) :
    intListCode (l₁ ++ l₂) = intListCode l₁ ++ intListCode l₂ := by
  simp [intListCode]

theorem intListCode_example :
    intListCode [3, -2, 0] = [Γ'.bit false, Γ'.bit true, Γ'.bit true, Γ'.comma,
      Γ'.bit true, Γ'.bit true, Γ'.bit false, Γ'.comma,
      Γ'.bit false, Γ'.bit false, Γ'.comma] := by decide

theorem intListCode_injective : Function.Injective intListCode :=
  List.flatMap_append_singleton_injective binaryInt Γ'.comma binaryInt_injective
    comma_notMem_binaryInt

/-- Each member `z` takes a sign bit, `⌊log₂ |z|⌋ + 1` digits and one comma. -/
theorem length_intListCode (l : List ℤ) :
    (intListCode l).length = (l.map fun z => Nat.log 2 z.natAbs + 3).sum := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rw [intListCode_cons, List.length_append, List.length_cons, ih, binaryInt, List.length_cons,
      length_binaryNat]
    simp only [List.map_cons, List.sum_cons]
    omega

/-- One comma for each member of the list. -/
theorem count_comma_intListCode (l : List ℤ) : (intListCode l).count Γ'.comma = l.length := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rw [intListCode_cons, List.count_append, List.count_cons_self, ih,
      List.count_eq_zero_of_not_mem (comma_notMem_binaryInt z)]
    simp

/-- Reading a word that consists of comma-free pieces, each followed by a comma: the integers
that the pieces denote. -/
theorem readInts_flatMap {α : Type*} (c : α → List Γ') (hc : ∀ a, Γ'.comma ∉ c a) (l : List α) :
    readInts (l.flatMap fun a => c a ++ [Γ'.comma]) = l.map fun a => intValue (c a) := by
  unfold readInts
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.append_assoc, List.singleton_append,
      List.splitOn_append_cons_self_of_not_mem (hc a),
      List.dropLast_cons_of_ne_nil (List.splitOn_ne_nil _ _), List.map_cons, ih, List.map_cons]

/-- Reading the word of a list of integers gives the list back. -/
theorem readInts_intListCode (l : List ℤ) : readInts (intListCode l) = l := by
  rw [intListCode, readInts_flatMap binaryInt comma_notMem_binaryInt]
  simp [intValue_binaryInt]

/-! ### Coordinate lists -/

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℚ V]

theorem length_coordinateList (β : Module.Basis (Fin n) ℚ V) (x : V) :
    (coordinateList β x).length = 2 * n := by
  simp [coordinateList, List.length_flatMap, mul_comm]

/-- The list of `x = ∑ cᵢ βᵢ` holds the numerators and denominators of the `cᵢ`. -/
theorem coordinateList_sum_smul (β : Module.Basis (Fin n) ℚ V) (c : Fin n → ℚ) :
    coordinateList β (∑ i, c i • β i) =
      (List.finRange n).flatMap fun i => [(c i).num, ((c i).den : ℤ)] := by
  unfold coordinateList
  rw [Module.Basis.repr_sum_self]

/-- A basis vector has the coordinates `0/1, …, 1/1, …, 0/1`. -/
theorem coordinateList_basis (β : Module.Basis (Fin n) ℚ V) (k : Fin n) :
    coordinateList β (β k) =
      (List.finRange n).flatMap fun i => [if i = k then 1 else 0, 1] := by
  unfold coordinateList
  congr 1
  funext i
  by_cases h : i = k
  · subst h; simp
  · simp [h]

theorem coordinateList_zero (β : Module.Basis (Fin n) ℚ V) :
    coordinateList β 0 = (List.finRange n).flatMap fun _ => [0, 1] := by
  simp [coordinateList]

/-- The entries at the places `2 i` and `2 i + 1` are the numerator and the denominator of the
`i`-th coordinate. -/
theorem getElem?_coordinateList (β : Module.Basis (Fin n) ℚ V) (x : V) (i : Fin n) :
    (coordinateList β x)[2 * (i : ℕ)]? = some (β.repr x i).num ∧
      (coordinateList β x)[2 * (i : ℕ) + 1]? = some ((β.repr x i).den : ℤ) := by
  have h := List.getElem?_flatMap_pair (fun j : Fin n => (β.repr x j).num)
    (fun j : Fin n => ((β.repr x j).den : ℤ)) (List.finRange n) i
  simpa [coordinateList] using h

theorem coordinateList_injective (β : Module.Basis (Fin n) ℚ V) :
    Function.Injective (coordinateList β) := by
  intro x y h
  apply β.repr.injective
  ext i
  have hx := getElem?_coordinateList β x i
  have hy := getElem?_coordinateList β y i
  rw [h] at hx
  have h1 : (β.repr x i).num = (β.repr y i).num := Option.some_injective _ (hx.1.symm.trans hy.1)
  have h2 : ((β.repr x i).den : ℤ) = (β.repr y i).den :=
    Option.some_injective _ (hx.2.symm.trans hy.2)
  exact Rat.ext h1 (by exact_mod_cast h2)

/-- Lowest terms with positive denominator: each denominator is positive and coprime to its
numerator. -/
theorem coordinateList_reduced (β : Module.Basis (Fin n) ℚ V) (x : V) (i : Fin n) :
    ∃ a b : ℤ, (coordinateList β x)[2 * (i : ℕ)]? = some a ∧
      (coordinateList β x)[2 * (i : ℕ) + 1]? = some b ∧ 0 < b ∧ Int.gcd a b = 1 ∧
      β.repr x i = a / b := by
  refine ⟨_, _, (getElem?_coordinateList β x i).1, (getElem?_coordinateList β x i).2, ?_, ?_, ?_⟩
  · exact_mod_cast (β.repr x i).den_pos
  · simpa [Int.gcd, Nat.Coprime] using (β.repr x i).reduced
  · simpa using (Rat.num_div_den (β.repr x i)).symm

/-- The vector is recovered from its list: `x = ∑ᵢ (aᵢ / bᵢ) βᵢ` with `aᵢ, bᵢ` the entries at
the places `2 i` and `2 i + 1`. -/
theorem sum_coordinateList_smul (β : Module.Basis (Fin n) ℚ V) (x : V) :
    ∑ i : Fin n, (((coordinateList β x).getD (2 * (i : ℕ)) 0 : ℚ) /
      ((coordinateList β x).getD (2 * (i : ℕ) + 1) 0 : ℚ)) • β i = x := by
  conv_rhs => rw [← β.sum_repr x]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨h1, h2⟩ := getElem?_coordinateList β x i
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h1, h2]
  simp [Rat.num_div_den]

theorem coordinateList_basisFun :
    coordinateList (Pi.basisFun ℚ (Fin 2)) ![mkRat 1 2, mkRat (-6) 8] = [1, 2, -3, 4] := by
  simp only [coordinateList, List.finRange_succ, List.finRange_zero, List.map_nil,
    List.map_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
    List.nil_append, Pi.basisFun_repr]
  decide

/-- For a power basis `1, g, …, g ^ (d - 1)` of a field `K` over `ℚ`, such as the powers of a
root of unity in a cyclotomic field, the power `g ^ k` has the coordinates
`0/1, …, 1/1, …, 0/1`. -/
theorem coordinateList_powerBasis_pow {K : Type*} [Field K] [Algebra ℚ K] (pb : PowerBasis ℚ K)
    (k : Fin pb.dim) :
    coordinateList pb.basis (pb.gen ^ (k : ℕ)) =
      (List.finRange pb.dim).flatMap fun i => [if i = k then 1 else 0, 1] := by
  rw [← pb.basis_eq_pow k, coordinateList_basis]

theorem coordinateList_singleton (q : ℚ) :
    coordinateList (Module.Basis.singleton (Fin 1) ℚ) q = [q.num, (q.den : ℤ)] := by
  simp [coordinateList, List.finRange_succ]

/-! ### The code of a vector -/

/-- The word of `x = ∑ cᵢ βᵢ`, read back as a list of integers, holds the numerators and the
denominators of the coefficients `cᵢ` in lowest terms. -/
theorem readInts_coordinateCode (β : Module.Basis (Fin n) ℚ V) (c : Fin n → ℚ) :
    readInts (coordinateCode β (∑ i, c i • β i)) =
      (List.finRange n).flatMap fun i => [(c i).num, ((c i).den : ℤ)] := by
  rw [coordinateCode, readInts_intListCode, coordinateList_sum_smul]

/-- The vector is recovered from its word: `x = ∑ᵢ (aᵢ / bᵢ) βᵢ`, where `aᵢ` and `bᵢ` are the
integers read at the places `2 i` and `2 i + 1`. -/
theorem sum_readInts_coordinateCode_smul (β : Module.Basis (Fin n) ℚ V) (x : V) :
    ∑ i : Fin n, (((readInts (coordinateCode β x)).getD (2 * (i : ℕ)) 0 : ℚ) /
      ((readInts (coordinateCode β x)).getD (2 * (i : ℕ) + 1) 0 : ℚ)) • β i = x := by
  rw [coordinateCode, readInts_intListCode]
  exact sum_coordinateList_smul β x

/-- Nothing is lost: distinct vectors have distinct words. -/
theorem coordinateCode_injective (β : Module.Basis (Fin n) ℚ V) :
    Function.Injective (coordinateCode β) :=
  intListCode_injective.comp (coordinateList_injective β)

/-- Two commas for each coordinate. -/
theorem count_comma_coordinateCode (β : Module.Basis (Fin n) ℚ V) (x : V) :
    (coordinateCode β x).count Γ'.comma = 2 * n := by
  rw [coordinateCode, count_comma_intListCode, length_coordinateList]

/-- The length of the word: each coordinate takes two sign bits, two commas and the digits of
its numerator and of its denominator. -/
theorem length_coordinateCode (β : Module.Basis (Fin n) ℚ V) (x : V) :
    (coordinateCode β x).length =
      ∑ i, (Nat.log 2 (β.repr x i).num.natAbs + Nat.log 2 (β.repr x i).den + 6) := by
  have h : ∀ l : List (Fin n),
      (intListCode (l.flatMap fun i => [(β.repr x i).num, ((β.repr x i).den : ℤ)])).length =
        (l.map fun i =>
          Nat.log 2 (β.repr x i).num.natAbs + Nat.log 2 (β.repr x i).den + 6).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons, intListCode_append, List.length_append, ih, length_intListCode]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.natAbs_natCast]
      omega
  rw [coordinateCode, coordinateList, h, Fin.sum_univ_def]

/-- The zero vector is written `00,01,` once for each coordinate. -/
theorem coordinateCode_zero (β : Module.Basis (Fin n) ℚ V) :
    coordinateCode β 0 = (List.replicate n [Γ'.bit false, Γ'.bit false, Γ'.comma,
      Γ'.bit false, Γ'.bit true, Γ'.comma]).flatten := by
  rw [coordinateCode, coordinateList_zero]
  have h : ∀ l : List (Fin n), intListCode (l.flatMap fun _ => [0, 1]) =
      (List.replicate l.length [Γ'.bit false, Γ'.bit false, Γ'.comma,
        Γ'.bit false, Γ'.bit true, Γ'.comma]).flatten := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons, intListCode_append, ih, List.length_cons, List.replicate_succ,
        List.flatten_cons]
      rfl
  simpa using h (List.finRange n)

/-- In a number field `K` with a power basis `1, g, …, g ^ (d - 1)` over `ℚ`, such as the
powers of a root of unity in a cyclotomic field, the word of a rational combination of powers
of `g` holds the numerators and denominators of its coefficients. -/
theorem readInts_coordinateCode_powerBasis {K : Type*} [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℚ) :
    readInts (coordinateCode pb.basis (∑ i, c i • pb.gen ^ (i : ℕ))) =
      (List.finRange pb.dim).flatMap fun i => [(c i).num, ((c i).den : ℤ)] := by
  rw [← readInts_coordinateCode pb.basis c]
  simp [PowerBasis.basis_eq_pow]

/-- The word `010,0100,` writes the fraction `2/4`, which is not in lowest terms: it is the
code of no rational number. -/
theorem coordinateCode_rat_ne_unreduced (q : ℚ) :
    coordinateCode (Module.Basis.singleton (Fin 1) ℚ) q ≠
      [Γ'.bit false, Γ'.bit true, Γ'.bit false, Γ'.comma,
       Γ'.bit false, Γ'.bit true, Γ'.bit false, Γ'.bit false, Γ'.comma] := by
  intro h
  have h' : intListCode [q.num, (q.den : ℤ)] = intListCode [2, 4] := by
    rw [← coordinateList_singleton, ← coordinateCode, h]
    decide
  have h2 := intListCode_injective h'
  simp only [List.cons.injEq, and_true] at h2
  have hr := q.reduced
  have hn : q.num.natAbs = 2 := by rw [h2.1]; rfl
  have hd : q.den = 4 := by exact_mod_cast h2.2
  rw [hn, hd] at hr
  exact absurd hr (by decide)

/-- The word `01,11,` would write `1/(-1)`, a fraction with negative denominator: it is the
code of no rational number. -/
theorem coordinateCode_rat_ne_negative_den (q : ℚ) :
    coordinateCode (Module.Basis.singleton (Fin 1) ℚ) q ≠
      [Γ'.bit false, Γ'.bit true, Γ'.comma, Γ'.bit true, Γ'.bit true, Γ'.comma] := by
  intro h
  have h' : intListCode [q.num, (q.den : ℤ)] = intListCode [1, -1] := by
    rw [← coordinateList_singleton, ← coordinateCode, h]
    decide
  have h2 := intListCode_injective h'
  simp only [List.cons.injEq, and_true] at h2
  have := h2.2
  omega

/-- The word `001,01,` writes `1/1` with a leading zero: it is the code of no rational
number. -/
theorem coordinateCode_rat_ne_leading_zero (q : ℚ) :
    coordinateCode (Module.Basis.singleton (Fin 1) ℚ) q ≠
      [Γ'.bit false, Γ'.bit false, Γ'.bit true, Γ'.comma,
       Γ'.bit false, Γ'.bit true, Γ'.comma] := by
  intro h
  have h1 := congrArg readInts h
  rw [coordinateCode, readInts_intListCode, coordinateList_singleton] at h1
  have h2 : readInts [Γ'.bit false, Γ'.bit false, Γ'.bit true, Γ'.comma,
       Γ'.bit false, Γ'.bit true, Γ'.comma] = [1, 1] := by decide
  rw [h2] at h1
  simp only [List.cons.injEq, and_true] at h1
  have hq : q = 1 := by
    rw [← Rat.num_div_den q, h1.1]
    have : (q.den : ℤ) = 1 := h1.2
    have : q.den = 1 := by exact_mod_cast this
    simp [this]
  subst hq
  revert h
  rw [coordinateCode, coordinateList_singleton]
  decide

/-! ### The number field `ℚ(i)` -/

section Gaussian

local instance gaussianFact : Fact (∀ r : ℚ, r ^ 2 ≠ (-1 : ℚ) + 0 * r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩

/-- The Gaussian rationals `ℚ(i)`, the quadratic algebra over `ℚ` with `i² = -1` in which the
words `coordinateCode_gaussian` and `paddedCoordinateCode_gaussian` are computed, are a number
field. -/
theorem gaussian_numberField : NumberField (QuadraticAlgebra ℚ (-1 : ℚ) 0) :=
  { to_charZero := charZero_of_injective_algebraMap
      (FaithfulSMul.algebraMap_injective ℚ (QuadraticAlgebra ℚ (-1 : ℚ) 0))
    to_finiteDimensional := inferInstance }

end Gaussian

/-! ### Padded numerals -/

theorem paddedBinaryInt_example :
    paddedBinaryInt 5 (-5) = [Γ'.bit true, Γ'.bit false, Γ'.bit false, Γ'.bit true,
      Γ'.bit false, Γ'.bit true] := by decide

/-- A numeral longer than the width is not cut. -/
theorem paddedBinaryInt_long : paddedBinaryInt 2 11 = binaryInt 11 := by decide

/-- Width zero is no padding. -/
theorem paddedBinaryInt_zero_width (z : ℤ) : paddedBinaryInt 0 z = binaryInt z := by
  simp [paddedBinaryInt, binaryInt, List.leftpad]

theorem numeralValue_replicate_append (k : ℕ) (s : List Γ') :
    numeralValue (List.replicate k (Γ'.bit false) ++ s) = numeralValue s := by
  have h : ∀ k, List.foldl (fun acc c => 2 * acc + if c = Γ'.bit true then 1 else 0) 0
      (List.replicate k (Γ'.bit false)) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ', List.foldl_append, ih]; simp
  simp [numeralValue, List.foldl_append, h]

/-- Padding zeros do not change the integer that the word denotes. -/
theorem intValue_paddedBinaryInt (w : ℕ) (z : ℤ) : intValue (paddedBinaryInt w z) = z := by
  have h := intValue_binaryInt z
  simp only [paddedBinaryInt, binaryInt, intValue, List.leftpad,
    numeralValue_replicate_append] at h ⊢
  exact h

theorem paddedBinaryInt_injective (w : ℕ) : Function.Injective (paddedBinaryInt w) :=
  fun a b h => by rw [← intValue_paddedBinaryInt w a, ← intValue_paddedBinaryInt w b, h]

/-- The length of a padded integer: the sign bit and `max w (⌊log₂ |z|⌋ + 1)` digits. -/
theorem length_paddedBinaryInt (w : ℕ) (z : ℤ) :
    (paddedBinaryInt w z).length = max w (Nat.log 2 z.natAbs + 1) + 1 := by
  simp only [paddedBinaryInt, List.leftpad, List.length_cons, List.length_append,
    List.length_replicate, length_binaryNat]
  omega

/-- Fixed width: an integer of absolute value below `2 ^ w` takes exactly `w + 1` symbols. -/
theorem length_paddedBinaryInt_of_lt {w : ℕ} {z : ℤ} (hw : 0 < w) (h : z.natAbs < 2 ^ w) :
    (paddedBinaryInt w z).length = w + 1 := by
  rw [length_paddedBinaryInt]
  have : Nat.log 2 z.natAbs + 1 ≤ w := by
    rcases Nat.eq_zero_or_pos z.natAbs with h0 | h0
    · rw [h0]; simp; omega
    · exact Nat.succ_le_of_lt ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).2 h)
  omega

theorem comma_notMem_paddedBinaryInt (w : ℕ) (z : ℤ) : Γ'.comma ∉ paddedBinaryInt w z := by
  intro h
  simp only [paddedBinaryInt, List.leftpad, List.mem_cons, List.mem_append,
    List.mem_replicate] at h
  rcases h with h | h | h
  · cases h
  · cases h.2
  · obtain ⟨b, hb⟩ := mem_binaryNat h
    cases hb

theorem paddedIntListCode_example :
    paddedIntListCode 3 [2, -1] = [Γ'.bit false, Γ'.bit false, Γ'.bit true, Γ'.bit false,
      Γ'.comma, Γ'.bit true, Γ'.bit false, Γ'.bit false, Γ'.bit true, Γ'.comma] := by decide

theorem paddedIntListCode_zero_width (l : List ℤ) : paddedIntListCode 0 l = intListCode l := by
  simp [paddedIntListCode, intListCode, paddedBinaryInt_zero_width]

theorem paddedIntListCode_injective (w : ℕ) : Function.Injective (paddedIntListCode w) :=
  List.flatMap_append_singleton_injective (paddedBinaryInt w) Γ'.comma
    (paddedBinaryInt_injective w) (comma_notMem_paddedBinaryInt w)

/-- Fixed width: a list of `k` integers of absolute value below `2 ^ w` takes `k (w + 2)`
symbols. -/
theorem length_paddedIntListCode {w : ℕ} (hw : 0 < w) (l : List ℤ)
    (h : ∀ z ∈ l, z.natAbs < 2 ^ w) : (paddedIntListCode w l).length = l.length * (w + 2) := by
  induction l with
  | nil => simp [paddedIntListCode]
  | cons z l ih =>
    have hz := length_paddedBinaryInt_of_lt hw (h z List.mem_cons_self)
    have hl := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [paddedIntListCode, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at hl ⊢
    rw [hl, hz]
    ring

/-- A numeral that has at least `w` digits is left as it is. -/
theorem paddedBinaryInt_of_le {w : ℕ} {z : ℤ} (h : w ≤ Nat.log 2 z.natAbs + 1) :
    paddedBinaryInt w z = binaryInt z := by
  have h' : w - (binaryNat z.natAbs).length = 0 := by rw [length_binaryNat]; omega
  simp [paddedBinaryInt, binaryInt, List.leftpad, h']

/-- The length of a padded list: each member takes its sign bit, `max w (⌊log₂ |z|⌋ + 1)`
digits and a comma. -/
theorem length_paddedIntListCode_eq_sum (w : ℕ) (l : List ℤ) :
    (paddedIntListCode w l).length =
      (l.map fun z => max w (Nat.log 2 z.natAbs + 1) + 2).sum := by
  induction l with
  | nil => simp [paddedIntListCode]
  | cons z l ih =>
    simp only [paddedIntListCode, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, length_paddedBinaryInt]

/-- A natural number has at most `w` binary digits exactly when it is below `2 ^ w`. -/
theorem log_add_one_le_iff_lt_pow {w : ℕ} (hw : 0 < w) (m : ℕ) :
    Nat.log 2 m + 1 ≤ w ↔ m < 2 ^ w := by
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · simp; omega
  · rw [Nat.succ_le_iff, Nat.log_lt_iff_lt_pow (by norm_num) (by omega)]

/-- The padded word of a list has its least possible length exactly when every member fits
into `w` digits. -/
theorem length_paddedIntListCode_eq_iff {w : ℕ} (hw : 0 < w) (l : List ℤ) :
    (paddedIntListCode w l).length = l.length * (w + 2) ↔ ∀ z ∈ l, z.natAbs < 2 ^ w := by
  rw [length_paddedIntListCode_eq_sum]
  induction l with
  | nil => simp
  | cons z l ih =>
    have hge : l.length * (w + 2) ≤ (l.map fun z => max w (Nat.log 2 z.natAbs + 1) + 2).sum := by
      clear ih
      induction l with
      | nil => simp
      | cons y l ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have := le_max_left w (Nat.log 2 y.natAbs + 1)
        nlinarith [ih]
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.mem_cons, forall_eq_or_imp]
    rw [← ih, ← log_add_one_le_iff_lt_pow hw]
    constructor
    · intro h
      have := le_max_left w (Nat.log 2 z.natAbs + 1)
      have h2 : max w (Nat.log 2 z.natAbs + 1) = w := by nlinarith
      exact ⟨by omega, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      rw [h2, max_eq_left h1]
      ring

/-- Padding zeros are not seen when the word is read. -/
theorem readInts_paddedIntListCode (w : ℕ) (l : List ℤ) :
    readInts (paddedIntListCode w l) = l := by
  rw [paddedIntListCode, readInts_flatMap (paddedBinaryInt w) (comma_notMem_paddedBinaryInt w)]
  simp [intValue_paddedBinaryInt]

theorem count_comma_paddedIntListCode (w : ℕ) (l : List ℤ) :
    (paddedIntListCode w l).count Γ'.comma = l.length := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    have : paddedIntListCode w (z :: l) =
        paddedBinaryInt w z ++ Γ'.comma :: paddedIntListCode w l := by
      simp [paddedIntListCode]
    rw [this, List.count_append, List.count_cons_self, ih,
      List.count_eq_zero_of_not_mem (comma_notMem_paddedBinaryInt w z)]
    simp

/-! ### The padded code of a vector -/

/-- Width zero gives the plain code. -/
theorem paddedCoordinateCode_zero_width (β : Module.Basis (Fin n) ℚ V) (x : V) :
    paddedCoordinateCode β 0 x = coordinateCode β x :=
  paddedIntListCode_zero_width _

theorem paddedCoordinateCode_injective (β : Module.Basis (Fin n) ℚ V) (w : ℕ) :
    Function.Injective (paddedCoordinateCode β w) :=
  (paddedIntListCode_injective w).comp (coordinateList_injective β)

/-- Fixed width: if every numerator and denominator of the coordinates of `x` is below `2 ^ w`
in absolute value, the padded word of `x` has length `2 n (w + 2)`, whatever `x` is. -/
theorem length_paddedCoordinateCode {w : ℕ} (hw : 0 < w) (β : Module.Basis (Fin n) ℚ V) (x : V)
    (h : ∀ i, (β.repr x i).num.natAbs < 2 ^ w ∧ (β.repr x i).den < 2 ^ w) :
    (paddedCoordinateCode β w x).length = 2 * n * (w + 2) := by
  rw [paddedCoordinateCode, length_paddedIntListCode hw, length_coordinateList]
  intro z hz
  simp only [coordinateList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false] at hz
  obtain ⟨i, rfl | rfl⟩ := hz
  · exact (h i).1
  · simpa using (h i).2

/-- The padded word of a vector has the fixed length `2 n (w + 2)` exactly when every numerator
and denominator of its coordinates is below `2 ^ w` in absolute value. -/
theorem length_paddedCoordinateCode_eq_iff {w : ℕ} (hw : 0 < w) (β : Module.Basis (Fin n) ℚ V)
    (x : V) :
    (paddedCoordinateCode β w x).length = 2 * n * (w + 2) ↔
      ∀ i, (β.repr x i).num.natAbs < 2 ^ w ∧ (β.repr x i).den < 2 ^ w := by
  have h := length_paddedIntListCode_eq_iff hw (coordinateList β x)
  rw [length_coordinateList] at h
  rw [paddedCoordinateCode, h]
  simp only [coordinateList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · intro hz i
    exact ⟨hz _ ⟨i, Or.inl rfl⟩, by simpa using hz _ ⟨i, Or.inr rfl⟩⟩
  · rintro hi z ⟨i, rfl | rfl⟩
    · exact (hi i).1
    · simpa using (hi i).2

/-- Padding zeros are not seen when the word is read: the padded word holds the same integers
as the plain one. -/
theorem readInts_paddedCoordinateCode (β : Module.Basis (Fin n) ℚ V) (w : ℕ) (x : V) :
    readInts (paddedCoordinateCode β w x) = readInts (coordinateCode β x) := by
  rw [paddedCoordinateCode, coordinateCode, readInts_paddedIntListCode, readInts_intListCode]

/-- Two commas for each coordinate, whatever the width. -/
theorem count_comma_paddedCoordinateCode (β : Module.Basis (Fin n) ℚ V) (w : ℕ) (x : V) :
    (paddedCoordinateCode β w x).count Γ'.comma = 2 * n := by
  rw [paddedCoordinateCode, count_comma_paddedIntListCode, length_coordinateList]

/-! ### Monomial lists -/

section Monomials

open LaurentPolynomial

theorem monomialList_zero : monomialList 0 = [] := by
  simp [monomialList]

/-- A single monomial `c a^i z^j` with `c ≠ 0`: the exponent of `z`, the exponent of `a`, the
coefficient. -/
theorem monomialList_monomial (j i c : ℤ) (hc : c ≠ 0) :
    monomialList (C (C c * T i) * T j) = [j, i, c] := by
  have h := monomialList_sum [(j, [(i, c)])] (by simp) (by simp) (by simpa using hc) (by simp)
  simpa using h

/-- A monomial with coefficient zero is not listed. -/
theorem monomialList_monomial_zero (j i : ℤ) : monomialList (C (C 0 * T i) * T j) = [] := by
  simp [monomialList_zero]

/-- The polynomial with a given list of monomials `j₁, i₁, c₁, j₂, i₂, c₂, …`. -/
noncomputable def ofMonomialList : List ℤ → LaurentPolynomial (LaurentPolynomial ℤ)
  | j :: i :: c :: l => C (C c * T i) * T j + ofMonomialList l
  | _ => 0

theorem ofMonomialList_append_flatMap (j : ℤ) (q : LaurentPolynomial ℤ) (S : List ℤ)
    (l : List ℤ) :
    ofMonomialList ((S.flatMap fun i => [j, i, q.coeff i]) ++ l) =
      C (S.map fun i => C (q.coeff i) * T i).sum * T j + ofMonomialList l := by
  induction S with
  | nil => simp
  | cons i S ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, ofMonomialList, ih,
      List.map_cons, List.sum_cons, map_add, add_mul, add_assoc]

theorem ofMonomialList_flatMap (p : LaurentPolynomial (LaurentPolynomial ℤ)) (S : List ℤ) :
    ofMonomialList (S.flatMap fun j =>
      ((p.coeff j).coeff.support.sort (· ≤ ·)).flatMap fun i => [j, i, (p.coeff j).coeff i]) =
      (S.map fun j => C (p.coeff j) * T j).sum := by
  induction S with
  | nil => rfl
  | cons j S ih =>
    rw [List.flatMap_cons, ofMonomialList_append_flatMap, ih, List.map_cons, List.sum_cons]
    congr 3
    have h := AddMonoidAlgebra.sum_map_single_sort_support (· ≤ ·) (p.coeff j)
    simpa only [single_eq_C_mul_T] using h

/-- A polynomial is the sum of the monomials in its list. -/
theorem ofMonomialList_monomialList (p : LaurentPolynomial (LaurentPolynomial ℤ)) :
    ofMonomialList (monomialList p) = p := by
  unfold monomialList
  rw [ofMonomialList_flatMap]
  have h := AddMonoidAlgebra.sum_map_single_sort_support (· ≤ ·) p
  simpa only [single_eq_C_mul_T] using h

/-- Nothing is lost: the list determines the polynomial. -/
theorem monomialList_injective : Function.Injective monomialList := fun p q h => by
  rw [← ofMonomialList_monomialList p, ← ofMonomialList_monomialList q, h]

/-- Three entries for each monomial. -/
theorem length_monomialList (p : LaurentPolynomial (LaurentPolynomial ℤ)) :
    (monomialList p).length =
      3 * ((p.coeff.support.sort (· ≤ ·)).map fun j => (p.coeff j).coeff.support.card).sum := by
  simp [monomialList, List.length_flatMap, List.sum_map_mul_left, mul_comm]

/-! ### The code of a polynomial -/

/-- If a polynomial is written as a sum of terms `dⱼ z^(mⱼ)` with strictly increasing exponents
`mⱼ`, each `dⱼ` a non-empty sum of terms `c a^i` with strictly increasing exponents `i` and
non-zero coefficients `c`, then its word, read back as a list of integers, consists of the
triples `mⱼ, i, c` in the order in which they are given. -/
theorem readInts_monomialCode_sum (L : List (ℤ × List (ℤ × ℤ)))
    (hr : (L.map Prod.fst).Pairwise (· < ·))
    (hs : ∀ q ∈ L, (q.2.map Prod.fst).Pairwise (· < ·))
    (hc : ∀ q ∈ L, ∀ m ∈ q.2, m.2 ≠ 0) (hne : ∀ q ∈ L, q.2 ≠ []) :
    readInts (monomialCode
      (L.map fun q => C (q.2.map fun m => C m.2 * T m.1).sum * T q.1).sum) =
      L.flatMap fun q => q.2.flatMap fun m => [q.1, m.1, m.2] := by
  rw [monomialCode, readInts_intListCode, monomialList_sum L hr hs hc hne]

/-- The polynomial `a² + a⁻² - z² - 1`, the HOMFLY-PT polynomial of the figure-eight knot:
first the three monomials without `z`, by increasing exponent of `a`, then the monomial
`-z²`. -/
theorem readInts_monomialCode_figureEight :
    readInts (monomialCode (C (T 2) + C (T (-2)) - T 2 - 1)) =
      [0, -2, 1, 0, 0, -1, 0, 2, 1, 2, 0, -1] := by
  have h := readInts_monomialCode_sum [(0, [(-2, 1), (0, -1), (2, 1)]), (2, [(0, -1)])]
    (by decide) (by decide) (by decide) (by decide)
  have e : (C (T 2) + C (T (-2)) - T 2 - 1 : LaurentPolynomial (LaurentPolynomial ℤ)) =
      ([((0 : ℤ), [((-2 : ℤ), (1 : ℤ)), (0, -1), (2, 1)]), (2, [(0, -1)])].map fun q =>
        C (q.2.map fun m => C m.2 * T m.1).sum * T q.1).sum := by
    simp
    ring
  rw [e, h]
  rfl

/-- The polynomial `2 a⁻² - a⁻⁴ + a⁻² z²`, the HOMFLY-PT polynomial of the right-handed
trefoil for the skein relation `a P(L₊) - a⁻¹ P(L₋) = z P(L₀)`: the exponent of `z` decides
first, so that `a⁻² z²` comes last although `a⁻⁴` has the smallest exponent of `a`. -/
theorem readInts_monomialCode_trefoil :
    readInts (monomialCode (C (2 * T (-2) - T (-4)) + C (T (-2)) * T 2)) =
      [0, -4, -1, 0, -2, 2, 2, -2, 1] := by
  have h := readInts_monomialCode_sum [(0, [(-4, -1), (-2, 2)]), (2, [(-2, 1)])] (by decide)
    (by decide) (by decide) (by decide)
  have e : (C (2 * T (-2) - T (-4)) + C (T (-2)) * T 2 :
      LaurentPolynomial (LaurentPolynomial ℤ)) =
      ([((0 : ℤ), [((-4 : ℤ), (-1 : ℤ)), (-2, 2)]), (2, [(-2, 1)])].map fun q =>
        C (q.2.map fun m => C m.2 * T m.1).sum * T q.1).sum := by
    simp
    ring
  rw [e, h]
  rfl

/-- The polynomial is recovered from its word: it is the sum of the monomials `c a^i z^j` over
the triples `j, i, c` read from the word. -/
theorem ofMonomialList_readInts_monomialCode (p : LaurentPolynomial (LaurentPolynomial ℤ)) :
    ofMonomialList (readInts (monomialCode p)) = p := by
  rw [monomialCode, readInts_intListCode, ofMonomialList_monomialList]

/-- Nothing is lost: distinct polynomials have distinct words. -/
theorem monomialCode_injective : Function.Injective monomialCode :=
  intListCode_injective.comp monomialList_injective

/-- The zero polynomial is the empty word. -/
theorem monomialCode_zero : monomialCode 0 = [] := by
  rw [monomialCode, monomialList_zero]
  rfl

/-- Three integers, hence three commas, for each monomial. -/
theorem count_comma_monomialCode (p : LaurentPolynomial (LaurentPolynomial ℤ)) :
    (monomialCode p).count Γ'.comma =
      3 * ∑ j ∈ p.coeff.support, (p.coeff j).coeff.support.card := by
  rw [monomialCode, count_comma_intListCode, length_monomialList,
    ← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]

end Monomials

end Complexity
