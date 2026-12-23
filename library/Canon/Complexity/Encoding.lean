import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Computability.Encoding
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Words that write numbers, coordinate vectors and Laurent polynomials

Counting and evaluation problems return numbers: integers, rationals, elements of a number
field, polynomials.  A machine returns a word over a finite alphabet, so each such problem has
to say how its answer is written.  This file fixes one way, over Mathlib's machine alphabet
`Computability.Γ'` (a blank, the two bits, two brackets and a comma):

* a natural number is its binary numeral, high digit first, without leading zeros
  (`binaryNat`; zero is the one digit `0`);
* an integer is a sign bit followed by the numeral of its absolute value (`binaryInt`);
* a list of natural numbers or of integers is its members in order, a comma after each
  (`natListCode`, `intListCode`);
* a vector of a rational vector space with a basis `β` indexed by `Fin n` is the list of the
  numerators and denominators of its coordinates (`coordinateList`), written in that way
  (`Complexity.coordinateCode`);
* the fixed-width form pads every numeral with zeros on the left
  (`Complexity.paddedCoordinateCode`);
* a Laurent polynomial in two variables with integer coefficients, given as a Laurent
  polynomial in one variable over the Laurent polynomials in the other, is the sorted list of
  its monomials, each given by its two exponents and its coefficient (`monomialList`,
  `Complexity.monomialCode`).

All of them are injective, and the padded code has constant length once every numeral fits:
see `Canon/Complexity/Encoding/Sanity.lean`.
-/

namespace Complexity

open Computability

/-- The binary numeral of a natural number as a word of bit symbols, most significant digit
first and without leading zeros; the numeral of zero is the single digit `0`. -/
def binaryNat (n : ℕ) : List Γ' :=
  if n = 0 then [Γ'.bit false] else (n.bits.map Γ'.bit).reverse

/-- An integer in sign and magnitude form: a sign bit, which is `1` exactly for negative
integers, followed by the binary numeral of the absolute value. -/
def binaryInt (z : ℤ) : List Γ' :=
  Γ'.bit (decide (z < 0)) :: binaryNat z.natAbs

/-- A list of natural numbers as one word: the binary numerals of its members in order, each
followed by a comma. -/
def natListCode (l : List ℕ) : List Γ' :=
  l.flatMap fun n => binaryNat n ++ [Γ'.comma]

/-- A list of integers as one word: its members in order, each in sign and magnitude form and
each followed by a comma. -/
def intListCode (l : List ℤ) : List Γ' :=
  l.flatMap fun z => binaryInt z ++ [Γ'.comma]

/-- As `binaryInt`, with the numeral of the absolute value padded by zeros on the left to
`w` digits; a numeral that already has `w` digits or more is left as it is. -/
def paddedBinaryInt (w : ℕ) (z : ℤ) : List Γ' :=
  Γ'.bit (decide (z < 0)) :: List.leftpad w (Γ'.bit false) (binaryNat z.natAbs)

/-- As `intListCode`, with every numeral padded by zeros on the left to `w` digits. -/
def paddedIntListCode (w : ℕ) (l : List ℤ) : List Γ' :=
  l.flatMap fun z => paddedBinaryInt w z ++ [Γ'.comma]

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The numerators and denominators of the coordinates of `x` in the basis `β`: for
`i = 0, …, n - 1` in turn, the numerator and then the denominator of the `i`-th coordinate,
as a fraction in lowest terms with positive denominator. -/
noncomputable def coordinateList (β : Module.Basis (Fin n) ℚ V) (x : V) : List ℤ :=
  (List.finRange n).flatMap fun i => [(β.repr x i).num, ((β.repr x i).den : ℤ)]

/-- The word that writes a vector `x` of a rational vector space in a basis `β` indexed by
`Fin n`, for instance an element of a number field in a fixed `ℚ`-basis: for each coordinate
in turn its numerator and its denominator, in lowest terms with positive denominator, each
as a sign bit and a binary numeral without leading zeros, and each followed by a comma.

See more: standard textbooks
Convention: coordinates follow the order of the basis, each as numerator then denominator; an integer is a sign bit (1 for negative) then its binary numeral, most significant digit first, zero being the digit 0; a comma follows each integer -/
noncomputable def coordinateCode (β : Module.Basis (Fin n) ℚ V) (x : V) : List Γ' :=
  intListCode (coordinateList β x)

/-- The fixed-width form of `coordinateCode`: the same list of numerators and denominators,
with every binary numeral padded by zeros on the left to `w` digits.  When every numeral
fits into `w` digits the word has length `2 * n * (w + 2)`.

See more: standard textbooks
Convention: numerator then denominator of each coordinate, in the order of the basis; an integer is a sign bit (1 for negative) then its binary numeral, most significant digit first, padded by zeros on the left to w digits and not cut if longer; a comma follows each integer -/
noncomputable def paddedCoordinateCode (β : Module.Basis (Fin n) ℚ V) (w : ℕ) (x : V) :
    List Γ' :=
  paddedIntListCode w (coordinateList β x)

/-- The monomials of a Laurent polynomial in a variable `z` whose coefficients are Laurent
polynomials with integer coefficients in a variable `a`, as a list of integers: for each
exponent `j` of `z` that occurs, in increasing order, and for each exponent `i` of `a` that
occurs in the coefficient of `z ^ j`, in increasing order, the three integers `j`, `i` and the
coefficient of `a ^ i * z ^ j`. -/
noncomputable def monomialList (p : LaurentPolynomial (LaurentPolynomial ℤ)) : List ℤ :=
  (p.coeff.support.sort (· ≤ ·)).flatMap fun j =>
    ((p.coeff j).coeff.support.sort (· ≤ ·)).flatMap fun i => [j, i, (p.coeff j).coeff i]

/-- The word that writes a Laurent polynomial in two variables with integer coefficients as
the sorted list of its monomials, each with its coefficient in binary.  The polynomial is
given as a Laurent polynomial in a variable `z` over the Laurent polynomials in a variable
`a`.  Each monomial `c * a ^ i * z ^ j` with `c ≠ 0` is written as the three integers `j`, `i`,
`c`, each as a sign bit and a binary numeral without leading zeros, and each followed by a
comma; the monomials stand in increasing order of `j`, those with the same `j` in increasing
order of `i`.  The zero polynomial is the empty word.

See more: standard textbooks
Convention: monomials sorted by the exponent of the outer variable, then of the inner one, each written as outer exponent, inner exponent, coefficient; an integer is a sign bit (1 for negative) then its binary numeral, most significant digit first, zero being the digit 0; a comma follows each integer -/
noncomputable def monomialCode (p : LaurentPolynomial (LaurentPolynomial ℤ)) : List Γ' :=
  intListCode (monomialList p)

end Complexity
