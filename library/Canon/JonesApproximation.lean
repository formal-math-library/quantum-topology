import Canon.Braid.Plat
import Mathlib.Data.Complex.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Digits.Defs

/-!
# Bit strings for the Jones approximation problems

The approximation problems for the Jones polynomial of a plat closure take a braid word, possibly
with an orientation of its plat closure and an accuracy, and ask for a complex number.  A quantum
circuit reads and writes bits, so the problems have to say how an instance and an answer are
written as strings of bits.  This file fixes one way.

## Main definitions

* `JonesApproximation.wordCode n w`: the string that writes a braid word `w` on `2n` strands.
* `JonesApproximation.instanceCode n w o N`: the string that writes the word `w`, an orientation
  `o` of its plat closure and a positive integer `N`.
* `JonesApproximation.dyadicOfBits y`: the complex number with dyadic rational real and imaginary
  parts that a string `y` writes.

All numbers of an instance are written in unary, so the length of the code is polynomial in the
number of strands, the length of the word and the integer `N`.  Answers are written in binary.
-/

namespace JonesApproximation

/-- A list of natural numbers written in unary: each member `k` in turn as `k` bits `true`
followed by one bit `false`. -/
def wordCode.unaryCode (l : List ℕ) : List Bool :=
  l.flatMap fun k => List.replicate k true ++ [false]

/-- The letters of a braid word as natural numbers: for each letter in turn, the index of its
generator and then `1` if the letter is the generator and `0` if it is its inverse. -/
def wordCode.wordNumbers {n : ℕ} (w : List (Fin (2 * n - 1) × Bool)) : List ℕ :=
  w.flatMap fun x => [x.1.val, x.2.toNat]

/-- The directions of an oriented diagram as natural numbers `0` and `1`: for each crossing in
turn, whether the strand leaves the crossing at the end `0` and whether it leaves at the end `1`;
then the direction of each component without crossings. -/
def instanceCode.orientationNumbers {D : Diagram.PD} (o : D.Orientation) : List ℕ :=
  ((List.finRange D.numCrossings).flatMap fun c =>
      [(o.out (c, 0)).toNat, (o.out (c, 1)).toNat]) ++
    (List.finRange D.loops).map fun i => (o.loopDir i).toNat

/-- The string of bits that writes a braid word `w` on `2n` strands: the unary code of the list
made of `n`, the number of letters of `w`, and for each letter the index of its generator followed
by `1` for a generator and `0` for an inverse.  The index counts from `0`, as in
`Braid.platClosure`.

See more: standard textbooks
Convention: every number is written in unary, as that many bits true closed by one bit false; a letter is written as its generator index and then 1 for a generator, 0 for an inverse. -/
def wordCode (n : ℕ) (w : List (Fin (2 * n - 1) × Bool)) : List Bool :=
  wordCode.unaryCode ([n, w.length] ++ wordCode.wordNumbers w)

/-- The string of bits that writes an instance made of a braid word `w` on `2n` strands, an
orientation `o` of the plat closure of `w` and a natural number `N`: first `N` in unary, then the
code of the word, then in unary the directions of `o`, two for each crossing (whether the strand
leaves the crossing at the end `0`, and at the end `1`) and one for each component without
crossings.

See more: standard textbooks
Convention: every number is written in unary; the accuracy N comes first, then the word as in wordCode, then the orientation as two bits for each crossing and one for each component without crossings. -/
def instanceCode (n : ℕ) (w : List (Fin (2 * n - 1) × Bool))
    (o : (Braid.platClosure n w).Orientation) (N : ℕ) : List Bool :=
  wordCode.unaryCode [N] ++ wordCode n w ++ wordCode.unaryCode (instanceCode.orientationNumbers o)

/-- The natural number written in binary by a list of bits, the most significant bit first. -/
def dyadicOfBits.natOfBits (l : List Bool) : ℕ :=
  Nat.ofDigits 2 (l.reverse.map Bool.toNat)

/-- The integer written by a sign bit, `true` for a minus sign, followed by the binary digits of
its absolute value; the empty list writes zero. -/
def dyadicOfBits.intOfBits : List Bool → ℤ
  | [] => 0
  | s :: l => if s then -(natOfBits l : ℤ) else (natOfBits l : ℤ)

/-- The number of bits `true` at the head of a string. -/
def dyadicOfBits.exponent (y : List Bool) : ℕ :=
  (y.takeWhile id).length

/-- The numerator of the real part written by a string: drop the leading bits `true` and the bit
`false` that ends them, and read the first half of what is left as an integer. -/
def dyadicOfBits.numRe (y : List Bool) : ℤ :=
  intOfBits ((y.drop (exponent y + 1)).take ((y.drop (exponent y + 1)).length / 2))

/-- The numerator of the imaginary part written by a string: drop the leading bits `true` and the
bit `false` that ends them, and read the second half of what is left as an integer. -/
def dyadicOfBits.numIm (y : List Bool) : ℤ :=
  intOfBits ((y.drop (exponent y + 1)).drop ((y.drop (exponent y + 1)).length / 2))

/-- The complex number that a string of bits writes: `(a + b i) / 2 ^ e`, where `e` is the number
of bits `true` at the head of the string and, after the bit `false` that ends them, the remaining
bits are cut into two halves (the first half is the shorter one if their number is odd) which
write the integers `a` and `b`, each as a sign bit, `true` for minus, followed by binary digits
with the most significant digit first.  Every string writes a number, and the numbers written are
exactly the complex numbers whose real and imaginary parts are dyadic rationals.

See more: standard textbooks
Convention: the exponent of the denominator is in unary, the numerators of the real and imaginary parts are in sign and magnitude binary form, most significant digit first; the code is total and not unique. -/
noncomputable def dyadicOfBits (y : List Bool) : ℂ :=
  ((dyadicOfBits.numRe y : ℂ) + (dyadicOfBits.numIm y : ℂ) * Complex.I) /
    2 ^ dyadicOfBits.exponent y

end JonesApproximation
