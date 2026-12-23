import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Pi
import Canon.QuantumGroup.QNumber
import Canon.YangBaxter.BraidWord

/-!
# The coloured Jones polynomial of a braid word

The coloured Jones polynomial of a link, for the `N`-dimensional irreducible representation of
quantum `sl₂`, is computed from a braid whose closure is the link: every crossing of the braid
acts on the tensor square of the representation by the braiding operator or its inverse, and
the polynomial is the quantum trace of the operator of the whole braid.  This file gives that
state sum for a word in the braid generators, with all strands coloured by the same dimension.

The ring of values is `ℤ[T;T⁻¹]`, with `T` standing for `v^{1/2} = q^{1/4}`.

## Main definitions

* `ColoredJones.framed N m w`: the framed coloured Jones polynomial of the closed braid: the
  quantum trace of `ColoredJones.braidMatrix N m w`, the operator of the word `w` on the `m`-th
  tensor power of the `N`-dimensional space, a matrix indexed by the labellings
  `Fin m → Fin N`.
* `ColoredJones.unnormalized N m w`: the unframed coloured Jones polynomial, with value `[N]`
  on the unknot: the former times the power of `T` that removes the framing.
* `ColoredJones.normalized N m w`: the former divided by `[N]`, with value `1` on the unknot;
  for a word whose closure is a knot this is the polynomial of the knot with framing `0`
  divided by `[N]`.

For strands of different colours the operator of a word is `ColoredJones.tau` of
`Canon.ColoredJones.StateSum`, which has the entries of `ColoredJones.braidMatrix` when all
colours are equal, and its quantum trace is `ColoredJones.quantumTraceB`, which is
`ColoredJones.framed` when all colours are equal.
-/

open LaurentPolynomial

namespace ColoredJones

/-- The unit `v = T²` of `ℤ[T;T⁻¹]`; the Laurent variable `T` is a square root of `v` and a
fourth root of `q = v²`. -/
noncomputable def v : (LaurentPolynomial ℤ)ˣ where
  val := T 2
  inv := T (-2)
  val_inv := by rw [← T_add]; exact T_zero
  inv_val := by rw [← T_add]; exact T_zero

/-- The element `{n} = vⁿ - v⁻ⁿ` of `ℤ[T;T⁻¹]`, for an integer `n`. -/
noncomputable def brace (n : ℤ) : LaurentPolynomial ℤ :=
  T (2 * n) - T (-(2 * n))

/-- The product `{n}_k = {n} {n - 1} ⋯ {n - k + 1}` of `k` factors. -/
noncomputable def braceFactorial (n : ℤ) (k : ℕ) : LaurentPolynomial ℤ :=
  ∏ i ∈ Finset.range k, brace (n - i)

/-- The building block `f₊(n₁, n₂; a, b, k)` of the braiding operator, for `k ≥ 0`:
`(-1)^k v^{-((n₁ - 1 - 2a)(n₂ - 1 - 2b) + k(k - 1))/2} [b + k choose k] {n₁ - 1 + k - a}_k`. -/
noncomputable def fPlus (n₁ n₂ a b k : ℕ) : LaurentPolynomial ℤ :=
  (-1) ^ k * T (-(((n₁ : ℤ) - 1 - 2 * a) * ((n₂ : ℤ) - 1 - 2 * b) + k * ((k : ℤ) - 1))) *
    QuantumGroup.qBinomial v (b + k) k * braceFactorial ((n₁ : ℤ) - 1 + k - a) k

/-- The building block `f₋(n₁, n₂; a, b, k)` of the inverse braiding operator, for `k ≥ 0`:
`v^{((n₁ - 1 - 2a - 2k)(n₂ - 1 - 2b + 2k) + k(k - 1))/2} [a + k choose k] {n₂ - 1 + k - b}_k`. -/
noncomputable def fMinus (n₁ n₂ a b k : ℕ) : LaurentPolynomial ℤ :=
  T ((((n₁ : ℤ) - 1 - 2 * a - 2 * k) * ((n₂ : ℤ) - 1 - 2 * b + 2 * k)) + k * ((k : ℤ) - 1)) *
    QuantumGroup.qBinomial v (a + k) k * braceFactorial ((n₂ : ℤ) - 1 + k - b) k

/-- The coefficient of `e_c ⊗ e_d` in the image of `e_a ⊗ e_b` under the braiding operator
`B₊(n₁, n₂)`: it is `f₊(n₁, n₂; a, b, c - b)` when `c - b = a - d ≥ 0` and zero otherwise. -/
noncomputable def bPlus (n₁ n₂ a b c d : ℕ) : LaurentPolynomial ℤ :=
  if b ≤ c ∧ c + d = a + b then fPlus n₁ n₂ a b (c - b) else 0

/-- The coefficient of `e_c ⊗ e_d` in the image of `e_a ⊗ e_b` under the inverse braiding
operator `B₋(n₁, n₂)`: it is `f₋(n₁, n₂; a, b, b - c)` when `b - c = d - a ≥ 0` and zero
otherwise. -/
noncomputable def bMinus (n₁ n₂ a b c d : ℕ) : LaurentPolynomial ℤ :=
  if c ≤ b ∧ c + d = a + b then fMinus n₁ n₂ a b (b - c) else 0

/-- The matrix of the braiding operator `B₊(N, N)` on the tensor square of the space with basis
`e₀, …, e_{N-1}`: the entry in row `(c, d)` and column `(a, b)` is the coefficient of
`e_c ⊗ e_d` in the image of `e_a ⊗ e_b`. -/
noncomputable def rPlus (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) (LaurentPolynomial ℤ) :=
  fun cd ab => bPlus N N ab.1 ab.2 cd.1 cd.2

/-- The matrix of the inverse braiding operator `B₋(N, N)` on the tensor square of the space
with basis `e₀, …, e_{N-1}`, with the same convention for rows and columns as `rPlus`. -/
noncomputable def rMinus (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) (LaurentPolynomial ℤ) :=
  fun cd ab => bMinus N N ab.1 ab.2 cd.1 cd.2

/-- The operator `τ(w)` of a braid word `w` on `m` strands all of which carry the colour `N`,
the `N`-dimensional representation of quantum `sl₂`: a matrix over `ℤ[T;T⁻¹]` indexed by the
labellings `Fin m → Fin N` of the basis `e_{a₀} ⊗ ⋯ ⊗ e_{a_{m-1}}` of the `m`-th tensor power of
the space `V(N)` with basis `e₀, …, e_{N-1}`.  A generator `σ_i` (letter `(i, true)`) acts on
the factors `i`, `i + 1` by the braiding operator `B₊(N, N)`, its inverse (letter `(i, false)`)
by `B₋(N, N)`, both act by the identity on the other factors, and a word acts by the product of
the matrices of its letters, in their order.  The entry in row `b` and column `a` is the
coefficient of `e_b` in the image of `e_a`, so that the last letter of a word acts first.  The
coefficient of `e_c ⊗ e_d` in `B₊(N, N) (e_a ⊗ e_b)` is `f₊(N, N; a, b, c - b)` when
`c - b = a - d ≥ 0`, the one in `B₋(N, N) (e_a ⊗ e_b)` is `f₋(N, N; a, b, b - c)` when
`b - c = d - a ≥ 0`, and all other coefficients are zero.  This is the case of equal colours of
the operator of a braid whose strands carry arbitrary colours, `ColoredJones.tau`.

See more: garoufalidis-le-q-holonomic p.11
See more: garoufalidis-le-q-holonomic p.12
See more: garoufalidis-le-q-holonomic p.10
Convention: `T = v^{1/2} = q^{1/4}`; all strands have the colour `N`; `B₋` is built from `f₋`: the printed `f₊` looks like a misprint, since with it `B₋`, as we read it, is not inverse to `B₊`; a braid is a word in `(i, true)` for `σ_i` and `(i, false)` for `σ_i⁻¹`, `i` from 0, and the first letter acts last. -/
noncomputable def braidMatrix (N m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    Matrix (Fin m → Fin N) (Fin m → Fin N) (LaurentPolynomial ℤ) :=
  YangBaxter.wordMatrix (rPlus N) (rMinus N) m w

/-- The exponent sum of a braid word: the number of letters that are generators minus the number
of letters that are inverses of generators. -/
def wordExponent {m : ℕ} (w : List (Fin (m - 1) × Bool)) : ℤ :=
  (w.map fun x => bif x.2 then (1 : ℤ) else -1).sum

/-- The framed coloured Jones polynomial `J_β` of a braid word `w` on `m` strands all of which
carry the colour `N`, the `N`-dimensional representation of quantum `sl₂`: the quantum trace of
the operator of the word.  On the `m`-th tensor power of the space with basis `e₀, …, e_{N-1}`
a generator `σ_i` acts on the factors `i`, `i + 1` by the braiding operator `B₊(N, N)`, its
inverse by `B₋(N, N)`, and the word by the product `τ(w)` of the operators of its letters in
their order (`ColoredJones.braidMatrix`).  The quantum trace is the trace of `τ(w) K⁻¹`: the
sum over all labellings `a` of the strands of the diagonal entry `τ(w)^a_a` times the entry
`v^{-(N m - m - 2 (a₀ + ⋯ + a_{m-1}))}` of `K⁻¹`.  It is the coloured Jones polynomial of the
closure of the braid, a link framed by the plane in which the closed braid is drawn: it has the
value `[N] = (v^N - v^{-N}) / (v - v⁻¹)` on the unknot without crossing, and a kink multiplies
it by `T^{-(N² - 1)}` if its crossing is positive and by `T^{N² - 1}` if it is negative.  The
empty braid on no strand closes to the empty link; it has one labelling, the empty one, and the
polynomial `1`.  This is the case of equal colours of the quantum trace of a braid whose strands
carry arbitrary colours, `ColoredJones.quantumTraceB`.

See more: garoufalidis-le-q-holonomic p.12
See more: garoufalidis-le-q-holonomic p.11
Convention: `T = q^{1/4}`, so `v = T²`; all strands have the same colour `N`; `B₋` is built from `f₋`: with the printed `f₊` it is not inverse to `B₊`; the closed braid has the framing of its plane, whose writhe is the exponent sum; the empty link, `m = 0`, has 1; the colour `N = 0` gives 0 if `m > 0`. -/
noncomputable def framed (N m : ℕ) (w : List (Fin (m - 1) × Bool)) : LaurentPolynomial ℤ :=
  ∑ a : Fin m → Fin N,
    braidMatrix N m w a a * T (-(2 * (((N : ℤ) - 1) * (m : ℤ) - 2 * ∑ j, ((a j : ℕ) : ℤ))))

/-- The unframed coloured Jones polynomial `J^N` of a braid word `w` on `m` strands, for the
`N`-dimensional representation of `sl₂`: the framed coloured Jones polynomial
`ColoredJones.framed N m w` of the closed braid, whose framing has the writhe `e`, the exponent
sum of `w`, with the factor of the framing taken off.  The framed and the unframed polynomial
are related by `J^{fr,N} = q^{(N² - 1) e / 4} · J^N` in the variable `q` of the book, so that
`J^N` is `T^{(N² - 1) e}` times the framed polynomial.  It does not depend on the framing and
has the value `[N]` on the unknot.

See more: cdm-vassiliev-book p.324
Convention: `T` is the book's `q^{-1/4}`: its `q` is `t⁻¹` and Jones's `t` is `T⁴`, the `q` of `ColoredJones.framed`, which is `J^{fr,N}` for the closed braid framed by its plane, of writhe the exponent sum `e`, links included; `J^N` is `T^{(N²-1)e}` times it: 0 if `N = 0 < m`, 1 on no strand, as `framed`. -/
noncomputable def unnormalized (N m : ℕ) (w : List (Fin (m - 1) × Bool)) : LaurentPolynomial ℤ :=
  T (((N : ℤ) ^ 2 - 1) * wordExponent w) * framed N m w

open Classical in
/-- The normalised coloured Jones polynomial of a braid word `w` on `m` strands, for the
`N`-dimensional representation: the unframed coloured Jones polynomial
`ColoredJones.unnormalized N m w` of the word, which for a word whose closure is a knot is the
polynomial of the knot with framing `0`, divided by the quantum integer
`[N] = (v^N - v^{-N}) / (v - v⁻¹)`, its value on the unknot.  The division is exact: the value
is the Laurent polynomial `P` with `[N] · P = ColoredJones.unnormalized N m w`.  For `N ≥ 1`
and a word on at least one strand there is exactly one such `P`, the polynomial of the braid
with its first strand cut open; it has the value `1` on the unknot.  For the colour `0` and a
word on at least one strand every `P` is a quotient, and on no strand the polynomial `1` of the
empty link is a multiple of `[N]` for `N = 1` only; where there is no unique quotient the value
is `0`.

See more: garoufalidis-le-q-holonomic p.12
Convention: `T = q^{1/4}`; the knot is the closure of a braid word and its `J_K` for the framing 0 is the unframed `ColoredJones.unnormalized`; links get the same exact quotient of Laurent polynomials; where no unique quotient exists, for `N = 0` and on no strand for `N ≠ 1`, the value is 0. -/
noncomputable def normalized (N m : ℕ) (w : List (Fin (m - 1) × Bool)) : LaurentPolynomial ℤ :=
  if h : ∃! P : LaurentPolynomial ℤ, QuantumGroup.qInt v N * P = unnormalized N m w then h.choose
  else 0

end ColoredJones
