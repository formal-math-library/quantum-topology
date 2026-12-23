import Canon.Algebra.Algebra.Elementary
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.AdjoinRoot

noncomputable section

namespace Polynomial

variable {R : Type*}

/-- The length `len(g)` of `g ∈ R[X]`: `deg g + 1` if `g ≠ 0` and `1` if `g = 0`, i.e.
`natDegree g + 1`, the number of entries of the coefficient vector of `g`.
See more: shoup-computational-intro, §17.1, unnumbered (p. 466, prose).
Catalogue: nt-def-length-of-a-polynomial-len-g. -/
def len [Semiring R] (g : R[X]) : ℕ :=
  g.natDegree + 1

/-- The coefficient vector `(a₀, …, a_{k-1})` of `g = ∑ aᵢ Xⁱ`, with `k = len g`: for `g ≠ 0` the
last entry is the leading coefficient (no padding); the zero polynomial is represented by `(0)`.
This is Mathlib's `Polynomial.toFn` (the first `k` coefficients) at the normalised length `len g`.
See more: shoup-computational-intro, §17.1, unnumbered (p. 465, prose).
Catalogue: nt-def-coefficient-vector-representation-of-a-polynomial. -/
def coeffVector [Semiring R] (g : R[X]) : Fin g.len → R :=
  toFn g.len g

/-- The polynomial `∑_{i<k} aᵢ Xⁱ` of a vector `(a₀, …, a_{k-1}) ∈ Rᵏ`, as an `R`-linear map; it
inverts `coeffVector`, and also reads vectors padded with leading zeros. This is the inverse of
Mathlib's `Polynomial.degreeLTEquiv R k` followed by the inclusion of `degreeLT R k`; it agrees
with Mathlib's `Polynomial.ofFn k` (`ofCoeffVector_eq_ofFn` in the sanity file).
See more: shoup-computational-intro, §17.1, unnumbered (p. 465, prose).
Catalogue: nt-def-coefficient-vector-representation-of-a-polynomial. -/
def ofCoeffVector [Semiring R] (k : ℕ) : (Fin k → R) →ₗ[R] R[X] :=
  (degreeLT R k).subtype ∘ₗ (degreeLTEquiv R k).symm.toLinearMap

/-- Kronecker substitution `Y ↦ Xᵗ`: the `R[X]`-algebra map `R[X][Y] → R[X]`,
`∑ gᵢ Yⁱ ↦ ∑ gᵢ X^{ti}`. For the integer instance the substitution is `X ↦ 2ᵗ`, i.e.
`Polynomial.eval (2 ^ t)` on `ℤ[X]`, decoded by `kroneckerUnpackInt`.
See more: shoup-computational-intro, §17.6, unnumbered (Exercises 17.19-17.20).
Catalogue: nt-con-kronecker-substitution. -/
def kroneckerSubst [CommSemiring R] (t : ℕ) : R[X][X] →ₐ[R[X]] R[X] :=
  aeval (X ^ t)

/-- Reading off the blocks of a Kronecker substitution: the `R`-linear map `R[X] → R[X][Y]` with
`a Xⁿ ↦ a X^{n mod t} Y^{⌊n/t⌋}`, so the coefficient of `Yⁱ` is the block `∑_{j<t} f_{ti+j} Xʲ`.
It inverts `kroneckerSubst t` on polynomials whose coefficients have degree `< t`.
See more: shoup-computational-intro, §17.6, unnumbered (Exercises 17.19-17.20).
Catalogue: nt-con-kronecker-substitution. -/
def kroneckerUnpack [CommSemiring R] (t : ℕ) : R[X] →ₗ[R] R[X][X] :=
  lsum fun n => ((monomial (n / t) : R[X] →ₗ[R[X]] R[X][X]).restrictScalars R).comp
    (monomial (n % t))

/-- Decoding the integer Kronecker substitution: the polynomial `∑ dᵢ Xⁱ ∈ ℤ[X]` whose
coefficients are the base-`2ᵗ` digits `dᵢ` of `N`, least significant first; it inverts
`g ↦ g(2ᵗ)` on polynomials with coefficients in `[0, 2ᵗ)`.
See more: shoup-computational-intro, §17.6, unnumbered (Exercises 17.19-17.20).
Catalogue: nt-con-kronecker-substitution. -/
def kroneckerUnpackInt (t N : ℕ) : ℤ[X] :=
  ofCoeffVector _ fun i => ((Nat.digits (2 ^ t) N).get i : ℤ)

end Polynomial

/-- `ω` is a primitive `2ⁿ`-th root of unity in Shoup's sense: `ω = 1` if `n = 0`, and
`ω^{2^{n-1}} = -1` if `n ≥ 1`. When `2 ≠ 0` in `R` this forces multiplicative order exactly `2ⁿ`;
it is stronger than `IsPrimitiveRoot ω (2ⁿ)` in general (in `ℤ/8`, `3` has order `2` but `3 ≠ -1`).
See more: shoup-computational-intro, §17.6, unnumbered (before Exercise 17.21).
Catalogue: nt-def-primitive-root-of-unity-2. -/
def IsPrimitiveTwoPowRoot {R : Type*} [Ring R] : R → ℕ → Prop
  | ω, 0 => ω = 1
  | ω, n + 1 => ω ^ 2 ^ n = -1

namespace Polynomial

variable {R : Type*}

/-- The evaluation map `E_{n,ω} : R^{2ⁿ} → R^{2ⁿ}` (discrete Fourier transform), the `R`-linear
map `(a₀, …, a_{2ⁿ-1}) ↦ (g(1), g(ω), …, g(ω^{2ⁿ-1}))` with `g = ∑ aᵢ Xⁱ`.
See more: shoup-computational-intro, §17.6, unnumbered (before Exercise 17.22).
Catalogue: nt-con-discrete-fourier-transform. -/
def dft [CommRing R] (n : ℕ) (ω : R) : (Fin (2 ^ n) → R) →ₗ[R] Fin (2 ^ n) → R :=
  LinearMap.pi fun j => leval (ω ^ (j : ℕ)) ∘ₗ ofCoeffVector (2 ^ n)

/-- The fast Fourier transform `FFT(n, ω; a₀, …, a_{2ⁿ-1})`: for `n = 0` return `a₀`; otherwise
transform the even-indexed and the odd-indexed entries with `ω²`, giving `α` and `β`, and return
`γᵢ = αᵢ + βᵢ ωⁱ`, `γ_{i+2^{n-1}} = αᵢ - βᵢ ωⁱ` for `i < 2^{n-1}`.
See more: shoup-computational-intro, Exercise 17.22, unnumbered construction (FFT algorithm).
Catalogue: nt-con-fast-fourier-transform. -/
def fft [CommRing R] : (n : ℕ) → R → (Fin (2 ^ n) → R) → Fin (2 ^ n) → R
  | 0, _, a => a
  | n + 1, ω, a =>
    let α := fft n (ω ^ 2) fun i => a ⟨2 * i, by have := i.2; rw [Nat.pow_succ]; omega⟩
    let β := fft n (ω ^ 2) fun i => a ⟨2 * i + 1, by have := i.2; rw [Nat.pow_succ]; omega⟩
    fun k => if h : (k : ℕ) < 2 ^ n then α ⟨k, h⟩ + β ⟨k, h⟩ * ω ^ (k : ℕ) else
      α ⟨k - 2 ^ n, by have := k.2; have := Nat.pow_succ 2 n; omega⟩ -
        β ⟨k - 2 ^ n, by have := k.2; have := Nat.pow_succ 2 n; omega⟩ * ω ^ ((k : ℕ) - 2 ^ n)

/-- FFT-based multiplication of `g, h ∈ R[X]` of length at most `ℓ`, with `2_R` a unit and `ω` a
primitive `2ⁿ`-th root of unity, `2ℓ ≤ 2ⁿ < 4ℓ`: pad the coefficients of `g, h` to vectors `a, b`
of length `2ⁿ` (zero from index `ℓ` on), multiply `FFT(n, ω; a)` and `FFT(n, ω; b)` pointwise,
apply `2^{-n} FFT(n, ω⁻¹; ·)` (with `ω⁻¹ = ω^{2ⁿ-1}`), and return `∑_{i ≤ 2ℓ-2} cᵢ Xⁱ`.
See more: shoup-computational-intro, Exercise 17.23, unnumbered construction.
Catalogue: nt-con-fft-based-polynomial-multiplication. -/
def fftMul [CommRing R] [Invertible (2 : R)] (n : ℕ) (ω : R) (ℓ : ℕ) (g h : R[X]) : R[X] :=
  let a : Fin (2 ^ n) → R := fun i => if (i : ℕ) < ℓ then g.coeff i else 0
  let b : Fin (2 ^ n) → R := fun i => if (i : ℕ) < ℓ then h.coeff i else 0
  let c := (⅟(2 : R)) ^ n • fft n (ω ^ (2 ^ n - 1)) (fft n ω a * fft n ω b)
  ofCoeffVector (2 ^ n) fun i => if (i : ℕ) < 2 * ℓ - 1 then c i else 0

/-- Multiplication of `g, h ∈ R[X]` of length at most `ℓ` through a manufactured root of unity
(one level of Shoup's recursion): with `k = max 1 ⌊√(ℓ/2)⌋`, `m = ⌈ℓ/k⌉` and `n` least with
`2m ≤ 2ⁿ`, cut `g, h` into `m` blocks of length `k` (`g = ∑ gᵢ X^{ki}`), map the blocks to
`E = R[X]/(X^{2^{n-1}} + 1)`, multiply in `E[Y]` by `fftMul` with `ω = [X]`, lift each coefficient
to its representative of degree `< 2^{n-1}`, and substitute `Y ↦ Xᵏ`. The products in `E` are
`E`'s own; the recursion (d) only changes how they are computed.
See more: shoup-computational-intro, Exercise 17.24, unnumbered construction.
Catalogue: nt-con-recursive-polynomial-multiplication-via-manufactured-roots-o. -/
def manufacturedRootMul [CommRing R] [Invertible (2 : R)] (ℓ : ℕ) (g h : R[X]) : R[X] :=
  let k := max 1 (Nat.sqrt (ℓ / 2))
  let m := (ℓ + k - 1) / k
  go k m (Nat.clog 2 (2 * m)) g h
where
  /-- The construction for given block length `k`, block count `m` and FFT size `2ⁿ`, with
  `E = R[X]/(X^{2^{n-1}} + 1)` and `ω = [X] ∈ E`.
  See more: shoup-computational-intro, Exercise 17.24, unnumbered construction.
  Catalogue: nt-con-recursive-polynomial-multiplication-via-manufactured-roots-o. -/
  go (k m n : ℕ) (g h : R[X]) : R[X] :=
    let hq : (X ^ 2 ^ (n - 1) + C 1 : R[X]).Monic := monic_X_pow_add_C 1 (by positivity)
    letI : Invertible (2 : AdjoinRoot (X ^ 2 ^ (n - 1) + C 1 : R[X])) :=
      (Invertible.map (AdjoinRoot.of _) 2).copy 2 (map_ofNat _ 2).symm
    let F := fftMul n (AdjoinRoot.root _) m ((kroneckerUnpack k g).map (AdjoinRoot.mk _))
      ((kroneckerUnpack k h).map (AdjoinRoot.mk _))
    kroneckerSubst k (F.sum fun i e => monomial i (AdjoinRoot.modByMonicHom hq e))

end Polynomial
