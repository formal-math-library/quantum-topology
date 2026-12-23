import Canon.Hecke.LevelBraidQuotient
import Canon.Lemmas.Garside.PermBraid
import Canon.QuantumGroup.QNumber
import Mathlib.Data.Fintype.Perm

/-!
# The Jones-Wenzl idempotents of the Hecke algebra at a root of unity

For natural numbers `N` and `K` let `q = e^{2πi/(K+N)}`, with the roots `x = q^{1/2N}` and
`q^{1/2}`, and let `H_n` be the Hecke algebra `Hecke.LevelBraidQuotient N K n`: the complex group
algebra of the braid group on `n` strands modulo `x σ_i - x⁻¹ σ_i⁻¹ = q^{1/2} - q^{-1/2}`.  Each
permutation `π` of the `n` strands has a positive braid `w_π`, in which any two strands cross at
most once, and a length `ℓ(π)`, the number of crossings of `w_π`.  The two sums of the classes of
the braids `w_π` with the weights `(-x^{1-N})^{ℓ(π)}` and `(x^{1+N})^{ℓ(π)}`, divided by their
values under the two characters of `H_n`, are the Jones-Wenzl idempotents `g_n` and `f_n`.

## Main definitions

* `Hecke.LevelBraidQuotient.jonesWenzlIdempotents N K n`: the pair `(g_n, f_n)` of the two
  Jones-Wenzl idempotents; its entries are `Hecke.LevelBraidQuotient.qAntisymmetrizer N K n` and
  `Hecke.LevelBraidQuotient.qSymmetrizer N K n`.
-/

noncomputable section

namespace Hecke

/-- The root `x = q^{1/2N} = e^{2πi/(2N(K+N))}` of `q = e^{2πi/(K+N)}`, the coefficient of the
generators in the relation of the Hecke algebra `Hecke.LevelBraidQuotient N K n`. -/
def levelRoot (N K : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (2 * N * (K + N)))

/-- The root `q^{1/2} = e^{2πi/(2(K+N))}` of `q = e^{2πi/(K+N)}`, as a unit of the complex
numbers. -/
def levelSqrt (N K : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (2 * (K + N)))) (Complex.exp_ne_zero _)

/-- The positive braid `w_π` of a permutation `π` of `n` points: the product of the Artin
generators `σ i` along a word of least length that writes `π` as a product of transpositions of
neighbouring points, the letter `i` standing for the transposition of `i` and `i + 1`.  The
product is the same for all such words; for `n = 0` the braid is the trivial one. -/
def positivePermBraid : {n : ℕ} → Equiv.Perm (Fin n) → Braid.BraidGroup n
  | 0, _ => 1
  | m + 1, π => Garside.Perm.permBraid (fun i : Fin m => Braid.BraidGroup.σ (n := m + 1) i) π

/-- The sum `∑ c^{ℓ(π)} w_π` in the Hecke algebra `H_n = Hecke.LevelBraidQuotient N K n`, over all
permutations `π` of the `n` strands: `w_π` is the class of the positive braid of `π` and `ℓ(π)`
is the length of `π`, its number of inversions. -/
def LevelBraidQuotient.permBraidSum (N K n : ℕ) (c : ℂ) : LevelBraidQuotient N K n :=
  ∑ π : Equiv.Perm (Fin n),
    c ^ Garside.Perm.invCount π • LevelBraidQuotient.ofBraid N K (positivePermBraid π)

/-- The quantum antisymmetrizer `g_n = ([n]!)⁻¹ (q^{1/2})^{n(n-1)/2} ∑ (-x^{1-N})^{ℓ(π)} w_π` of
the Hecke algebra `H_n`, the sum over all permutations `π` of the `n` strands: the first of the
two Jones-Wenzl idempotents.  Where `[n]! = 0` the element is `0`. -/
def LevelBraidQuotient.qAntisymmetrizer (N K n : ℕ) : LevelBraidQuotient N K n :=
  ((QuantumGroup.qFactorial (levelSqrt N K) n)⁻¹ * (levelSqrt N K : ℂ) ^ n.choose 2) •
    LevelBraidQuotient.permBraidSum N K n
      (-(levelRoot N K ^ (1 - (N : ℤ))))

/-- The quantum symmetrizer `f_n = ([n]!)⁻¹ (q^{-1/2})^{n(n-1)/2} ∑ (x^{1+N})^{ℓ(π)} w_π` of the
Hecke algebra `H_n`, the sum over all permutations `π` of the `n` strands: the second of the two
Jones-Wenzl idempotents.  Where `[n]! = 0` the element is `0`. -/
def LevelBraidQuotient.qSymmetrizer (N K n : ℕ) : LevelBraidQuotient N K n :=
  ((QuantumGroup.qFactorial (levelSqrt N K) n)⁻¹ * ((levelSqrt N K)⁻¹ : ℂˣ) ^ n.choose 2) •
    LevelBraidQuotient.permBraidSum N K n
      (levelRoot N K ^ (1 + N))

/-- The Jones-Wenzl idempotents of the Hecke algebra `H_n` at the root of unity
`q = e^{2πi/(K+N)}`: the pair `(g_n, f_n)` of the quantum antisymmetrizer and the quantum
symmetrizer,

`g_n = ([n]!)⁻¹ q^{n(n-1)/4} ∑ (-q)^{(1-N)ℓ(π)/2N} w_π` and
`f_n = ([n]!)⁻¹ q^{-n(n-1)/4} ∑ q^{(1+N)ℓ(π)/2N} w_π`,

both sums over all permutations `π` of the `n` strands.  Here `w_π` is the class in `H_n` of the
positive braid of `π`, `ℓ(π)` is the length of `π`, and `[n]! = [1][2]⋯[n]` is the quantum
factorial, with `[j] = (q^{j/2} - q^{-j/2})/(q^{1/2} - q^{-1/2})`.  The fractional powers are
taken through the roots `x = q^{1/2N} = e^{2πi/(2N(K+N))}` and `q^{1/2} = e^{2πi/(2(K+N))}`: the
weights of `w_π` are `(-x^{1-N})^{ℓ(π)}` in `g_n` and `(x^{1+N})^{ℓ(π)}` in `f_n`, and the factors
`q^{±n(n-1)/4}` are `(q^{±1/2})^{n(n-1)/2}`.

Convention: the source has `N ≥ 2`, `K ≥ 1`, `n ≥ 1`, `[n]!` invertible; `[j]` is `QuantumGroup.qInt` at `q^{1/2}`, the sum `q^{(j-1)/2} + ⋯ + q^{(1-j)/2}`; where `[n]! = 0` both elements are `0`, for `n = 0` both are `1`; for `N = 0` the root `x` is `1`, for `K + N = 0` both roots are `1`.

See more: andersen-ueno-rt-from-cft p.8 -/
def LevelBraidQuotient.jonesWenzlIdempotents (N K n : ℕ) :
    LevelBraidQuotient N K n × LevelBraidQuotient N K n :=
  (LevelBraidQuotient.qAntisymmetrizer N K n, LevelBraidQuotient.qSymmetrizer N K n)

end Hecke

end
