import Canon.Algebra.Polynomial.Gcd
import Canon.Data.ZMod.Elementary
import Mathlib.LinearAlgebra.Lagrange

noncomputable section

open Polynomial Function

namespace Polynomial

variable {R : Type*} [CommRing R] {k : ℕ}

/-- **Coordinatewise evaluation at `k` points.** For points `s_1, …, s_k`, the map
`ρ(r_0, …, r_{k-1}) = (ρ_{s_1}(r), …, ρ_{s_k}(r))`, where `ρ_s(r) = ∑_{i<k} r_i s^i` is the value at
`s` of `r_0 + r_1 X + ⋯ + r_{k-1} X^{k-1}`: the Vandermonde matrix `(s_j^i)` applied to `r`.
For distinct points in a field it is a bijection (Lagrange interpolation).
See more: shoup-computational-intro, Example 8.27, equation (8.17) (p. 231).
Catalogue: nt-con-coordinatewise-polynomial-evaluation-map-at-k-distinct-point. -/
def evalAtPoints (s : Fin k → R) (r : Fin k → R) : Fin k → R :=
  (Matrix.vandermonde s).mulVec r

end Polynomial

namespace EuclideanDomain

variable {R : Type*} [EuclideanDomain R] [DecidableEq R]

local instance : WellFoundedRelation R := ⟨EuclideanDomain.r, EuclideanDomain.r_wellFounded⟩

/-- **The extended Euclidean algorithm stopped at a test.** Called on the triples `(r, s, t)`,
`(r', s', t')` of consecutive indices `i, i + 1` of `EEA(a, b)`, it returns `(r_j, s_j, t_j)` for
the least `j ≥ i` with `stop r_j`; the next triple is `(r mod r', s − q s', t − q t')`,
`q = r div r'`. Started at `(a, 1, 0)`, `(b, 0, 1)`. If `r' = 0` and `stop r` fails it returns
`(0, s', t')`, the final triple `(r_{λ+1}, s_{λ+1}, t_{λ+1})`.
See more: shoup-computational-intro, §4.6.2, unnumbered (p. 96).
Catalogue: nt-con-chinese-remainder-error-correcting-code. -/
def xgcdUntil (stop : R → Prop) [DecidablePred stop] (r s t r' s' t' : R) : R × R × R :=
  if stop r then (r, s, t)
  else if h : r' = 0 then (r', s', t')
  else
    have _ := mod_lt r h
    xgcdUntil stop r' s' t' (r % r') (s - r / r' * s') (t - r / r' * t')
termination_by r'

end EuclideanDomain

namespace Polynomial

variable {F : Type*} [Field F] [DecidableEq F] {k : ℕ}

/-- **Reed–Solomon code.** For points `x_1, …, x_k` of a field `F` and `m : ℕ`, the code
`{(g(x_1), …, g(x_k)) : g ∈ F[X], deg g < m}`, the image of the polynomials of degree `< m` under
evaluation at the points; a subspace of `F^k`. The source takes the points distinct (then the
encoding `g ↦ (g(x_i))_i` is injective for `m ≤ k`); `m = 0` gives the zero code.
See more: shoup-computational-intro, §17.5.2, unnumbered, prose (p. 477).
Catalogue: nt-def-reed-solomon-code. -/
def reedSolomonCode (x : Fin k → F) (m : ℕ) : Submodule F (Fin k → F) :=
  (degreeLT F m).map (LinearMap.pi fun i => leval (x i))

open scoped Classical in
/-- **Reed–Solomon decoding.** On a received vector `z ∈ F^k`: interpolate `h`, `deg h < k`,
`h(x_i) = z_i`; run `EEA(f, h)` with `f = ∏ (X − x_i)`, stopped at the first `r_j` with
`deg r_j < m + ℓ`; output `r_j / t_j` if `t_j ∣ r_j`, and `none` (⸢error⸣) otherwise. It corrects
up to `ℓ` errors in a codeword of `reedSolomonCode x m` when the points are distinct and
`k ≥ 2ℓ + m`; with `ℓ = 0` it is interpolation.
See more: shoup-computational-intro, §17.5.2, unnumbered, prose (p. 477).
Catalogue: nt-def-reed-solomon-code. -/
def reedSolomonDecode (x : Fin k → F) (m ℓ : ℕ) (z : Fin k → F) : Option F[X] :=
  let e := EuclideanDomain.xgcdUntil (fun r : F[X] => r.degree < ↑(m + ℓ))
    (Lagrange.nodal Finset.univ x) 1 0 (Lagrange.interpolate Finset.univ x z) 0 1
  if e.2.2 ∣ e.1 then some (e.1 / e.2.2) else none

end Polynomial

namespace Int

variable {k : ℕ}

/-- **CRT encoding.** The encoding `(a_1, …, a_k)`, `a_i = a mod n_i`, of an integer `a` for
moduli `n_1, …, n_k`, with `a_i` in `ZMod (n i)` (for `n_i > 0` the residues `0, …, n_i − 1`).
See more: shoup-computational-intro, §4.6.2, unnumbered (p. 96).
Catalogue: nt-con-chinese-remainder-error-correcting-code. -/
def crtEncode (n : Fin k → ℕ) (a : ℤ) : (i : Fin k) → ZMod (n i) :=
  fun i => (a : ZMod (n i))

/-- **Good positions.** For the CRT encoding `(a_i)` of `a` and a received word `(b_i)`, the set
`G = {i : a_i = b_i}` of positions received correctly.
See more: shoup-computational-intro, §4.6.2, unnumbered (p. 95).
Catalogue: nt-def-good-and-bad-positions-in-a-corrupted-crt-encoding. -/
def crtGoodPositions (n : Fin k → ℕ) (a : ℤ) (b : (i : Fin k) → ZMod (n i)) : Finset (Fin k) :=
  Finset.univ.filter fun i => crtEncode n a i = b i

/-- **Bad positions.** For the CRT encoding `(a_i)` of `a` and a received word `(b_i)`, the set
`B = {i : a_i ≠ b_i}` of corrupted positions; `G` and `B` partition `{1, …, k}`, and `|B|` is the
Hamming distance, so the source's error bound `|B| ≤ ℓ` is `hammingDist (crtEncode n a) b ≤ ℓ`.
See more: shoup-computational-intro, §4.6.2, unnumbered (p. 95).
Catalogue: nt-def-good-and-bad-positions-in-a-corrupted-crt-encoding. -/
def crtBadPositions (n : Fin k → ℕ) (a : ℤ) (b : (i : Fin k) → ZMod (n i)) : Finset (Fin k) :=
  Finset.univ.filter fun i => crtEncode n a i ≠ b i

/-- **Chinese-remainder error-correcting decoding.** For pairwise coprime moduli `n_1, …, n_k`,
`n = ∏ n_i`, bounds `M, P` and a received word `(b_i)`: (1) the CRT lift `b`, `0 ≤ b < n`,
`b ≡ b_i (mod n_i)`; (2) `EEA(n, b)` stopped at the first `r_j ≤ r* = MP` (Theorem 4.9 with
`t* = P`); (3) `r_j / t_j` if `t_j ∣ r_j`, and `none` (⸢error⸣) otherwise. When `0 ≤ a ≤ M`,
`n > 2MP²`, `P` bounds the product of any `ℓ` moduli and at most `ℓ` positions are bad, the
output is `a`.
See more: shoup-computational-intro, §4.6.2, unnumbered (p. 96).
Catalogue: nt-con-chinese-remainder-error-correcting-code. -/
def crtDecode (n : Fin k → ℕ) (hn : Pairwise (Nat.Coprime on n)) (M P : ℕ)
    (b : (i : Fin k) → ZMod (n i)) : Option ℤ :=
  let c : ℤ := ((ZMod.prodEquivPi n hn).symm b).val
  let e := EuclideanDomain.xgcdUntil (fun r : ℤ => r ≤ ↑(M * P)) (∏ i, (n i : ℤ)) 1 0 c 0 1
  if e.2.2 ∣ e.1 then some (e.1 / e.2.2) else none

end Int
