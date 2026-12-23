import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Ring.Basic

/-!
# The matrices of the Lawrence–Krammer representation

Bigelow's Theorem 4.1 describes the Lawrence–Krammer representation of the braid group on `n`
strands on a free module with basis `v_{j,k}`, `1 ≤ j < k ≤ n`, by an explicit formula for the
image of each basis vector under each Artin generator. This file records that formula, over an
arbitrary commutative ring `R` with two parameters `q` and `t`.

All indices are numbered from `0`, as are the Artin generators in `Canon.Braid.Basic`: the basis
vectors are indexed by the pairs `(j, k)` with `j < k < n`, and the generator with index `i`
exchanges the positions `i` and `i + 1`. The six cases of the formula are invariant under a
common shift of `i`, `j` and `k`, so they read as in the source.

## Main definitions

* `LawrenceKrammer.coeff q t i j k a b`: the coefficient of the basis vector `v_{a,b}` in the
  image of `v_{j,k}` under the generator with index `i`.
* `LawrenceKrammer.genMatrix q t n i`: the matrix of the generator with index `i` on the basis
  of pairs `(j, k)`, `j < k < n`.
-/

namespace LawrenceKrammer

variable {R : Type*} [CommRing R]

/-- The coefficient of the basis vector `v_{a,b}` in the image of the basis vector `v_{j,k}`
(for `j < k`) under the Artin generator with index `i`. The six cases are those of the formula
of Theorem 4.1, in the order: `i = j - 1`; `i = j ≠ k - 1`; `i = k - 1 ≠ j`; `i = k`;
`i = j = k - 1`; and `i ∉ {j - 1, j, k - 1, k}`, where the vector is fixed. In each case the
image is a combination of at most three basis vectors, and the coefficient is the sum of the
contributions of those equal to `v_{a,b}`. -/
def coeff (q t : R) (i j k a b : ℕ) : R :=
  if i + 1 = j then
    (if (i, k) = (a, b) then q else 0) + (if (i, j) = (a, b) then q ^ 2 - q else 0) +
      (if (j, k) = (a, b) then 1 - q else 0)
  else if i = j ∧ i + 1 ≠ k then
    if (j + 1, k) = (a, b) then 1 else 0
  else if i + 1 = k ∧ i ≠ j then
    (if (j, i) = (a, b) then q else 0) + (if (j, k) = (a, b) then 1 - q else 0) -
      (if (i, k) = (a, b) then (q ^ 2 - q) * t else 0)
  else if i = k then
    if (j, k + 1) = (a, b) then 1 else 0
  else if i = j ∧ i + 1 = k then
    if (j, k) = (a, b) then -(t * q ^ 2) else 0
  else
    if (j, k) = (a, b) then 1 else 0

/-- The matrix of the Artin generator with index `i` in the Lawrence–Krammer representation of
the braid group on `n` strands, with parameters `q` and `t` in a commutative ring: rows and
columns are indexed by the pairs `(j, k)` with `j < k < n`, and the column of `(j, k)` holds the
coefficients of the image of the basis vector `v_{j,k}`, namely

* `v_{j,k}` if `i ∉ {j - 1, j, k - 1, k}`;
* `q v_{i,k} + (q² - q) v_{i,j} + (1 - q) v_{j,k}` if `i = j - 1`;
* `v_{j+1,k}` if `i = j ≠ k - 1`;
* `q v_{j,i} + (1 - q) v_{j,k} - (q² - q) t v_{i,k}` if `i = k - 1 ≠ j`;
* `v_{j,k+1}` if `i = k`;
* `-t q² v_{j,k}` if `i = j = k - 1`.

See more: bigelow-braid-groups-linear p.10
Convention: indices from 0 (`i` is the source's σ_{i+1}, `(j, k)` its v_{j+1,k+1}); column `(j, k)` is the image of v_{j,k}; the case `i = k - 1 ≠ j` ends in minus (q² - q) t v_{i,k}: with the printed plus, σ₁σ₂σ₁ v_{1,3} and σ₂σ₁σ₂ v_{1,3} differ (v_{1,2}-coefficients -tq²(q² - q) and tq²(q² - q)). -/
def genMatrix (q t : R) (n : ℕ) (i : Fin (n - 1)) :
    Matrix {p : Fin n × Fin n // p.1 < p.2} {p : Fin n × Fin n // p.1 < p.2} R :=
  Matrix.of fun a b => coeff q t i b.1.1 b.1.2 a.1.1 a.1.2

end LawrenceKrammer
