import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Mul

/-!
# Modular invariants of affine `sl₂`

The integrable highest weight modules of affine `sl₂` at level `k` are labelled by `0, …, k`. Their
characters carry an action of the modular group through the matrices `S` and `T`. A modular
invariant is a matrix of multiplicities that commutes with both.

## Main definitions

* `AffineSl2.sMatrix k`, `AffineSl2.tMatrix k`: the modular matrices at level `k`.
* `AffineSl2.IsModularInvariant k Z`: `Z` is a modular invariant at level `k`.
* `AffineSl2.dSeriesMatrix k`: the matrix of type `D_{k/2+2}` at even level `k`.
* `AffineSl2.exceptionalE6`, `AffineSl2.exceptionalE7`, `AffineSl2.exceptionalE8`: the three
  exceptional matrices, at the levels `10`, `16` and `28`.
-/

open scoped Matrix Real

noncomputable section

namespace AffineSl2

/-- The matrix `S` of affine `sl₂` at level `k`: with `n = k + 2`, its entry at `(a, b)` is
`√(2/n) · sin (π (a + 1) (b + 1) / n)`.

See more: standard textbooks
Convention: the Kac–Peterson normalisation of the level-`k` modular data, with rows and columns labelled by the highest weights `0, …, k`. -/
def sMatrix (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  Matrix.of fun a b => ((Real.sqrt (2 / (k + 2)) *
    Real.sin (π * (((a : ℕ) + 1) * ((b : ℕ) + 1)) / (k + 2)) : ℝ) : ℂ)

/-- The matrix `T` of affine `sl₂` at level `k`: with `n = k + 2`, the diagonal matrix whose entry
at `a` is `exp (2πi ((a + 1)² / (4n) - 1/8))`.

See more: standard textbooks
Convention: `T` carries the phase of `exp (2πi (h - c/24))`, with `h = a(a + 2)/(4n)` and `c = 3k/n`. -/
def tMatrix (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  Matrix.diagonal fun a => Complex.exp
    (2 * π * Complex.I * (((a : ℕ) + 1) ^ 2 / (4 * (k + 2)) - 1 / 8))

/-- A modular invariant of affine `sl₂` at level `k`: a matrix with natural numbers as entries,
with entry `1` at the pair of vacuum labels, that commutes with `S` and with `T`.

See more: standard textbooks
Convention: a physical invariant in the sense of Cappelli, Itzykson and Zuber: non-negative integral multiplicities and a unique vacuum. -/
structure IsModularInvariant (k : ℕ) (Z : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) : Prop where
  /-- Every multiplicity is a natural number. -/
  exists_natCast : ∀ a b, ∃ m : ℕ, Z a b = m
  /-- The vacuum occurs once. -/
  vacuum : Z 0 0 = 1
  /-- `Z` commutes with `S`. -/
  mul_sMatrix : Z * sMatrix k = sMatrix k * Z
  /-- `Z` commutes with `T`. -/
  mul_tMatrix : Z * tMatrix k = tMatrix k * Z

/-- The matrix of type `D_{k/2+2}` at even level `k`. If `4 ∣ k` it is supported on pairs of even
labels, where it is `δ_{a,b} + δ_{a,k-b}`. Otherwise it is the permutation matrix that fixes the
even labels and sends an odd label `a` to `k - a`.

See more: standard textbooks
Convention: for even `k ≥ 2`, with labels the highest weights; at `k = 2` it is the identity. Outside the series the value has no meaning: at `k = 0` the first formula gives `2`, with no unique vacuum, and at odd `k` the second formula is used. -/
def dSeriesMatrix (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  Matrix.of fun a b =>
    if 4 ∣ k then
      if Even (a : ℕ) ∧ Even (b : ℕ) then
        (if a = b then 1 else 0) + (if (a : ℕ) + (b : ℕ) = k then 1 else 0)
      else 0
    else
      if Even (a : ℕ) then (if a = b then 1 else 0) else (if (a : ℕ) + (b : ℕ) = k then 1 else 0)

/-- The indicator column vector of a set `J` of labels at level `k`. -/
def labelVector (k : ℕ) (J : Finset ℕ) : Fin (k + 1) → ℂ :=
  fun a => if (a : ℕ) ∈ J then 1 else 0

/-- The exceptional matrix of type `E₆` at level `10`: the sum of the squares of the blocks
`{0, 6}`, `{3, 7}` and `{4, 10}` of labels.

See more: standard textbooks
Convention: labels are highest weights, one less than the shifted labels of Cappelli, Itzykson and Zuber. -/
def exceptionalE6 : Matrix (Fin 11) (Fin 11) ℂ :=
  Matrix.vecMulVec (labelVector 10 {0, 6}) (labelVector 10 {0, 6}) +
    Matrix.vecMulVec (labelVector 10 {3, 7}) (labelVector 10 {3, 7}) +
    Matrix.vecMulVec (labelVector 10 {4, 10}) (labelVector 10 {4, 10})

/-- The exceptional matrix of type `E₇` at level `16`: the sum of the squares of the blocks
`{0, 16}`, `{4, 12}`, `{6, 10}` and `{8}` of labels and of the two products of `{2, 14}` and `{8}`.

See more: standard textbooks
Convention: labels are highest weights, one less than the shifted labels of Cappelli, Itzykson and Zuber. -/
def exceptionalE7 : Matrix (Fin 17) (Fin 17) ℂ :=
  Matrix.vecMulVec (labelVector 16 {0, 16}) (labelVector 16 {0, 16}) +
    Matrix.vecMulVec (labelVector 16 {4, 12}) (labelVector 16 {4, 12}) +
    Matrix.vecMulVec (labelVector 16 {6, 10}) (labelVector 16 {6, 10}) +
    Matrix.vecMulVec (labelVector 16 {8}) (labelVector 16 {8}) +
    Matrix.vecMulVec (labelVector 16 {2, 14}) (labelVector 16 {8}) +
    Matrix.vecMulVec (labelVector 16 {8}) (labelVector 16 {2, 14})

/-- The exceptional matrix of type `E₈` at level `28`: the sum of the squares of the blocks
`{0, 10, 18, 28}` and `{6, 12, 16, 22}` of labels.

See more: standard textbooks
Convention: labels are highest weights, one less than the shifted labels of Cappelli, Itzykson and Zuber. -/
def exceptionalE8 : Matrix (Fin 29) (Fin 29) ℂ :=
  Matrix.vecMulVec (labelVector 28 {0, 10, 18, 28}) (labelVector 28 {0, 10, 18, 28}) +
    Matrix.vecMulVec (labelVector 28 {6, 12, 16, 22}) (labelVector 28 {6, 12, 16, 22})

end AffineSl2
