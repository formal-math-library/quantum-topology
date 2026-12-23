import Canon.Algebra.ContinuedFractions.Elementary
import Canon.NumberTheory.Pell.Computational
import Canon.NumberTheory.NumberField.RingOfIntegers.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.Real.Irrational

open Filter

namespace GenContFract

variable {K : Type*}

section Infinite

variable [DivisionRing K]

/-- The infinite continued fraction `[a₀, a₁, a₂, …]` in bracket notation: head `a₀`, partial
numerators `1` and partial denominators `a₁, a₂, …`; it never terminates. No sign condition is
imposed (Stein's value needs `aₙ > 0` for `n ≥ 1`, a hypothesis of the statements using it).
See more: Stein, *Elementary Number Theory*, §5.3, p. 104, prose.
Catalogue: nt-def-value-of-an-infinite-continued-fraction. -/
def ofSeq (a : ℕ → K) : GenContFract K :=
  ⟨a 0, Stream'.Seq.ofStream fun n ↦ Pair.mk 1 (a (n + 1))⟩

/-- The head of `[a₀, a₁, …]` is `a₀`.
See more: Stein, *Elementary Number Theory*, §5.3, p. 104, prose.
Catalogue: nt-def-value-of-an-infinite-continued-fraction. -/
@[simp]
theorem ofSeq_h (a : ℕ → K) : (ofSeq a).h = a 0 :=
  rfl

end Infinite

/-- The value of a continued fraction `g = [a₀, a₁, a₂, …]` over `ℝ`: the limit
`lim_{n → ∞} [a₀, …, aₙ]` of its convergents (the nested fractions `convs'`) whenever they
converge: in particular when the `aᵢ` are integers with `aᵢ > 0` for `i ≥ 1` (Stein, Thm. 5.3.6),
and for every terminating `g`. Only where the convergents have no limit is it unspecified junk.
See more: Stein, *Elementary Number Theory*, §5.3, p. 104, prose.
Catalogue: nt-def-value-of-an-infinite-continued-fraction. -/
noncomputable def value (g : GenContFract ℝ) : ℝ :=
  limUnder atTop g.convs'

end GenContFract

/-- A real number `α` is a *quadratic irrational* if it is irrational and is a root of a
quadratic polynomial `a X² + b X + c` with rational coefficients, `a ≠ 0`.
See more: Stein, *Elementary Number Theory*, Definition 5.5.1 (Quadratic Irrational).
Catalogue: nt-def-quadratic-irrational. -/
def IsQuadraticIrrational (α : ℝ) : Prop :=
  Irrational α ∧ ∃ a b c : ℚ, a ≠ 0 ∧ (a : ℝ) * α ^ 2 + b * α + c = 0

namespace Real

open scoped Nat

/-- Stein's integral sequence for the continued fraction of `e`:
`Tₙ = ∫₀¹ tⁿ (t − 1)ⁿ / n! · eᵗ dt` for `n ≥ 0`, so `T₀ = e − 1` and `T₁ = e − 3`.
See more: Stein, *Elementary Number Theory*, §5.4.3, prose.
Catalogue: nt-def-integral-sequence-t-n-for-the-continued-fraction-of-e. -/
noncomputable def expContFracIntegral (n : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t ^ n * (t - 1) ^ n / n ! * exp t

end Real

/-- A herd of the Sun god in Archimedes' cattle problem: the numbers `x, y, z, t` of white,
black, dappled and brown bulls, and the numbers `x', y', z', t'` of white, black, dappled and
brown cows.
See more: Lenstra, *Solving the Pell equation* (MSRI Publ. 44), §2, unnumbered (lines 8–40 of the
poem).
Catalogue: nt-con-cattle-problem-of-archimedes. -/
structure CattleHerd where
  /-- `x`, the white bulls. -/
  whiteBulls : ℕ
  /-- `y`, the black bulls. -/
  blackBulls : ℕ
  /-- `z`, the dappled bulls. -/
  dappledBulls : ℕ
  /-- `t`, the brown bulls. -/
  brownBulls : ℕ
  /-- `x'`, the white cows. -/
  whiteCows : ℕ
  /-- `y'`, the black cows. -/
  blackCows : ℕ
  /-- `z'`, the dappled cows. -/
  dappledCows : ℕ
  /-- `t'`, the brown cows. -/
  brownCows : ℕ

namespace CattleHerd

/-- A *competent* solution of the cattle problem: every count is positive and
`x = (1/2 + 1/3) y + t`, `y = (1/4 + 1/5) z + t`, `z = (1/6 + 1/7) x + t`,
`x' = (1/3 + 1/4)(y + y')`, `y' = (1/4 + 1/5)(z + z')`, `z' = (1/5 + 1/6)(t + t')`,
`t' = (1/6 + 1/7)(x + x')`.
See more: Lenstra, *Solving the Pell equation* (MSRI Publ. 44), §2, unnumbered (lines 8–40 of the
poem).
Catalogue: nt-con-cattle-problem-of-archimedes. -/
def IsCompetentSolution (H : CattleHerd) : Prop :=
  (0 < H.whiteBulls ∧ 0 < H.blackBulls ∧ 0 < H.dappledBulls ∧ 0 < H.brownBulls ∧
    0 < H.whiteCows ∧ 0 < H.blackCows ∧ 0 < H.dappledCows ∧ 0 < H.brownCows) ∧
  (H.whiteBulls : ℚ) = (1 / 2 + 1 / 3) * H.blackBulls + H.brownBulls ∧
  (H.blackBulls : ℚ) = (1 / 4 + 1 / 5) * H.dappledBulls + H.brownBulls ∧
  (H.dappledBulls : ℚ) = (1 / 6 + 1 / 7) * H.whiteBulls + H.brownBulls ∧
  (H.whiteCows : ℚ) = (1 / 3 + 1 / 4) * (H.blackBulls + H.blackCows) ∧
  (H.blackCows : ℚ) = (1 / 4 + 1 / 5) * (H.dappledBulls + H.dappledCows) ∧
  (H.dappledCows : ℚ) = (1 / 5 + 1 / 6) * (H.brownBulls + H.brownCows) ∧
  (H.brownCows : ℚ) = (1 / 6 + 1 / 7) * (H.whiteBulls + H.whiteCows)

/-- A solution of Archimedes' cattle problem (⸢supreme wisdom⸣): a competent solution in which
`x + y` is a perfect square and `z + t` is a triangular number `m (m + 1) / 2`.
See more: Lenstra, *Solving the Pell equation* (MSRI Publ. 44), §2, unnumbered (lines 8–40 of the
poem).
Catalogue: nt-con-cattle-problem-of-archimedes. -/
def IsSolution (H : CattleHerd) : Prop :=
  H.IsCompetentSolution ∧ IsSquare (H.whiteBulls + H.blackBulls) ∧
    ∃ m : ℕ, 2 * (H.dappledBulls + H.brownBulls) = m * (m + 1)

end CattleHerd
