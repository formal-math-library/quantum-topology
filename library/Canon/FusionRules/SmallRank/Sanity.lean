/-
Tests for the fusion rules of the modular categories of small rank.
-/
import Canon.FusionRules.SmallRank
import Canon.Lemmas.FSymbol.FusionRules
import Canon.Lemmas.FusionMat.Dagger
import Canon.Lemmas.FusionMat.FibonacciComplex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic

/-!
# Tests for the small-rank fusion rules

Each table is compared with an independent description: the truncated Clebsch–Gordan rule of
quantum `SU(2)` at level `k` (the label `c` occurs in the product of `a` and `b` when
`|a - b| ≤ c ≤ a + b`, `a + b + c` is even and `a + b + c ≤ 2k`), restricted to the even labels
for the three integer-spin tables, and the product of two tables for `Fib × Fib` and for level 3.
Further tests: unit, commutativity, associativity, self-duality of every label, the printed
products, the quantum dimensions of the source as characters of the rules, Frobenius
reciprocity, and the fact that no two of the three tables of rank four are relabellings of each
other, nor is the table of rank three a relabelling of the Ising rules or of the rules of the
group `ℤ/3`. The Fibonacci
table is moreover realised by a fusion category: the Fibonacci category over the complex
numbers.
-/

namespace FusionRulesSanity

open FusionRules

/-- The truncated Clebsch–Gordan rule of quantum `SU(2)` at level `k`, on labels `a` (twice the
spin): `c` occurs in the product of `a` and `b`, with multiplicity one, exactly when
`|a - b| ≤ c ≤ a + b`, the sum `a + b + c` is even and `a + b + c ≤ 2k`. -/
def su2Level (k a b c : ℕ) : ℕ :=
  if a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧ Even (a + b + c) ∧ a + b + c ≤ 2 * k then 1 else 0

/-! ### Comparison with the truncated Clebsch–Gordan rule -/

/-- The table of level 3 is the truncated Clebsch–Gordan rule at `k = 3`, the label `i`
having spin `i/2`. -/
theorem a13_eq_su2Level : ∀ i j l : Fin 4, a13 i j l = su2Level 3 i j l := by decide

/-- The Fibonacci rules are the rule of level 3 on the integer spins `0, 1`
(labels `0, 2`). -/
theorem fibonacci_eq_su2Level :
    ∀ i j l : Fin 2, fibonacci i j l = su2Level 3 (2 * i) (2 * j) (2 * l) := by decide

/-- The rules of `(A₁, 5)_{1/2}` are the rule of level 5 on the integer spins, with
`1, α, β` the labels `0, 4, 2`. -/
theorem a15Half_eq_su2Level :
    ∀ i j l : Fin 3, a15Half i j l = su2Level 5 (![0, 4, 2] i) (![0, 4, 2] j) (![0, 4, 2] l) := by
  decide

/-- The rules of `(A₁, 7)_{1/2}` are the rule of level 7 on the integer spins, with
`1, α, ω, ρ` the labels `0, 6, 2, 4`. -/
theorem a17Half_eq_su2Level :
    ∀ i j l : Fin 4,
      a17Half i j l = su2Level 7 (![0, 6, 2, 4] i) (![0, 6, 2, 4] j) (![0, 6, 2, 4] l) := by
  decide

/-! ### Products of rules -/

/-- The rules of `Fib × Fib` are the product of two copies of the Fibonacci rules, the pair
`(a, a')` of labels being the label `a + 2a'`: `X = (τ, 1)`, `Y = (1, τ)`, `Z = (τ, τ)`. -/
theorem fibFib_eq_prod :
    ∀ a a' b b' c c' : Fin 2,
      fibFib (![![0, 2], ![1, 3]] a a') (![![0, 2], ![1, 3]] b b') (![![0, 2], ![1, 3]] c c') =
        fibonacci a b c * fibonacci a' b' c' := by decide

/-- The rules of level 3 are the product of the Fibonacci rules with the rules of the group
`ℤ/2`, the pair `(a, x)` being the label `![![0, 3], ![2, 1]] a x`: `τ = (τ, 0)`, `s = (1, 1)`,
`φ = (τ, 1)`. -/
theorem a13_eq_prod :
    ∀ (a b c : Fin 2) (x y z : Fin 2),
      a13 (![![0, 3], ![2, 1]] a x) (![![0, 3], ![2, 1]] b y) (![![0, 3], ![2, 1]] c z) =
        fibonacci a b c * (if z = x + y then 1 else 0) := by decide

/-! ### Unit, commutativity, associativity, duality -/

/-- The label `0` is a unit of each table. -/
theorem zero_unit :
    (∀ j l : Fin 2, fibonacci 0 j l = if j = l then 1 else 0) ∧
    (∀ j l : Fin 3, a15Half 0 j l = if j = l then 1 else 0) ∧
    (∀ j l : Fin 4, a17Half 0 j l = if j = l then 1 else 0) ∧
    (∀ j l : Fin 4, a13 0 j l = if j = l then 1 else 0) ∧
    (∀ j l : Fin 4, fibFib 0 j l = if j = l then 1 else 0) := by decide

/-- Each table is commutative. -/
theorem comm :
    (∀ i j l : Fin 2, fibonacci i j l = fibonacci j i l) ∧
    (∀ i j l : Fin 3, a15Half i j l = a15Half j i l) ∧
    (∀ i j l : Fin 4, a17Half i j l = a17Half j i l) ∧
    (∀ i j l : Fin 4, a13 i j l = a13 j i l) ∧
    (∀ i j l : Fin 4, fibFib i j l = fibFib j i l) := by decide

/-- The Fibonacci rules are associative. -/
theorem fibonacci_assoc :
    ∀ i j l m : Fin 2,
      ∑ e, fibonacci i j e * fibonacci e l m = ∑ e, fibonacci j l e * fibonacci i e m := by
  decide

/-- The rules of `(A₁, 5)_{1/2}` are associative. -/
theorem a15Half_assoc :
    ∀ i j l m : Fin 3,
      ∑ e, a15Half i j e * a15Half e l m = ∑ e, a15Half j l e * a15Half i e m := by
  decide

/-- The rules of `(A₁, 7)_{1/2}` are associative. -/
theorem a17Half_assoc :
    ∀ i j l m : Fin 4,
      ∑ e, a17Half i j e * a17Half e l m = ∑ e, a17Half j l e * a17Half i e m := by
  decide

/-- The rules of level 3 are associative. -/
theorem a13_assoc :
    ∀ i j l m : Fin 4, ∑ e, a13 i j e * a13 e l m = ∑ e, a13 j l e * a13 i e m := by
  decide

/-- The rules of `Fib × Fib` are associative. -/
theorem fibFib_assoc :
    ∀ i j l m : Fin 4, ∑ e, fibFib i j e * fibFib e l m = ∑ e, fibFib j l e * fibFib i e m := by
  decide

/-- Every label of each table is self-dual: the trivial label occurs in the product of `i` and
`j` exactly when `i = j`, and then once. -/
theorem self_dual :
    (∀ i j : Fin 2, fibonacci i j 0 = if i = j then 1 else 0) ∧
    (∀ i j : Fin 3, a15Half i j 0 = if i = j then 1 else 0) ∧
    (∀ i j : Fin 4, a17Half i j 0 = if i = j then 1 else 0) ∧
    (∀ i j : Fin 4, a13 i j 0 = if i = j then 1 else 0) ∧
    (∀ i j : Fin 4, fibFib i j 0 = if i = j then 1 else 0) := by decide

/-! ### The printed products -/

/-- The product of two vectors of multiplicities under a table of fusion rules: the fusion
product of two formal sums of labels. -/
def mul {n : ℕ} (N : Fin n → Fin n → Fin n → ℕ) (x y : Fin n → ℕ) : Fin n → ℕ :=
  fun l => ∑ i, ∑ j, x i * y j * N i j l

/-- Fibonacci: `τ² = 1 + τ`. -/
theorem fibonacci_tau_sq : mul fibonacci ![0, 1] ![0, 1] = ![1, 1] := by decide

/-- `(A₁, 5)_{1/2}`: `α² = 1 + β`, `αβ = α + β`, `β² = 1 + α + β`. -/
theorem a15Half_products :
    mul a15Half ![0, 1, 0] ![0, 1, 0] = ![1, 0, 1] ∧
    mul a15Half ![0, 1, 0] ![0, 0, 1] = ![0, 1, 1] ∧
    mul a15Half ![0, 0, 1] ![0, 0, 1] = ![1, 1, 1] := by decide

/-- `(A₁, 7)_{1/2}`: `α² = 1 + ω`, `αω = α + ρ`, `αρ = ω + ρ`, `ω² = 1 + ω + ρ`,
`ωρ = α + ω + ρ`, `ρ² = 1 + α + ω + ρ`. -/
theorem a17Half_products :
    mul a17Half ![0, 1, 0, 0] ![0, 1, 0, 0] = ![1, 0, 1, 0] ∧
    mul a17Half ![0, 1, 0, 0] ![0, 0, 1, 0] = ![0, 1, 0, 1] ∧
    mul a17Half ![0, 1, 0, 0] ![0, 0, 0, 1] = ![0, 0, 1, 1] ∧
    mul a17Half ![0, 0, 1, 0] ![0, 0, 1, 0] = ![1, 0, 1, 1] ∧
    mul a17Half ![0, 0, 1, 0] ![0, 0, 0, 1] = ![0, 1, 1, 1] ∧
    mul a17Half ![0, 0, 0, 1] ![0, 0, 0, 1] = ![1, 1, 1, 1] := by decide

/-- Level 3: `φ² = 1 + τ`, `φτ = φ + s`, `φs = τ`, `τ² = 1 + τ`, `τs = φ`, `s² = 1`. -/
theorem a13_products :
    mul a13 ![0, 1, 0, 0] ![0, 1, 0, 0] = ![1, 0, 1, 0] ∧
    mul a13 ![0, 1, 0, 0] ![0, 0, 1, 0] = ![0, 1, 0, 1] ∧
    mul a13 ![0, 1, 0, 0] ![0, 0, 0, 1] = ![0, 0, 1, 0] ∧
    mul a13 ![0, 0, 1, 0] ![0, 0, 1, 0] = ![1, 0, 1, 0] ∧
    mul a13 ![0, 0, 1, 0] ![0, 0, 0, 1] = ![0, 1, 0, 0] ∧
    mul a13 ![0, 0, 0, 1] ![0, 0, 0, 1] = ![1, 0, 0, 0] := by decide

/-- `Fib × Fib`: `X² = 1 + X`, `XY = Z`, `XZ = Y + Z`, `Y² = 1 + Y`, `YZ = X + Z`,
`Z² = 1 + X + Y + Z`. -/
theorem fibFib_products :
    mul fibFib ![0, 1, 0, 0] ![0, 1, 0, 0] = ![1, 1, 0, 0] ∧
    mul fibFib ![0, 1, 0, 0] ![0, 0, 1, 0] = ![0, 0, 0, 1] ∧
    mul fibFib ![0, 1, 0, 0] ![0, 0, 0, 1] = ![0, 0, 1, 1] ∧
    mul fibFib ![0, 0, 1, 0] ![0, 0, 1, 0] = ![1, 0, 1, 0] ∧
    mul fibFib ![0, 0, 1, 0] ![0, 0, 0, 1] = ![0, 1, 0, 1] ∧
    mul fibFib ![0, 0, 0, 1] ![0, 0, 0, 1] = ![1, 1, 1, 1] := by decide

/-! ### Invertible labels: the three tables of rank four differ -/

/-- At level 3 the label `s` of spin `3/2` is invertible: `s²` is the trivial label alone. -/
theorem a13_invertible_label : ∑ l, a13 3 3 l = 1 := by decide

/-- In `Fib × Fib` no label other than the trivial one is invertible: the square of each
has at least two summands. -/
theorem fibFib_no_invertible_label : ∀ i : Fin 4, i ≠ 0 → 2 ≤ ∑ l, fibFib i i l := by decide

/-- In `(A₁, 7)_{1/2}` no label other than the trivial one is invertible: the square of each
has at least two summands. -/
theorem a17Half_no_invertible_label : ∀ i : Fin 4, i ≠ 0 → 2 ≤ ∑ l, a17Half i i l := by decide

/-- In `(A₁, 5)_{1/2}` no label other than the trivial one is invertible: `α²` has two
summands and `β²` has three. -/
theorem a15Half_no_invertible_label :
    ∑ l, a15Half 1 1 l = 2 ∧ ∑ l, a15Half 2 2 l = 3 := by decide

/-- The rules of `(A₁, 5)_{1/2}` are not a relabelling of the Ising rules, the truncated
Clebsch–Gordan rule of level 2 on the spins `0, 1/2, 1`, in which the label of spin `1` is
invertible. -/
theorem a15Half_ne_ising_relabelled :
    ¬ ∃ e : Fin 3 → Fin 3, ∀ i j l, su2Level 2 (e i) (e j) (e l) = a15Half i j l := by decide

/-- The rules of `(A₁, 5)_{1/2}` are not a relabelling of the rules of the group `ℤ/3`, in
which the product of two labels is a single label. -/
theorem a15Half_ne_group_relabelled :
    ¬ ∃ e : Fin 3 → Fin 3,
      ∀ i j l, (if e i + e j = e l then 1 else 0) = a15Half i j l := by decide

/-- A table on four labels with unit `0` and no invertible label besides `0` is not a
relabelling of the rules of level 3. -/
theorem a13_ne_relabelled (N : Fin 4 → Fin 4 → Fin 4 → ℕ) (hunit : ∀ j, N 0 j j = 1)
    (hinv : ∀ i : Fin 4, i ≠ 0 → 2 ≤ ∑ l, N i i l) :
    ¬ ∃ e : Fin 4 → Fin 4, Function.Bijective e ∧ ∀ i j l, N (e i) (e j) (e l) = a13 i j l := by
  rintro ⟨e, he, h⟩
  have h3 : ∑ l, N (e 3) (e 3) l = 1 := by
    rw [← a13_invertible_label, ← Equiv.sum_comp (Equiv.ofBijective e he)]
    exact Finset.sum_congr rfl fun l _ => h 3 3 l
  have h0 : e 3 ≠ 0 := by
    intro h0
    have hself : N (e 3) (e 0) (e 0) = a13 3 0 0 := h 3 0 0
    have hone : a13 3 0 0 = 0 := by decide
    rw [hone, h0, hunit] at hself
    exact one_ne_zero hself
  have := hinv (e 3) h0
  omega

/-- The rules of level 3 and of `Fib × Fib` are not relabellings of each other. -/
theorem a13_ne_fibFib_relabelled :
    ¬ ∃ e : Fin 4 → Fin 4, Function.Bijective e ∧ ∀ i j l, fibFib (e i) (e j) (e l) = a13 i j l :=
  a13_ne_relabelled fibFib (by decide) fibFib_no_invertible_label

/-- The rules of level 3 and of `(A₁, 7)_{1/2}` are not relabellings of each other. -/
theorem a13_ne_a17Half_relabelled :
    ¬ ∃ e : Fin 4 → Fin 4, Function.Bijective e ∧
      ∀ i j l, a17Half (e i) (e j) (e l) = a13 i j l :=
  a13_ne_relabelled a17Half (by decide) a17Half_no_invertible_label

/-- The rules of `(A₁, 7)_{1/2}` and of `Fib × Fib` are not relabellings of each other: in
`Fib × Fib` every label occurs in its own square, whereas `α` does not occur in `α² = 1 + ω`. -/
theorem a17Half_ne_fibFib_relabelled :
    ¬ ∃ e : Fin 4 → Fin 4, ∀ i j l, fibFib (e i) (e j) (e l) = a17Half i j l := by
  rintro ⟨e, h⟩
  have h1 : fibFib (e 1) (e 1) (e 1) = a17Half 1 1 1 := h 1 1 1
  have hself : ∀ i : Fin 4, fibFib i i i = 1 := by decide
  have hzero : a17Half 1 1 1 = 0 := by decide
  rw [hself, hzero] at h1
  exact one_ne_zero h1

/-! ### Quantum dimensions -/

/-- Twice the cosine of `π / 7` is a root of `d³ - d² - 2d + 1`. -/
theorem two_cos_pi_div_seven :
    (2 * Real.cos (Real.pi / 7)) ^ 3 - (2 * Real.cos (Real.pi / 7)) ^ 2 -
      2 * (2 * Real.cos (Real.pi / 7)) + 1 = 0 := by
  set c := Real.cos (Real.pi / 7) with hc
  have h3 : Real.cos (3 * (Real.pi / 7)) = 4 * c ^ 3 - 3 * c := Real.cos_three_mul _
  have h4 : Real.cos (4 * (Real.pi / 7)) = 2 * (2 * c ^ 2 - 1) ^ 2 - 1 := by
    have : (4 : ℝ) * (Real.pi / 7) = 2 * (2 * (Real.pi / 7)) := by ring
    rw [this, Real.cos_two_mul, Real.cos_two_mul]
  have h34 : Real.cos (4 * (Real.pi / 7)) = -Real.cos (3 * (Real.pi / 7)) := by
    rw [← Real.cos_pi_sub]
    congr 1
    ring
  have hpos : 0 < c := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos]
  have hfac : (c + 1) * (8 * c ^ 3 - 4 * c ^ 2 - 4 * c + 1) = 0 := by
    rw [h3, h4] at h34
    linear_combination h34
  have hne : c + 1 ≠ 0 := by linarith
  have := (mul_eq_zero.mp hfac).resolve_left hne
  linear_combination this

/-- Twice the cosine of `π / 9` is a root of `d³ - 3d - 1`. -/
theorem two_cos_pi_div_nine :
    (2 * Real.cos (Real.pi / 9)) ^ 3 = 3 * (2 * Real.cos (Real.pi / 9)) + 1 := by
  have h3 : Real.cos (3 * (Real.pi / 9)) = 4 * Real.cos (Real.pi / 9) ^ 3 -
      3 * Real.cos (Real.pi / 9) := Real.cos_three_mul _
  have : (3 : ℝ) * (Real.pi / 9) = Real.pi / 3 := by ring
  rw [this, Real.cos_pi_div_three] at h3
  linear_combination (-2) * h3

/-- Fibonacci: the quantum dimensions `1, φ` of the source, `φ` the golden ratio, are
multiplicative: `∑_l N_{ij}^l d_l = d_i d_j`. -/
theorem fibonacci_dim (i j : Fin 2) :
    ∑ l, (fibonacci i j l : ℝ) * ![1, Real.goldenRatio] l =
      ![1, Real.goldenRatio] i * ![1, Real.goldenRatio] j := by
  have h := Real.goldenRatio_sq
  fin_cases i <;> fin_cases j <;> simp [fibonacci, Fin.sum_univ_two]
  linear_combination -h

/-- `(A₁, 5)_{1/2}`: the quantum dimensions `1, d, d² - 1` of the source, `d = 2 cos (π / 7)`,
are multiplicative. -/
theorem a15Half_dim (i j : Fin 3) :
    ∑ l, (a15Half i j l : ℝ) *
        ![1, 2 * Real.cos (Real.pi / 7), (2 * Real.cos (Real.pi / 7)) ^ 2 - 1] l =
      ![1, 2 * Real.cos (Real.pi / 7), (2 * Real.cos (Real.pi / 7)) ^ 2 - 1] i *
        ![1, 2 * Real.cos (Real.pi / 7), (2 * Real.cos (Real.pi / 7)) ^ 2 - 1] j := by
  have h := two_cos_pi_div_seven
  generalize 2 * Real.cos (Real.pi / 7) = d at h ⊢
  fin_cases i <;> fin_cases j <;> simp [a15Half, Fin.sum_univ_three] <;> grind

/-- `(A₁, 7)_{1/2}`: the quantum dimensions `1, d, d² - 1, d + 1` of the source,
`d = 2 cos (π / 9)`, are multiplicative. -/
theorem a17Half_dim (i j : Fin 4) :
    ∑ l, (a17Half i j l : ℝ) *
        ![1, 2 * Real.cos (Real.pi / 9), (2 * Real.cos (Real.pi / 9)) ^ 2 - 1,
          2 * Real.cos (Real.pi / 9) + 1] l =
      ![1, 2 * Real.cos (Real.pi / 9), (2 * Real.cos (Real.pi / 9)) ^ 2 - 1,
          2 * Real.cos (Real.pi / 9) + 1] i *
        ![1, 2 * Real.cos (Real.pi / 9), (2 * Real.cos (Real.pi / 9)) ^ 2 - 1,
          2 * Real.cos (Real.pi / 9) + 1] j := by
  have h := two_cos_pi_div_nine
  generalize 2 * Real.cos (Real.pi / 9) = d at h ⊢
  fin_cases i <;> fin_cases j <;> simp [a17Half, Fin.sum_univ_four] <;> grind

/-- Level 3: the quantum dimensions `1, φ, φ, 1` of the spins `0, 1/2, 1, 3/2` are
multiplicative. -/
theorem a13_dim (i j : Fin 4) :
    ∑ l, (a13 i j l : ℝ) * ![1, Real.goldenRatio, Real.goldenRatio, 1] l =
      ![1, Real.goldenRatio, Real.goldenRatio, 1] i *
        ![1, Real.goldenRatio, Real.goldenRatio, 1] j := by
  have h := Real.goldenRatio_sq
  fin_cases i <;> fin_cases j <;> simp [a13, Fin.sum_univ_four] <;> grind

/-- `Fib × Fib`: the quantum dimensions `1, φ, φ, φ²` are multiplicative. -/
theorem fibFib_dim (i j : Fin 4) :
    ∑ l, (fibFib i j l : ℝ) *
        ![1, Real.goldenRatio, Real.goldenRatio, Real.goldenRatio ^ 2] l =
      ![1, Real.goldenRatio, Real.goldenRatio, Real.goldenRatio ^ 2] i *
        ![1, Real.goldenRatio, Real.goldenRatio, Real.goldenRatio ^ 2] j := by
  have h := Real.goldenRatio_sq
  fin_cases i <;> fin_cases j <;> simp [fibFib, Fin.sum_univ_four] <;> grind

/-! ### Frobenius reciprocity -/

/-- Frobenius reciprocity for self-dual labels: in each table the multiplicity of the label `l`
in the product of `i` and `j` is the multiplicity of `j` in the product of `i` and `l`. -/
theorem frobenius_reciprocity :
    (∀ i j l : Fin 2, fibonacci i j l = fibonacci i l j) ∧
    (∀ i j l : Fin 3, a15Half i j l = a15Half i l j) ∧
    (∀ i j l : Fin 4, a17Half i j l = a17Half i l j) ∧
    (∀ i j l : Fin 4, a13 i j l = a13 i l j) ∧
    (∀ i j l : Fin 4, fibFib i j l = fibFib i l j) := by decide

/-! ### A category with the Fibonacci rules -/

/-- The Fibonacci table is the table of fusion rules of a fusion category: in the Fibonacci
category over the complex numbers, a fusion category, the unit object and the object `τ`, with
the labels `0` and `1`, are the simple objects up to isomorphism, and the multiplicity of the
label `l` in the product of `i` and `j` is `fibonacci i j l`. -/
theorem fibonacci_realised :
    ∃ _ : TensorCat.IsFusion ℂ (FSymbol.Fibonacci.Fib FSymbol.Fibonacci.complexDatum),
      TensorCat.HasFusionRules ℂ fibonacci
        (FSymbol.Fibonacci.Fib.obj FSymbol.Fibonacci.complexDatum) := by
  refine ⟨FSymbol.Fibonacci.Fib.isFusion _, ?_⟩
  have h := (FSymbol.Fibonacci.Fib.realization FSymbol.Fibonacci.complexDatum).hasFusionRules
    (CategoryTheory.Iso.refl _)
    (FSymbol.Fibonacci.Fib.realization_generates FSymbol.Fibonacci.complexDatum)
  have e : fibonacci = fun s t u : Fin 2 => if FSymbol.Fibonacci.fusion s t u then 1 else 0 := by
    funext s t u
    revert s t u
    decide
  rw [e]
  exact h

/-- The table `fibonacci` is the table of fusion rules of a unitary modular category: there are
a fusion category over `ℂ` with a braiding and a dagger for which it is a unitary modular
category, and two objects of it that realise the table. -/
theorem exists_unitaryModular_fibonacci :
    ∃ (C : Type 1) (_ : CategoryTheory.Category.{0} C) (_ : CategoryTheory.Preadditive C)
      (_ : CategoryTheory.Linear ℂ C) (_ : CategoryTheory.MonoidalCategory C)
      (_ : CategoryTheory.BraidedCategory C) (_ : TensorCat.IsFusion ℂ C)
      (_ : TensorCat.DaggerCategory C) (_ : TensorCat.IsUnitaryModular C) (L : Fin 2 → C),
      TensorCat.HasFusionRules ℂ fibonacci L :=
  ⟨FSymbol.Fibonacci.Fib FSymbol.Fibonacci.complexDatum, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, fibonacci_realised.choose, inferInstance,
    FSymbol.Fibonacci.Fib.isUnitaryModular,
    FSymbol.Fibonacci.Fib.obj FSymbol.Fibonacci.complexDatum, fibonacci_realised.choose_spec⟩

end FusionRulesSanity
