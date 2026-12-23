import Canon.Combinatorics.Additive.GowersNorm.Basic
import Canon.Analysis.Asymptotics.Elementary

open Finset Filter Asymptotics
open scoped BigOperators ENNReal

noncomputable section

/-- A *measure* on `ℤ_N` (Green–Tao): a family `ν_N : ℤ_N → ℝ⁺` of non-negative functions with
`E(ν_N) = 1 + o(1)` as `N → ∞` along `l`. The source notes that ⸢normalised probability density⸣
would be more accurate. The mean is `1` only asymptotically: `1 + 1/N` is a measure. A measure
may concentrate on a small set, for example `N · 1_{0}`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §2, unnumbered
(equation 2.4).
Catalogue: nt-def-measure-on-z-n. -/
def IsZModMeasure (l : Filter ℕ+) (ν : ∀ N : ℕ+, ZMod N → ℝ) : Prop :=
  (∀ N x, 0 ≤ ν N x) ∧ (fun N : ℕ+ => 𝔼 x, ν N x - 1) =o[l] (fun _ => (1 : ℝ))

/-- The `(m₀, t₀, L₀)`-*linear forms condition* on a family `ν_N : ℤ_N → ℝ`. Take `m ≤ m₀`,
`t ≤ t₀`, rationals `L_{ij}` (`i < m`, `j < t`) with numerator and denominator at most `L₀` in
absolute value, such that every row `(L_{ij})_j` is non-zero and no row is a rational multiple
of another, and `b ∈ ℤ_N^m`. Put `ψ_i(x) = Σ_j L_{ij} x_j + b_i`, with `L_{ij}` read in `ℤ_N`.
Then `E(ν(ψ_1(x)) ⋯ ν(ψ_m(x)) | x ∈ ℤ_N^t) = 1 + o(1)` along `l`, uniformly in all these choices.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, Definition 3.1.
Catalogue: nt-def-linear-forms-condition. -/
def LinearFormsCondition (l : Filter ℕ+) (m₀ t₀ L₀ : ℕ) (ν : ∀ N : ℕ+, ZMod N → ℝ) : Prop :=
  ∃ e : ℕ+ → ℝ, e =o[l] (fun _ => (1 : ℝ)) ∧
    ∀ (N : ℕ+) (m t : ℕ), m ≤ m₀ → t ≤ t₀ → ∀ L : Fin m → Fin t → ℚ,
      (∀ i j, |(L i j).num| ≤ (L₀ : ℤ) ∧ (L i j).den ≤ L₀) → (∀ i, L i ≠ 0) →
      (∀ i i', i ≠ i' → ∀ c : ℚ, L i ≠ c • L i') → ∀ b : Fin m → ZMod N,
      |𝔼 x : Fin t → ZMod N,
          ∏ i, ν N (∑ j, ((L i j).num * ((L i j).den : ZMod N)⁻¹) * x j + b i) - 1| ≤ e N

/-- The `m₀`-*correlation condition* on a family `ν_N : ℤ_N → ℝ`: for every `1 < m ≤ m₀` there is
a weight family `τ = τ_m`, `τ_N : ℤ_N → ℝ⁺`, with moment bounds `E(τ_N^q) = O_{m,q}(1)` for every
real `q ≥ 1`, such that eventually along `l`, for all (not necessarily distinct)
`h_1, …, h_m ∈ ℤ_N`, `E(ν(x + h_1) ⋯ ν(x + h_m) | x ∈ ℤ_N) ≤ Σ_{i<j} τ(h_i − h_j)`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, Definition 3.2.
Catalogue: nt-def-correlation-condition. -/
def CorrelationCondition (l : Filter ℕ+) (m₀ : ℕ) (ν : ∀ N : ℕ+, ZMod N → ℝ) : Prop :=
  ∀ m, 1 < m → m ≤ m₀ → ∃ τ : ∀ N : ℕ+, ZMod N → ℝ, (∀ N x, 0 ≤ τ N x) ∧
    (∀ q : ℝ, 1 ≤ q → (fun N : ℕ+ => 𝔼 x, τ N x ^ q) =O[l] (fun _ => (1 : ℝ))) ∧
    ∀ᶠ (N : ℕ+) in l, ∀ h : Fin m → ZMod N,
      𝔼 x, ∏ i, ν N (x + h i) ≤
        ∑ ij ∈ univ.filter (fun ij : Fin m × Fin m => ij.1 < ij.2), τ N (h ij.1 - h ij.2)

/-- A `k`-*pseudorandom measure*: a measure on `ℤ_N` satisfying the linear forms condition with
parameters `(k · 2^{k−1}, 3k − 4, k)` and the correlation condition of order `2^{k−1}`. The
subtraction is in `ℕ`, so for `k = 1` both conditions are vacuous and every measure is
`1`-pseudorandom. The source has `k ≥ 3`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, Definition 3.3.
Catalogue: nt-def-k-pseudorandom-measure. -/
def IsPseudorandomMeasure (l : Filter ℕ+) (k : ℕ) (ν : ∀ N : ℕ+, ZMod N → ℝ) : Prop :=
  IsZModMeasure l ν ∧ LinearFormsCondition l (k * 2 ^ (k - 1)) (3 * k - 4) k ν ∧
    CorrelationCondition l (2 ^ (k - 1)) ν

/-- A *Gowers anti-uniform* family `g_N : ℤ_N → ℝ` in dimension `d = k − 1`: both its dual norm
`‖g_N‖_{(U^d)^*}` and its sup norm `‖g_N‖_{L^∞}` are `O(1)` as `N → ∞` along `l`. The source has
`d ≥ 2`. For `d ≤ 1` the dual norm can take its junk value `0`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §6, unnumbered.
Catalogue: nt-def-gowers-anti-uniform-function-2. -/
def IsGowersAntiUniform (l : Filter ℕ+) (d : ℕ) (g : ∀ N : ℕ+, ZMod N → ℝ) : Prop :=
  (fun N : ℕ+ => gowersDualNorm d (g N)) =O[l] (fun _ => (1 : ℝ)) ∧
    (fun N : ℕ+ => cLpNorm ∞ (g N)) =O[l] (fun _ => (1 : ℝ))

/-- A *basic Gowers anti-uniform function* relative to the weight `ν` in dimension `d = k − 1`: a
function `g = DF` on `G`, where `F` is pointwise bounded in absolute value by `ν + 1`
(`|F x| ≤ ν x + 1` for all `x`) and `D` is the dual function of `U^d`. The source takes
`G = ℤ_N` and `ν` a `k`-pseudorandom measure. Its Lemma 6.1 then puts the values in
`[−2^{2^d − 1}, 2^{2^d − 1}]` for large `N`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §6, unnumbered
(p. 22, prose, just after (6.6)).
Catalogue: nt-def-gowers-anti-uniform-function. -/
def IsBasicGowersAntiUniform {G : Type*} [AddCommGroup G] [Fintype G] (d : ℕ) (ν g : G → ℝ) :
    Prop :=
  ∃ F : G → ℝ, (∀ x, |F x| ≤ ν x + 1) ∧ gowersDualFunction d F = g
