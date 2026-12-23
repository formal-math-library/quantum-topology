import Canon.Data.ZMod.Elementary
import Canon.Probability.Finite.Expectation
import Canon.Probability.Finite.RandomVariable
import Mathlib.Analysis.RCLike.Inner
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Finset
open scoped BigOperators ENNReal

noncomputable section

variable {G : Type*}

/-- The normalised `L^q` norm `‖f‖_{L^q} = E(|f|^q)^{1/q}` of a real function on a finite set, for
`q ∈ [1, ∞)`, with `‖f‖_{L^∞} = sup_x |f(x)|`. The average is over the uniform probability on
`G`, so `‖1_Ω‖_{L^q} = (|Ω|/|G|)^{1/q}`. The source's range is `1 ≤ q ≤ ∞`. For `q ∈ [1, ∞)`
the formula also defines a value for `q ∈ (0, 1)`. At `q = 0` the value is `1` for non-empty `G`
(Mathlib's `eLpNorm` uses `0` there). The `L^2` inner product is Mathlib's `⟪f, g⟫ₙ_[ℝ]`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, Definition 4.1.
Catalogue: nt-def-l-q-norm. -/
def cLpNorm [Fintype G] (q : ℝ≥0∞) (f : G → ℝ) : ℝ :=
  if q = ∞ then ⨆ x, |f x| else (𝔼 x, |f x| ^ q.toReal) ^ q.toReal⁻¹

section Gowers

variable [AddCommGroup G]

/-- The cube of dimension `d` with base point `x ∈ G` and directions `h ∈ G^d`: the configuration
`ω ↦ x + ω · h` indexed by `ω ∈ {0,1}^d`, where `ω · h = ω_1 h_1 + ⋯ + ω_d h_d`. Its vertex at
`ω = 0` is `x`. The cube is the indexed family, so a degenerate cube repeats vertices.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, Definition 5.1,
unnumbered.
Catalogue: nt-def-combinatorial-cube-gowers-cube. -/
def gowersCube {d : ℕ} (x : G) (h : Fin d → G) (ω : Fin d → Fin 2) : G :=
  x + ∑ j, (ω j : ℕ) • h j

variable [Fintype G]

/-- The `d`-dimensional Gowers inner product `⟨(f_ω)_{ω ∈ {0,1}^d}⟩_{U^d}` of a `{0,1}^d`-indexed
family of real functions on `G`: the average over `x ∈ G` and `h ∈ G^d` of the product over all
vertices `ω ∈ {0,1}^d` of `f_ω(x + ω · h)`. At `d = 0` it is `E(f_0)`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, Definition 5.1.
Catalogue: nt-def-gowers-inner-product. -/
def gowersInner (d : ℕ) (f : (Fin d → Fin 2) → G → ℝ) : ℝ :=
  𝔼 x, 𝔼 (h : Fin d → G), ∏ ω, f ω (gowersCube x h ω)

/-- The Gowers uniformity norm `‖f‖_{U^d}`: the `2^d`-th root of the Gowers inner product
`⟨(f)_{ω ∈ {0,1}^d}⟩_{U^d}`, that is of the average over `x ∈ G` and `h ∈ G^d` of
`∏_ω f(x + ω · h)`. For `d ≥ 1` that average is non-negative (the positivity lemma), so the root
is the real one. `‖f‖_{U^1} = |E(f)|`, which is not a norm. The source's range is `d ≥ 1`; at
`d = 0` the value is `E(f)`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §5, unnumbered
(5.4).
Catalogue: nt-def-gowers-uniformity-norm. -/
def gowersNorm (d : ℕ) (f : G → ℝ) : ℝ :=
  gowersInner d (fun _ => f) ^ ((2 ^ d : ℕ) : ℝ)⁻¹

/-- The function `f` is Gowers uniform at level `ε` in dimension `d`: `‖f‖_{U^d} ≤ ε`. The source
uses "Gowers uniform" loosely, for a function whose Gowers norm is small. The dimension `d` and
the bound `ε` are the two parameters of "small". This is a pseudorandomness property, not
boundedness: the uniformly bounded function `±1` of mean zero on `ℤ/2ℤ` is uniform at level `0`
in `U^1`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §2, unnumbered
(prose).
Catalogue: nt-def-gowers-uniform-function. -/
def IsGowersUniform (d : ℕ) (ε : ℝ) (f : G → ℝ) : Prop :=
  gowersNorm d f ≤ ε

/-- The dual function `DF` of `F` in dimension `d = k − 1`:
`DF(x) = E(∏_{ω ∈ {0,1}^d, ω ≠ 0} F(x + ω · h) | h ∈ G^d)`, the average over the cubes based at
`x` of the product of `F` over every vertex except the base point. So `⟨F, DF⟩` is the diagonal
Gowers inner product of `F`. At `d = 0` the product is empty and `DF = 1`; at `d = 1`,
`DF = E(F)`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §6, unnumbered
(6.3).
Catalogue: nt-def-dual-function-gowers-dual-function. -/
def gowersDualFunction (d : ℕ) (F : G → ℝ) (x : G) : ℝ :=
  𝔼 (h : Fin d → G), ∏ ω ∈ univ.erase 0, F (gowersCube x h ω)

/-- The dual Gowers norm `‖g‖_{(U^d)^*}`: the supremum of `|⟨f, g⟩|` over all `f` with
`‖f‖_{U^d} ≤ 1`, where `⟨f, g⟩ = E(fg)` is the normalised inner product `⟪f, g⟫ₙ_[ℝ]`. The source
has `d = k − 1 ≥ 2`, where the unit ball is bounded and the supremum is finite. For `d ≤ 1` the
ball can be unbounded, and then `sSup` returns the junk value `0`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §6, unnumbered
(6.1).
Catalogue: nt-def-gowers-dual-norm. -/
def gowersDualNorm (d : ℕ) (g : G → ℝ) : ℝ :=
  sSup ((fun f : G → ℝ => |⟪f, g⟫ₙ_[ℝ]|) '' {f | gowersNorm d f ≤ 1})

end Gowers
