import Canon.AlgebraicGeometry.Adic.ContinuousValuation
import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Evaluation

noncomputable section

namespace Padic

universe u

variable (p : ℕ) [Fact p.Prime]

section Points

variable (R : Type u) [CommRing R] [TopologicalSpace R]

/-- The points `D(R⁺[1/p], R⁺) = R°°` of the open unit disc `D_ℚp = {x : |x| < 1}`: the
topologically nilpotent elements of `R = R⁺`. This is the open disc, not the closed one (that
would be all of `R⁺`). It sits in `𝔾_m` by `x ↦ 1 + x`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, §1.2, prose.
Catalogue: nt-con-the-open-unit-disc-d-qp-as-a-zp-module. -/
def openUnitDisc : Set R := {x | IsTopologicallyNilpotent x}

/-- The group law of `D_ℚp` as a subgroup of `𝔾_m` through `x ↦ 1 + x`:
`(1 + x)(1 + y) - 1 = x + y + xy`, the law of `FormalGroup.𝔾ₘ`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, §1.2, prose.
Catalogue: nt-con-the-open-unit-disc-d-qp-as-a-zp-module. -/
def openUnitDisc.add (x y : R) : R := x + y + x * y

/-- The perfectoid disc `D̃_ℚp = lim_{x ↦ (1 + x)^p - 1} D_ℚp`, by its points: sequences
`(x_n)_{n ≥ 0}` of points of `D_ℚp` with `(1 + x_{n+1})^p - 1 = x_n`. `x_0` is arbitrary, and
`0` is a point.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, §1.2, prose.
Catalogue: nt-con-the-perfectoid-disc-d-qp-and-its-punctured-version. -/
def perfectoidOpenDisc : Set (ℕ → R) :=
  {x | (∀ n, x n ∈ openUnitDisc R) ∧ ∀ n, (1 + x (n + 1)) ^ p - 1 = x n}

/-- The punctured perfectoid disc `D̃*_ℚp = D̃_ℚp ∖ {0}`, by its points: the points of `D̃_ℚp`
some coordinate `x_n` of which is invertible in `R⁺[1/p]`, i.e. divides a power of `p` in `R⁺`.
Away from `0` at every point of `Spa` means this, because the loci `{x_n ≠ 0}` increase.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, §1.2, prose.
Catalogue: nt-con-the-perfectoid-disc-d-qp-and-its-punctured-version. -/
def perfectoidPuncturedDisc : Set (ℕ → R) :=
  {x | x ∈ perfectoidOpenDisc p R ∧ ∃ n m : ℕ, x n ∣ (p : R) ^ m}

end Points

/-- `p^k a ∈ ℤ_p` for `a ∈ ℚ_p` and `k = max(0, -v_p(a))`, the least `k` that works. Used to write
the action of `a` on `D̃` as `p^{-k}` (the shift by `k`) followed by `p^k a ∈ ℤ_p`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, §1.2, prose.
Catalogue: nt-con-the-perfectoid-disc-d-qp-and-its-punctured-version. -/
def scaleToInt (a : ℚ_[p]) : ℤ_[p] :=
  ⟨(p : ℚ_[p]) ^ (-Padic.valuation a).toNat * a, by
    rcases eq_or_ne a 0 with rfl | ha
    · simp only [Padic.valuation_zero, neg_zero, Int.toNat_zero, pow_zero, mul_zero, norm_zero,
        zero_le_one]
    · rw [Padic.norm_le_one_iff_val_nonneg,
        Padic.valuation_mul (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) ha,
        Padic.valuation_pow, Padic.valuation_p]
      omega⟩

section Action

variable (R : Type u) [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
  [IsLinearTopology R R] [CompleteSpace R] [T2Space R] [Algebra ℤ_[p] R]

/-- The `ℤ_p`-module structure on `D_ℚp`: `a · x = (1 + x)^a - 1 = ∑_{k ≥ 1} C(a, k) x^k`.
This is Mathlib's `PowerSeries.binomialSeries` for `(1 + X)^a` evaluated at `x` (the sum of the
series, since `x` is topologically nilpotent), minus `1`. So `p · x = (1 + x)^p - 1`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, §1.2, prose.
Catalogue: nt-con-the-open-unit-disc-d-qp-as-a-zp-module. -/
def openUnitDisc.smul (a : ℤ_[p]) (x : R) : R :=
  PowerSeries.eval₂ (RingHom.id R) x (PowerSeries.binomialSeries R a) - 1

/-- The `ℚ_p`-vector space structure on `D̃_ℚp`:
`(a · x)_n = (p^k a) · x_{n+k}` with `k = max(0, -v_p(a))`. Thus `a ∈ ℤ_p` acts coordinatewise
through `D_ℚp`, and `p⁻¹` is the shift `(x_n) ↦ (x_{n+1})`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, §1.2, prose.
Catalogue: nt-con-the-perfectoid-disc-d-qp-and-its-punctured-version. -/
def perfectoidOpenDisc.smul (a : ℚ_[p]) (x : ℕ → R) : ℕ → R :=
  fun n => openUnitDisc.smul p R (scaleToInt p a) (x (n + (-Padic.valuation a).toNat))

/-- Two points of `D̃*_ℚp` are in the same orbit of the profinite group `ℤ_p^×`: `y = u · x` for a
section `u` of `\underline{ℤ_p^×}` over `Spa(R⁺[1/p], R⁺)`, a continuous
`u : |Spa(R⁺[1/p], R⁺)| → ℤ_p^×`. Here `|Spa(R⁺[1/p], R⁺)|` is the locus `{|p| ≠ 0}` of
`Spa(R⁺, R⁺)`: the `v ∈ Cont(R)` with `|a(v)| ≤ 1` for all `a ∈ R` and `|p(v)| ≠ 0`, with the
subspace topology. `y = u · x` is read at each point `v`: `y_n - u(v) · x_n` vanishes at `v`. On
a uniform (e.g. perfectoid) test object a section is determined by its values on `Spa`, so this is
`y = u · x`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Definition 1.2.1.
Catalogue: nt-def-spa-qp-spa-qp. -/
def SpaQpProdSpaQp.Rel (x y : ℕ → R) : Prop :=
  ∃ u : C({v : AlgebraicGeometry.Cont R // (∀ a, v.1.vle a 1) ∧ ¬ v.1.vle (p : R) 0}, ℤ_[p]ˣ),
    ∀ (v : {v : AlgebraicGeometry.Cont R // (∀ a, v.1.vle a 1) ∧ ¬ v.1.vle (p : R) 0}) n,
      v.1.1.vle (y n - perfectoidOpenDisc.smul p R ((u v : ℤ_[p]) : ℚ_[p]) x n) 0

/-- `Spa ℚ_p × Spa ℚ_p`, the formal quotient `D̃*_ℚp / ℤ_p^×`, by its points. These are the points
of `D̃*_ℚp` modulo the orbit relation of `ℤ_p^×` as a profinite group (continuous `ℤ_p^×`-valued
functions on `Spa(R⁺[1/p], R⁺)` act): the presheaf quotient, before sheafification. It is not an
adic space.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Definition 1.2.1.
Catalogue: nt-def-spa-qp-spa-qp. -/
def SpaQpProdSpaQp : Type u :=
  Quot fun x y : perfectoidPuncturedDisc p R => SpaQpProdSpaQp.Rel p R x.1 y.1

/-- Two points of `D̃*_ℚp` are in the same `ℚ_p^×`-orbit: `y = a · x` for a section `a` of
`\underline{ℚ_p^×}` over `Spa(R⁺[1/p], R⁺)`, a continuous `a : |Spa(R⁺[1/p], R⁺)| → ℚ_p^×`
(locally `p^k u` with `u` a continuous `ℤ_p^×`-valued function). This is the orbit relation of
`ℤ_p^×` together with `ϕ^ℤ`, `ϕ` being the action of `p`. As for `SpaQpProdSpaQp.Rel`,
`|Spa(R⁺[1/p], R⁺)|` is the locus `{|p| ≠ 0}` of `Spa(R⁺, R⁺)` in `Cont(R)`, and `y = a · x` is read
at each of its points.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, §1.2, prose.
Catalogue: nt-def-the-space-x-d-qp-qp-and-its-fundamental-group-1-x. -/
def SpaQpProdSpaQpModPhi.Rel (x y : ℕ → R) : Prop :=
  ∃ a : C({v : AlgebraicGeometry.Cont R // (∀ a, v.1.vle a 1) ∧ ¬ v.1.vle (p : R) 0}, ℚ_[p]ˣ),
    ∀ (v : {v : AlgebraicGeometry.Cont R // (∀ a, v.1.vle a 1) ∧ ¬ v.1.vle (p : R) 0}) n,
      v.1.1.vle (y n - perfectoidOpenDisc.smul p R (a v : ℚ_[p]) x n) 0

/-- `X = (D̃*_ℚp / ℤ_p^×) / ϕ^ℤ = D̃*_ℚp / ℚ_p^×`, the formal quotient, by its points. These are
the points of `D̃*_ℚp` modulo the orbit relation of `ℚ_p^×` as a locally profinite group, before
sheafification.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, §1.2, prose.
Catalogue: nt-def-the-space-x-d-qp-qp-and-its-fundamental-group-1-x. -/
def SpaQpProdSpaQpModPhi : Type u :=
  Quot fun x y : perfectoidPuncturedDisc p R => SpaQpProdSpaQpModPhi.Rel p R x.1 y.1

end Action

end Padic
