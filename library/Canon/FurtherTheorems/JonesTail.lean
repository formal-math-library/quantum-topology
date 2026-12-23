/-
First coefficients of series in `q`, and the tail of the coloured Jones polynomials of a link.
-/
import Canon.ColoredJones.Tail.Normalisation
import Canon.Diagram.Presents
import Canon.LinkPoly.ColoredJonesRatio
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.HahnSeries.Summable

/-!
# The tail of the coloured Jones polynomials

Two series in `q` agree in their first `n` coefficients up to sign when they do so after each is
divided by its lowest power of `q`.  A power series that agrees in this way with the coloured Jones
polynomial `J_{L,N}(q)` of a link `L` in the first `N` coefficients, for every `N`, is the tail of
these polynomials.

Series in `q` are Hahn series with rational exponents, since `J_{L,N}(q)` has half-integral powers
of `q` when `L` has an even number of components.

## Main definitions

* `FurtherTheorems.JonesTail.FirstCoeffsAgree n P Q`: the relation `P ≐_n Q`.
* `FurtherTheorems.JonesTail.coloredJonesSeries D o N`: the normalised coloured Jones polynomial
  `J_{L,N}(q)`, with the value `1` on the unknot, as a series in `q`.
* `FurtherTheorems.JonesTail.IsTail L T`: the power series `T` is the tail of the coloured Jones
  polynomials of the link `L`.
-/

open scoped Manifold

noncomputable section

namespace FurtherTheorems.JonesTail

/-- The power series `P'` in `q` has a positive constant term and is `± q ^ s` times the series `P`,
for some exponent `s`. -/
def IsNormalForm (P : HahnSeries ℚ ℚ) (P' : PowerSeries ℚ) : Prop :=
  0 < PowerSeries.constantCoeff P' ∧
    ∃ (ε : ℤˣ) (s : ℚ),
      HahnSeries.ofPowerSeries ℚ ℚ P' = HahnSeries.single s ((ε : ℤ) : ℚ) * P

/-- The relation `P ≐_n Q` of two series in `q`: after multiplication by `± q ^ s` and `± q ^ t`,
for some exponents `s` and `t`, they are power series `P'` and `Q'` with positive constant terms,
and these agree modulo `q ^ n`.  In other words, the first `n` coefficients of `P` and `Q`, counted
from the lowest one, agree up to sign.

See more: armond-head-tail-conjecture p.1
Convention: the source has Laurent series, and applies the relation also to Laurent polynomials in `q ^ (1 / 2)`; here exponents and coefficients are rational numbers, and so are `s` and `t`. -/
def FirstCoeffsAgree (n : ℕ) (P Q : HahnSeries ℚ ℚ) : Prop :=
  ∃ P' Q' : PowerSeries ℚ, IsNormalForm P P' ∧ IsNormalForm Q Q' ∧
    ∀ i < n, PowerSeries.coeff i P' = PowerSeries.coeff i Q'

/-- The normalised coloured Jones polynomial `J_{L,N}(q)` of a link `L`, given by an oriented
diagram `D`, as a series in powers of `q`.  For `n = N - 1` it is the bracket `⟨Dⁿ⟩` of the diagram
with the `n`-th Jones–Wenzl idempotent on every component, times
`((-1) ^ n * A ^ (n ^ 2 + 2 * n)) ^ (-w)` for the writhe `w`, divided by the bracket `Δ_n` of the
round circle with the idempotent and taken at `A = q ^ (-1 / 4)`.  The unknot has the value `1`.
For `N = 2` it is the Jones polynomial, with `q + q ^ 3 - q ^ 4` for the right-handed trefoil and
`-q ^ (1 / 2) - q ^ (5 / 2)` for the Hopf link with linking number `1`.

See more: armond-head-tail-conjecture p.7
See more: armond-head-tail-conjecture p.1
Convention: the colour `N` is the dimension, as in the source, whose free factor `± A ^ s` is that of the framing `0`, by the writhe; the value is `1` for `N = 0`, outside the source's range. -/
def coloredJonesSeries (D : Diagram.PD) (o : D.Orientation) (N : ℕ) : HahnSeries ℚ ℚ :=
  (((-1) ^ (N - 1) * RatFunc.X ^ (N ^ 2 - 1)) ^ (-D.writhe o) *
    LinkPoly.toRatFunc (LinkPoly.decoratedBracket D (N - 1)) /
      LinkPoly.toRatFunc (LinkPoly.decoratedBracket LinkPoly.roundCircle (N - 1))).eval
    HahnSeries.C (HahnSeries.single (-(1 / 4)) 1)

/-- The power series `T` is the tail of the sequence `J` of series in `q`: `T ≐_N J N` for all
`N ≥ 1`. -/
def IsTailOfSequence (J : ℕ → HahnSeries ℚ ℚ) (T : PowerSeries ℚ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → FirstCoeffsAgree N (HahnSeries.ofPowerSeries ℚ ℚ T) (J N)

/-- The power series `T` in `q` is the **tail** of the coloured Jones polynomials of the link `L`:
`T ≐_N J_{L,N}` for all `N`, so `T` has the first `N` coefficients of `J_{L,N}`, up to sign.

See more: armond-head-tail-conjecture p.2
Convention: a link in `ℝ³` stands for a link in the 3-sphere; `J_{L,N}` is computed from diagrams of `L`, and `T` is to be the tail on each of them; the colours are `N ≥ 1`; the tail is unique up to sign and a power of `q`. -/
def IsTail {k : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (T : PowerSeries ℚ) : Prop :=
  ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o L →
    IsTailOfSequence (coloredJonesSeries D o) T

end FurtherTheorems.JonesTail

end
