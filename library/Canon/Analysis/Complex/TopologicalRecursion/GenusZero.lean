/-
The topological recursion on a spectral curve of genus zero.
-/
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Sort

/-!
# Topological recursion in genus zero

A spectral curve of genus zero is given here in an affine coordinate `s` of the projective line
by the differentials `dx s`, `dy s` of its two functions, the finite set `R` of its ramification
points and, near each of them, the involution exchanging the two sheets of `x`.  The bidifferential
is `ds dt / (s - t)²`.  Differentials in several points are written as functions, the factors
`ds` being left out.

## Main definitions

* `TopologicalRecursion.HasResidue f a v`: `v` is the residue of `f` at `a`.
* `TopologicalRecursion.IsDeckInvolution dx a σ`: `σ` exchanges the sheets of `x` near the
  simple zero `a` of `dx`.
* `TopologicalRecursion.IsGenusZeroInvariants dx dy R σ ω`: the `ω g n` are the invariants of
  Eynard and Orantin of the curve.
-/

noncomputable section

namespace TopologicalRecursion

open Filter Real
open scoped Topology

/-- The number `v` is the residue of `f` at `a`: the limit of `(2πi)⁻¹` times the integral of `f`
over the circle of radius `r` about `a` as `r` tends to `0` from above.  At an isolated singularity
it is `(2πi)⁻¹` times the integral over any small circle:
`TopologicalRecursion.hasResidue_iff_circleIntegral`.  For a function meromorphic at `a` it is the
coefficient of `(z - a)⁻¹` in the Laurent series, and nothing else:
`TopologicalRecursion.hasResidue_iff_laurentCoefficient`.

See more: standard textbooks
Convention: for a function meromorphic at `a` this is the coefficient of `(z - a)⁻¹`; for other functions it is only this limit. -/
def HasResidue (f : ℂ → ℂ) (a v : ℂ) : Prop :=
  Tendsto (fun r : ℝ => (2 * π * Complex.I)⁻¹ * circleIntegral f a r) (𝓝[>] 0) (𝓝 v)

/-- The map `σ` is the conjugation of the two sheets of `x` near its quadratic ramification point
`a`, a simple zero of `dx`: a holomorphic germ fixing `a`, of derivative `-1` there, under which
`x` is unchanged, that is, the differential `dx` pulls back to itself.  Equivalently, it takes every
point `z ≠ a` near `a` to the other point near `a` at which `x` has the value `x z`:
`FurtherNotions.Recursion.isDeckInvolution_deriv_iff`, and
`FurtherNotions.Recursion.isDeckInvolution_logDeriv_iff` where `dx` is the differential of a logarithm.
There is exactly one such germ: `TopologicalRecursion.exists_isDeckInvolution`,
`TopologicalRecursion.IsDeckInvolution.eventually_eq`.

See more: bem-torus-knots-mirror p.13
Convention: only the germ of `σ` at `a` matters, and `x` enters through `dx` alone, as it may be a logarithm; `a` is a finite point of the coordinate at which `dx` is analytic. -/
def IsDeckInvolution (dx : ℂ → ℂ) (a : ℂ) (σ : ℂ → ℂ) : Prop :=
  σ a = a ∧ AnalyticAt ℂ σ a ∧ deriv σ a = -1 ∧ (∀ᶠ z in 𝓝 a, dx (σ z) * deriv σ z = dx z) ∧
    AnalyticAt ℂ dx a ∧ dx a = 0 ∧ deriv dx a ≠ 0

/-- The difference `y z - y w` as the integral of `dy` along the segment from `w` to `z`. -/
def valueDiff (dy : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (z - w) * ∫ t in (0 : ℝ)..1, dy (w + (t : ℂ) * (z - w))

/-- The recursion kernel: half the integral of `du / (p - u)²` from `z` to its conjugate `w`,
divided by `(y z - y w) dx z`. -/
def kernel (dx dy : ℂ → ℂ) (p z w : ℂ) : ℂ :=
  (1 / (p - w) - 1 / (p - z)) / (2 * (valueDiff dy z w * dx z))

/-- The sub-tuple of `p` at the indices in `J`, in increasing order. -/
def subTuple {n : ℕ} (p : Fin n → ℂ) (J : Finset (Fin n)) : Fin J.card → ℂ :=
  p ∘ J.orderEmbOfFin rfl

open Classical in
/-- The bracket of the recursion: `ω g-1` at both conjugate points and all splittings of genus
and arguments between them, the two splittings that contain `ω 0 1` being left out. -/
def bracket (ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ) (g : ℕ) {n : ℕ} (p : Fin n → ℂ) (z w : ℂ) : ℂ :=
  (if g = 0 then 0 else ω (g - 1) (n + 2) (Fin.cons z (Fin.cons w p))) +
    ∑ m ∈ Finset.range (g + 1), ∑ J : Finset (Fin n),
      if (m = 0 ∧ J = ∅) ∨ (m = g ∧ J = Finset.univ) then 0
      else ω m (J.card + 1) (Fin.cons z (subTuple p J)) *
        ω (g - m) (Jᶜ.card + 1) (Fin.cons w (subTuple p Jᶜ))

/-- The functions `ω g n` are the invariants of Eynard and Orantin of the genus-zero spectral
curve with differentials `dx`, `dy`, in a coordinate of the projective line in which `x` is not
ramified at infinity: there `dx` would have a zero, that is, `s² dx s` would tend to `0`.  Here `R`
is the set of ramification points of `x`, the zeros of `dx`, each of them simple, at which `dy` is
holomorphic and not zero, `σ a` is the conjugation of the sheets at `a ∈ R`, `ω 0 2` is
`1 / (s - t)²` at `s ≠ t`, and for `2g - 2 + (n + 1) > 0` the value of `ω g (n + 1)` at points
`p₀, …, pₙ` outside `R` is the sum over `a ∈ R` of the residues at `z = a` of the kernel at `(p₀, z)`
times the bracket at `z`, `σ z` and the other points.  They exist
(`TopologicalRecursion.isGenusZeroInvariants_pointInvariant`) and are unique outside `R`
(`TopologicalRecursion.IsGenusZeroInvariants.apply_eq`).  A pole of `x` at which `dy` is holomorphic
and not zero would add no residue, even if `x` is ramified there
(`FurtherNotions.Recursion.hasResidue_pole`).  For `2g - 2 + n > 0` the functions `ω g n` are symmetric
in points outside `R`: `TopologicalRecursion.IsGenusZeroInvariants.apply_comp_perm`.

Convention: `y` is regular, `dy ≠ 0` on `R`, as the recursion assumes; values at arguments in `R`, `ω 0 2` on the diagonal, `ω 0 1`, `ω g 0` are free; no ramification at infinity; `x`, `y` enter via `dx`, `dy` (may be logarithms); forms lack `ds`, so `σ'` appears; kernel sign as in both sources. 

See more: bem-torus-knots-mirror p.13
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, Definition 4.2 -/
def IsGenusZeroInvariants (dx dy : ℂ → ℂ) (R : Finset ℂ) (σ : ℂ → ℂ → ℂ)
    (ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ) : Prop :=
  ((∀ a, a ∈ R ↔ AnalyticAt ℂ dx a ∧ dx a = 0) ∧ (∀ a ∈ R, AnalyticAt ℂ dy a ∧ dy a ≠ 0) ∧
    ¬ Tendsto (fun s => s ^ 2 * dx s) (Bornology.cobounded ℂ) (𝓝 0)) ∧
  (∀ a ∈ R, IsDeckInvolution dx a (σ a)) ∧
  (∀ p : Fin 2 → ℂ, p 0 ≠ p 1 → ω 0 2 p = 1 / (p 0 - p 1) ^ 2) ∧
    ∀ g n : ℕ, 2 ≤ 2 * g + n → ∀ p : Fin (n + 1) → ℂ, (∀ i, p i ∉ R) →
      ∃ v : ℂ → ℂ,
        (∀ a ∈ R, HasResidue (fun z => kernel dx dy (p 0) z (σ a z) * deriv (σ a) z *
          bracket ω g (Fin.tail p) z (σ a z)) a (v a)) ∧
        ω g (n + 1) p = ∑ a ∈ R, v a

end TopologicalRecursion
