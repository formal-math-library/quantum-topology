/-
Stokes constants and Stokes matrices of finite families of exponential series.
-/
import Canon.Analysis.BorelSummation
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Stokes constants of a family of exponential series with a lattice of singularities

A family `Φ_σ(τ) = exp (V_σ / (2 π i τ)) φ_σ(τ)`, indexed by a finite set, comes with the
translates `q̃^k Φ_σ`, where `q̃ = exp (-2 π i / τ)`.  The Borel transform of `φ_σ` is then
expected to be singular only at the points `(V_σ - V_σ') / (2 π i) + 2 π i k`, and the lateral
sums on the two sides of a ray through such points differ by a combination of the other members.
The coefficients are the Stokes constants.  Composing the jumps over the rays of a half-plane
gives the Stokes matrices, whose entries are series in `q̃` or in `q̃⁻¹`.

The rays accumulate at the imaginary axis, so lateral sums are limits here.

## Main definitions

* `PowerSeries.HasLateralLimit`: the limit of the Borel sums as the direction tends from one side.
* `Resurgence.ExponentialFamily`: the families, with their `singularPoint`.
* `Resurgence.ExponentialFamily.IsStokesData`: the Stokes constants of a family.
* `Resurgence.ExponentialFamily.upperStokesMatrix`, `lowerStokesMatrix`: the composed constants
  over the two half-planes.
* `Resurgence.ExponentialFamily.HasUpperHalfPlaneJump`, `HasLowerHalfPlaneJump`: the connection
  formulas across the two half-planes.
-/

noncomputable section

open Complex Filter

open scoped Real Topology

namespace PowerSeries

/-- The germ of the Borel transform of `f` at `0` has positive radius and **continues along every
path avoiding `Ω`**, the starting point excepted. -/
def ContinuesOutside (f : PowerSeries ℂ) (Ω : Set ℂ) : Prop :=
  0 < (borelSeries f).radius ∧
    ∀ γ : C(unitInterval, ℂ), γ 0 = 0 → (∀ t, t ≠ 0 → γ t ∉ Ω) → ContinuesAlong (borelSeries f) γ

/-- `s` is the **lateral limit of the Borel sums** of `f` at `τ` for the filter `l` of directions,
such as `𝓝[>] 0`: sums exist in directions arbitrarily far along `l`, and they tend to `s`.  Where
the lateral Borel sum exists, the integral over the ray to `e^{iε} ∞` or to `e^{-iε} ∞` for small
`ε > 0`, it is the only lateral limit: `PowerSeries.hasLateralLimit_iff_eq_lateralSum`.  If the
Borel transform continues to a sector beside the ray and grows at most exponentially there, the sums
in the directions of the sector agree: `PowerSeries.exists_forall_hasBorelSumAlong`.

See more: ggm-resurgent-structure-quantum p.11
Convention: where the singular directions do not accumulate this is the value shared by the nearby directions; as a limit it makes sense also where they do. -/
def HasLateralLimit (f : PowerSeries ℂ) (τ : ℂ) (l : Filter ℝ) (s : ℂ) : Prop :=
  (∃ᶠ θ in l, ∃ s', HasBorelSumAlong f τ θ s') ∧
    ∀ ε > (0 : ℝ), ∀ᶠ θ in l, ∀ s', HasBorelSumAlong f τ θ s' → ‖s' - s‖ < ε

/-- `G` **continues to `U` the Borel sums of `f` in the directions just below `θ`**: it is analytic
on `U`, and for some `δ > 0`, every direction `α` between `θ - δ` and `θ` and every `η > 0`, it
equals the Borel sum along the ray of direction `α` at the points of `U` sufficiently near `0`
with `Re (τ e^{-iα}) ≥ η |τ|`, where the Laplace integral converges. -/
def ContinuesSumsBelow (f : PowerSeries ℂ) (θ : ℝ) (U : Set ℂ) (G : ℂ → ℂ) : Prop :=
  AnalyticOn ℂ G U ∧ ∃ δ > (0 : ℝ), ∀ α ∈ Set.Ioo (θ - δ) θ, ∀ η > (0 : ℝ), ∃ r > (0 : ℝ),
    ∀ τ ∈ U, ‖τ‖ < r → η * ‖τ‖ ≤ (τ * Circle.exp (-α)).re →
      HasBorelSumAlong f τ (α - τ.arg) (G τ)

end PowerSeries

namespace Resurgence

/-- A family of **exponential series** `Φ_σ(τ) = exp (V_σ / (2 π i τ)) φ_σ(τ)`, indexed by a type
`J`: for each index the exponent `V_σ` and the formal power series `φ_σ`. The two series that the
source prints for the figure-eight knot, with the exponents given by its volume, are such a family
on the conjugates of its shape: `FurtherNotions.FigureEightSeries.exists_isGaloisFamily`.

See more: ggm-resurgent-structure-quantum p.2 p.11
Convention: the exponent is `V / (2 π i τ)`; the source's `V / (2 π τ)` has `V / i` in place of `V`. -/
structure ExponentialFamily (J : Type*) where
  /-- The exponents. -/
  action : J → ℂ
  /-- The series. -/
  series : J → PowerSeries ℂ

namespace ExponentialFamily

variable {J : Type*} (F : ExponentialFamily J)

/-- The **singular point** `(V_σ - V_σ') / (2 π i) + 2 π i k` of the Borel plane of `φ_σ` that
belongs to `q̃^k Φ_σ'`, where `q̃ = exp (-2 π i / τ)`: `exp (-ι/τ)` is the ratio of the two
exponential prefactors, and `ι` is the only number with this property for all `τ`
(`Resurgence.ExponentialFamily.eq_singularPoint_iff`).

See more: ggm-resurgent-structure-quantum p.11
Convention: `q̃ = exp (-2 π i / τ)`, as in the source. -/
def singularPoint (σ σ' : J) (k : ℤ) : ℂ :=
  (F.action σ - F.action σ') / (2 * π * I) + 2 * π * I * k

/-- The pairs `(σ', k)` whose singular point for `σ` lies on the open ray of direction `θ`. -/
def onRay (σ : J) (θ : ℝ) : Set (J × ℤ) :=
  {p | ∃ t : ℝ, 0 < t ∧ F.singularPoint σ p.1 p.2 = t * Circle.exp θ}

/-- `S` gives the **Stokes constants** `S_σσ'^(k)` of the family: the Borel transform of each
`φ_σ` continues off its singular points, constants at the origin of the Borel plane are `0`, and
on every ray, at all points `τ` close to `0`, the lateral sums exist and satisfy
`s₊(φ_σ) - s₋(φ_σ) = ∑ S_σσ'^(k) exp (-ι/τ) s₋(φ_σ')`, the sum over the singular points `ι` on
the ray.  For `Φ_σ` the right-hand side is `∑ S_σσ'^(k) q̃^k s₋(Φ_σ')`.  For transforms that grow at
most exponentially these are the lateral Borel sums of the source off the imaginary axis
(`Resurgence.ExponentialFamily.isStokesData_iff_lateralBorelSum`).  If the Borel transforms have one
exponential type, constants of at most exponential growth are unique exactly if the series with
congruent exponents are linearly independent
(`Resurgence.ExponentialFamily.IsStokesData.forall_eq_iff`).

See more: ggm-resurgent-structure-quantum p.11 ; ggm-resurgent-structure-quantum p.12
Convention: constants at `ι = 0`, where there is no Stokes ray and the source defines none, are `0` by default, so every entry of `S` is fixed by a ray or by this; `s₊` is the side of larger argument, as in the source; where the rays accumulate the lateral sums are limits. -/
def IsStokesData (S : J → J → ℤ → ℂ) : Prop :=
  (∀ σ, (F.series σ).ContinuesOutside {ι | ∃ σ' k, F.singularPoint σ σ' k = ι}) ∧
  (∀ σ σ' k, F.singularPoint σ σ' k = 0 → S σ σ' k = 0) ∧
  ∀ θ : ℝ, ∃ r > (0 : ℝ), ∀ t ∈ Set.Ioo 0 r,
    ∃ upper lower : J → ℂ,
      (∀ σ, (F.series σ).HasLateralLimit ((t : ℂ) * Circle.exp θ) (𝓝[>] 0) (upper σ) ∧
        (F.series σ).HasLateralLimit ((t : ℂ) * Circle.exp θ) (𝓝[<] 0) (lower σ)) ∧
      ∀ σ, HasSum
        (fun p : F.onRay σ θ => S σ p.1.1 p.1.2 *
          exp (-F.singularPoint σ p.1.1 p.1.2 / ((t : ℂ) * Circle.exp θ)) * lower p.1.1)
        (upper σ - lower σ)

/-- The half-plane of singular points with argument in `[0, π)`. -/
def upperHalf : Set ℂ := {z | 0 < z.im ∨ z.im = 0 ∧ 0 < z.re}

/-- The half-plane of singular points with argument in `[π, 2π)`. -/
def lowerHalf : Set ℂ := {z | z.im < 0 ∨ z.im = 0 ∧ z.re < 0}

/-- A chain in the half-plane `H` from `σ` to `σ'` of degree `n`: a finite sequence of singular
points, the first for `σ`, each next one for the index reached by the previous, the last reaching
`σ'`, with strictly decreasing arguments within `H` and with `n` as the sum of the `k`'s. -/
def IsChain (H : Set ℂ) (σ σ' : J) (n : ℤ) (c : List (J × ℤ)) : Prop :=
  let points := List.zipWith (fun a p => F.singularPoint a p.1 p.2) (σ :: c.map Prod.fst) c
  (σ :: c.map Prod.fst).getLast (List.cons_ne_nil _ _) = σ' ∧ (c.map Prod.snd).sum = n ∧
    (∀ z ∈ points, z ∈ H) ∧ points.Pairwise fun z w => 0 < (z * (starRingEnd ℂ) w).im

/-- The product of the Stokes constants along a chain starting at `σ`. -/
def chainProduct (S : J → J → ℤ → ℂ) (σ : J) : List (J × ℤ) → ℂ
  | [] => 1
  | p :: c => S σ p.1 p.2 * chainProduct S p.1 c

open Classical in
/-- The sum over the chains of degree `n` in the half-plane `H` from `σ` to `σ'` of the products
of their constants, the empty chain counting `1`. -/
def stokesMatrix (S : J → J → ℤ → ℂ) (H : Set ℂ) (σ σ' : J) (n : ℤ) : ℂ :=
  ∑ᶠ c ∈ {c | F.IsChain H σ σ' n c}, chainProduct S σ c

/-- The coefficient of `q̃^n` in the `(σ, σ')` entry of the **Stokes matrix `S⁺`** of the Stokes
constants `S`: the product of the matrices `1 + ∑ S_σσ'^(k) q̃^k E_σσ'` of the rays with arguments
in `[0, π)`, those of larger argument to the left, multiplied out over chains of singular points
(`Resurgence.ExponentialFamily.upperStokesMatrix_eq_orderedProduct`). For finitely many indices,
Stokes constants of at most exponential growth and Borel transforms of one exponential type in all
sectors without singular points it connects the Borel sums on the two sides of the upper half-plane:
`Resurgence.ExponentialFamily.IsStokesData.hasHalfPlaneJump`.

See more: ggm-resurgent-structure-quantum p.12 ; ggm-resurgent-structure-quantum p.11
Convention: `V` is `i` times the source's, so rays and points `ι` are the source's; a formula in any array `S`, the source's matrix when `S` is the Stokes constants (`IsStokesData`); ray `0` is in `S⁺` (`-ε` to `π - ε`); an infinite sum of chains, none for finitely many indices, is `0`. -/
def upperStokesMatrix (S : J → J → ℤ → ℂ) (σ σ' : J) (n : ℤ) : ℂ :=
  F.stokesMatrix S upperHalf σ σ' n

/-- The coefficient of `q̃^n` in the `(σ, σ')` entry of the **Stokes matrix `S⁻`**: the product of
the matrices `1 + ∑ S_σσ'^(k) q̃^k E_σσ'` of the rays with arguments in `[π, 2π)`, those of larger
argument to the left (`Resurgence.ExponentialFamily.lowerStokesMatrix_eq_orderedProduct`); it is a
series in `q̃⁻¹`. For finitely many indices, Stokes constants of at most exponential growth and
Borel transforms of one exponential type in all sectors without singular points it connects the
Borel sums on the two sides of the lower half-plane:
`Resurgence.ExponentialFamily.IsStokesData.hasHalfPlaneJump`.

See more: ggm-resurgent-structure-quantum p.11
Convention: indexed by the power `n` of `q̃`, not of `q̃⁻¹`; for finitely many indices a degree has finitely many chains, otherwise an infinite sum of chains is given the value `0`. -/
def lowerStokesMatrix (S : J → J → ℤ → ℂ) (σ σ' : J) (n : ℤ) : ℂ :=
  F.stokesMatrix S lowerHalf σ σ' n

/-- The coefficients `M` connect the sums just below the directions `θ` and `θ + π` on the region
`U`: these continue to analytic functions on `U`, and there the latter are
`∑ M_σσ'(n) exp (-ι/τ)` times the former, `ι` the singular point of `(σ', n)`. -/
def HasHalfPlaneJump (M : J → J → ℤ → ℂ) (θ : ℝ) (U : Set ℂ) : Prop :=
  ∃ after before : J → ℂ → ℂ,
    (∀ σ, (F.series σ).ContinuesSumsBelow (θ + π) U (after σ) ∧
      (F.series σ).ContinuesSumsBelow θ U (before σ)) ∧
    ∀ τ ∈ U, ∀ σ, HasSum
      (fun p : J × ℤ => M σ p.1 p.2 * exp (-F.singularPoint σ p.1 p.2 / τ) * before p.1 τ)
      (after σ τ)

/-- The coefficients `M` give the **automorphism across the upper half-plane**: on a horodisc
`Im (-1/τ) > R` tangent to the real axis at `0` the Borel sums in the directions just below `π`
and just below `0` continue analytically, and there the former are `∑ M_σσ'(n) exp (-ι/τ)` times
the latter, `ι` the singular point of `(σ', n)`.  On the series `Φ_σ` this is multiplication by
the matrix `∑ M(n) q̃^n`.  For the Stirling series these coefficients are those of the Stokes matrix
`S⁺` (`ComplementaryLemmas.StirlingStokes.hasUpperHalfPlaneJump_stokesMatrix`).  If the singular points of
a finite family lie on the imaginary axis, and its Borel transforms continue off these points and
grow at most exponentially beside the axis, then numbers `S` that vanish at the point `0` are its
Stokes constants if and only if the Stokes matrices `S⁺` and `S⁻` composed of them are the
automorphisms across the two half-planes:
`Resurgence.ExponentialFamily.isStokesData_iff_hasHalfPlaneJump`.

Convention: `|q̃| = exp (-2π Im (-1/τ))` is small on the horodisc; the sums are compared there by analytic continuation. 

If the Borel transforms of a finite family have one exponential type in all sectors without singular
points, and its Stokes constants `S` grow at most exponentially, the Stokes matrix `S⁺` composed of
them is this automorphism, although the rays accumulate at the imaginary axis:
`Resurgence.ExponentialFamily.IsStokesData.hasHalfPlaneJump`.  It is the only such matrix if the
members whose exponentials agree up to a power of `q̃` have linearly independent series:
`Resurgence.ExponentialFamily.IsStokesData.hasHalfPlaneJump_iff`.

See more: ggm-resurgent-structure-quantum p.11 -/
def HasUpperHalfPlaneJump (M : J → J → ℤ → ℂ) : Prop :=
  ∃ R > (0 : ℝ), F.HasHalfPlaneJump M 0 {τ | R < (-1 / τ).im}

/-- The coefficients `M` give the **automorphism across the lower half-plane**: on a horodisc
`Im (-1/τ) < -R` the Borel sums just below `2π` are `∑ M_σσ'(n) exp (-ι/τ)` times those just
below `π`, both continued analytically. For the Stirling series these coefficients are those of the
Stokes matrix `S⁻` (`ComplementaryLemmas.StirlingStokes.hasLowerHalfPlaneJump_stokesMatrix`). If the
singular points of a finite family lie on the imaginary axis, and its Borel transforms continue off
these points and grow at most exponentially beside the axis, then numbers `S` that vanish at the
point `0` are its Stokes constants if and only if the Stokes matrices `S⁺` and `S⁻` composed of them
are the automorphisms across the two half-planes:
`Resurgence.ExponentialFamily.isStokesData_iff_hasHalfPlaneJump`. If the Borel transforms of a
finite family have one exponential type in all sectors without singular points, and its Stokes
constants `S` grow at most exponentially, the Stokes matrix `S⁻` composed of them is this
automorphism, although the rays accumulate at the imaginary axis:
`Resurgence.ExponentialFamily.IsStokesData.hasHalfPlaneJump`. It is the only such matrix if the
members whose exponentials agree up to a power of `q̃` have linearly independent series:
`Resurgence.ExponentialFamily.IsStokesData.hasHalfPlaneJump_iff`.

See more: ggm-resurgent-structure-quantum p.11 -/
def HasLowerHalfPlaneJump (M : J → J → ℤ → ℂ) : Prop :=
  ∃ R > (0 : ℝ), F.HasHalfPlaneJump M π {τ | (-1 / τ).im < -R}

end ExponentialFamily

end Resurgence

end
