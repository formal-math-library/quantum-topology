/-
Stokes matrices of transseries with powers of the variable.
-/
import Canon.KnotResurgence.WeightedStokes

/-!
# Stokes matrices of transseries with powers of `τ`

A transseries of the general form `exp (-V/τ) τ^w φ(τ)` carries a power of the variable, like
`N^(3/2) Φ(1/N)` in the asymptotics of the Kashaev invariant.  Its Stokes constants are read off ray
by ray from its lateral sums, and the Stokes matrix of a half-plane is the ordered product of the
automorphisms of its rays.  If all powers are equal, these are the Stokes matrices of the family
itself.

## Main definitions

* `Resurgence.ExponentialFamily.IsLowerWeightedStokesData`: the Stokes constants of such transseries
  on the rays of the lower half-plane.
* `Resurgence.ExponentialFamily.HasWeightedUpperJump`, `HasWeightedLowerJump`: the Stokes matrices
  of such transseries for the two half-planes.
-/

noncomputable section

open Complex Filter

open scoped Real Topology

namespace Resurgence.ExponentialFamily

variable {J : Type*} (F : ExponentialFamily J)

/-- `S` gives the half that `S⁻` reads of the **Stokes constants `S_σσ'^(k)` of the transseries
`Ψ_σ = exp (V_σ / (2 π i τ)) τ^(w σ) φ_σ`**, those on the rays of arguments in `[π, 2π)`: every
`φ_σ` continues off the singular points, constants at the origin of the Borel plane are `0`, and on
each of these rays, at all points `τ` close to `0`, the lateral sums exist and satisfy
`s₊(Ψ_σ) = s₋(Ψ_σ) + ∑ S_σσ'^(k) q̃^k s₋(Ψ_σ')`, the sum over the singular points on the ray, where
`q̃ = exp (-2 π i / τ)` and `s(Ψ_σ) = exp (V_σ / (2 π i τ)) τ^(w σ) s(φ_σ)`. The matrix `S⁻` is the
ordered product of the Stokes automorphisms with these constants
(`Resurgence.ExponentialFamily.hasWeightedLowerJump_iff_orderedProduct`).

See more: ggm-resurgent-structure-quantum p.12 ; ggm-resurgent-structure-quantum p.11 ; ggm-resurgent-structure-quantum p.8
Convention: transseries with a power `τ^w`, a generalisation of the source's `w = 0`, others as in its `N^(3/2) Φ(1/N)`; power of `τ` with its argument in `[π, 2π)`; lower half only: the rays of `S⁻`; constants at `ι = 0` are `0`, others free and unread by `lowerStokesMatrix`; lateral sums are limits. -/
def IsLowerWeightedStokesData (w : J → ℂ) (S : J → J → ℤ → ℂ) : Prop :=
  (∀ σ, (F.series σ).ContinuesOutside {ι | ∃ σ' k, F.singularPoint σ σ' k = ι}) ∧
  (∀ σ σ' k, F.singularPoint σ σ' k = 0 → S σ σ' k = 0) ∧
  ∀ θ ∈ Set.Ico π (2 * π), ∃ r > (0 : ℝ), ∀ t ∈ Set.Ioo 0 r,
    let τ : ℂ := t * Circle.exp θ
    let factor (σ : J) : ℂ := exp (F.action σ / (2 * π * I * τ)) * exp (w σ * (Real.log t + θ * I))
    ∃ upper lower : J → ℂ,
      (∀ σ, (F.series σ).HasLateralLimit τ (𝓝[>] 0) (upper σ) ∧
        (F.series σ).HasLateralLimit τ (𝓝[<] 0) (lower σ)) ∧
      ∀ σ, HasSum
        (fun p : F.onRay σ θ => S σ p.1.1 p.1.2 * exp (-2 * π * I / τ) ^ p.1.2 *
          (factor p.1.1 * lower p.1.1))
        (factor σ * upper σ - factor σ * lower σ)

/-- `M` is the **Stokes matrix `S⁺` of the transseries `exp (V_σ / (2 π i τ)) τ^(w σ) φ_σ`**, their
Stokes automorphism across the upper half-plane: for Stokes constants `S` of these transseries,
`M(n)` is the coefficient of `q̃^n` in the ordered product of the matrices
`1 + ∑ S_σσ'^(k) q̃^k E_σσ'` of the rays of arguments in `[0, π)`, where `q̃ = exp (-2 π i / τ)`:
`Resurgence.ExponentialFamily.hasWeightedUpperJump_iff_orderedProduct`. With one common power, the
source's `w = 0` included, matrices for the two half-planes are together the Stokes matrices `S⁺`
and `S⁻` of the family (`Resurgence.ExponentialFamily.hasWeightedJump_const_iff`).

See more: ggm-resurgent-structure-quantum p.12 ; ggm-resurgent-structure-quantum p.11 ; ggm-resurgent-structure-quantum p.8
Convention: transseries of the general form `exp (-V/τ) τ^w φ`, a generalisation of the source's `w = 0`; other powers occur as in its `N^(3/2) Φ(1/N)`; the principal power of `τ`; if members with the same exponent are dependent, the constants are not unique, and `M` is one of several. -/
def HasWeightedUpperJump (w : J → ℂ) (M : J → J → ℤ → ℂ) : Prop :=
  ∃ S, StatementNotions.IsUpperWeightedStokesData F w S ∧ M = F.upperStokesMatrix S

/-- `M` is the **Stokes matrix `S⁻` of the transseries `exp (V_σ / (2 π i τ)) τ^(w σ) φ_σ`**, their
Stokes automorphism across the lower half-plane: for Stokes constants `S` of these transseries,
`M(n)` is the coefficient of `q̃^n` in the ordered product of the matrices
`1 + ∑ S_σσ'^(k) q̃^k E_σσ'` of the rays of arguments in `[π, 2π)`:
`Resurgence.ExponentialFamily.hasWeightedLowerJump_iff_orderedProduct`. With one common power, the
source's `w = 0` included, matrices for the two half-planes are together the Stokes matrices `S⁺`
and `S⁻` of the family (`Resurgence.ExponentialFamily.hasWeightedJump_const_iff`).

See more: ggm-resurgent-structure-quantum p.12 ; ggm-resurgent-structure-quantum p.11 ; ggm-resurgent-structure-quantum p.8
Convention: transseries with a power `τ^w`, a generalisation of the source's `w = 0`; others as in `N^(3/2) Φ(1/N)`; `M(n)` belongs to `q̃^n`, not `q̃⁻ⁿ`; power of `τ` with argument in `[π, 2π)`, its branch only signs for half-integral differences; if members are dependent, `M` is one of several. -/
def HasWeightedLowerJump (w : J → ℂ) (M : J → J → ℤ → ℂ) : Prop :=
  ∃ S, F.IsLowerWeightedStokesData w S ∧ M = F.lowerStokesMatrix S

end Resurgence.ExponentialFamily

end
