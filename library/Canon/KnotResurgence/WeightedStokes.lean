/-
Stokes constants of transseries with powers of the variable, in the upper half-plane.
-/
import Canon.KnotResurgence.Stokes
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Stokes constants of transseries with powers of `τ`

The members of a family of transseries `exp (V_σ / (2 π i τ)) τ^(w σ) φ_σ(τ)` may carry different
powers of the variable, as the series of the trivial connection and those of the other critical
points do.  Their Stokes constants are read off ray by ray, with the powers kept in front of the
lateral sums.  Those on the rays of arguments in `[0, π)` are the ones of which the Stokes matrix
`S⁺` is composed.

## Main definitions

* `StatementNotions.IsUpperWeightedStokesData`: these constants.
-/

noncomputable section

open Complex Filter

open scoped Real Topology

namespace StatementNotions

open Resurgence

/-- `S` gives the half that `S⁺` reads of the **Stokes constants `S_σσ'^(k)` of the transseries
`τ^(w σ) Φ_σ`**, where `Φ_σ = exp (V_σ / (2 π i τ)) φ_σ`, those on the rays of arguments in
`[0, π)`.  With all powers `0` this is the law of the source on these rays
(`StatementNotions.isStokesData_iff_isUpperWeightedStokesData`).

Every `φ_σ` continues off the singular points, constants at the origin of the Borel plane are `0`,
and on each of these rays, at all points `τ` close to `0`, the lateral sums exist and
`τ^(w σ) (s₊(φ_σ) - s₋(φ_σ))` is the sum over the singular points `ι` on the ray of
`S_σσ'^(k) exp (-ι/τ) τ^(w σ') s₋(φ_σ')`.  So the automorphism of the ray is
`τ^w Φ ↦ (1 + ∑ S_σσ'^(k) q̃^k E_σσ') τ^w Φ`, and the product of these over the rays is
`ExponentialFamily.upperStokesMatrix S`
(`Resurgence.ExponentialFamily.upperStokesMatrix_eq_orderedProduct`).

See more: ggm-resurgent-structure-quantum p.12 ; ggm-resurgent-structure-quantum p.11 ; ggm-resurgent-structure-quantum p.8
Convention: series `τ^w Φ`, a generalisation of the source's `w = 0`, other powers as in its `N^(3/2) Φ(1/N)`; principal power; upper half only: the rays of `S⁺`, `0 ≤ θ < π`, its `-ε` to `π - ε`; constants at `ι = 0` are `0`, others free and unread by `upperStokesMatrix`; lateral sums are limits. -/
def IsUpperWeightedStokesData {J : Type*} (F : ExponentialFamily J) (w : J → ℂ)
    (S : J → J → ℤ → ℂ) : Prop :=
  (∀ σ, (F.series σ).ContinuesOutside {ι | ∃ σ' k, F.singularPoint σ σ' k = ι}) ∧
  (∀ σ σ' k, F.singularPoint σ σ' k = 0 → S σ σ' k = 0) ∧
  ∀ θ ∈ Set.Ico (0 : ℝ) π, ∃ r > (0 : ℝ), ∀ t ∈ Set.Ioo 0 r,
    ∃ upper lower : J → ℂ,
      (∀ σ, (F.series σ).HasLateralLimit ((t : ℂ) * Circle.exp θ) (𝓝[>] 0) (upper σ) ∧
        (F.series σ).HasLateralLimit ((t : ℂ) * Circle.exp θ) (𝓝[<] 0) (lower σ)) ∧
      ∀ σ, HasSum
        (fun p : F.onRay σ θ => S σ p.1.1 p.1.2 *
          exp (-F.singularPoint σ p.1.1 p.1.2 / ((t : ℂ) * Circle.exp θ)) *
            (((t : ℂ) * Circle.exp θ) ^ w p.1.1 * lower p.1.1))
        (((t : ℂ) * Circle.exp θ) ^ w σ * (upper σ - lower σ))

end StatementNotions

end
