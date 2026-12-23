/-
The coefficients of skein-valued curve counts.
-/
import Canon.Homfly.ClosedSkein
import Canon.Lemmas.LowDimensionalTopology.OoguriVafa.HalfPowerSeries
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Coefficients of skein-valued counts

A skein-valued count of curves is a series in the variable `z` of the Euler characteristic, with
combinations of framed links over `ℚ[a^±]` as coefficients. The ring `ℚ[a^±]((z))` is Mathlib's
`ℚ[T;T⁻¹]⸨X⸩`.

## Main definitions

* `SkeinCount.framingVar`, `SkeinCount.rootVar`: the units `a` and `q ^ (1/2)` of this ring.
* `SkeinCount.framingCoeff m x`: the coefficient of `a ^ m` in `x`.
* `SkeinCount.CountSkein F`: the framed skein of `F × ℝ` over this ring.
-/

noncomputable section

namespace SkeinCount

open Homfly
open scoped LaurentPolynomial LaurentSeries

/-- A short name for the ring `ℚ[a^±]((z))`. -/
abbrev Scalars : Type :=
  ℚ[T;T⁻¹]⸨X⸩

/-- The framing variable `a` of the framed HOMFLY-PT skein, an invertible coefficient.

See more: ekholm-shende-skeins-branes p.6
Convention: one framing variable, as for a connected Lagrangian. -/
def framingVar : ℚ[T;T⁻¹]⸨X⸩ˣ :=
  Units.map (HahnSeries.C : _ →+* ℚ[T;T⁻¹]⸨X⸩).toMonoidHom
    { val := LaurentPolynomial.T 1
      inv := LaurentPolynomial.T (-1)
      val_inv := by rw [← LaurentPolynomial.T_add]; rfl
      inv_val := by rw [← LaurentPolynomial.T_add]; rfl }

/-- The variable `q ^ (1/2)`, an invertible series in `z` with `q ^ (1/2) - q ^ (-1/2) = z`.

See more: ekholm-shende-skeins-branes p.6
Convention: the series is `z / 2 + (1 + z² / 4) ^ (1/2)`, the solution of this equation with constant term one; the other solution is `-q ^ (-1/2)`. -/
def rootVar : ℚ[T;T⁻¹]⸨X⸩ˣ :=
  LowDimensionalTopology.OoguriVafa.halfPower _

/-- The coefficient of `a ^ m` in the coefficient `x`, a series in `z` alone. When `Q ^ (1/2)` is
put for `a` in `x`, it is the coefficient of `Q ^ (m / 2)`.

See more: ekholm-shende-colored-homflypt-counts p.5
Convention: a series in `z` over `ℚ` is again taken as an element of `ℚ[a^±]((z))`. -/
def framingCoeff (m : ℤ) (x : ℚ[T;T⁻¹]⸨X⸩) : ℚ[T;T⁻¹]⸨X⸩ :=
  x.map (⟨fun p => LaurentPolynomial.C (p.coeff m), by simp⟩ : ZeroHom _ _)

/-- The framed HOMFLY-PT skein of `F × ℝ`, for a subset `F` of the plane, with coefficients in
`ℚ[a^±]((z))`: `L₊ - L₋ = z L₀`, a positive curl is the factor `a`, and a small circle beside a link
is the factor `(a - a⁻¹) / z`.

See more: ekholm-shende-skeins-branes p.6
Convention: coefficients in `ℚ[a^±]((z))` in place of `ℤ[a^±, z^±]`, as curves have rational weights and their counts are series in `z`; for the annulus `F` it is the skein of the solid torus; the curl and the circle give the parameter `v = a⁻¹` of `Homfly.ClosedSkein`. -/
abbrev CountSkein (F : Set ℂ) : Type :=
  ClosedSkein F 1 framingVar⁻¹ (↑rootVar - ↑rootVar⁻¹)

instance (F : Set ℂ) : AddCommGroup (CountSkein F) :=
  inferInstance

instance (F : Set ℂ) : Module ℚ[T;T⁻¹]⸨X⸩ (CountSkein F) :=
  inferInstance

/-- The class of a framed link in the skein. -/
abbrev linkClass {F : Set ℂ} (L : ClosedLink F) : CountSkein F :=
  ClosedSkein.mk 1 framingVar⁻¹ _ L

end SkeinCount
