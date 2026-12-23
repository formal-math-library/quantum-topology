/-
The twist scalar of a highest weight module of a quantum group.
-/
import Canon.QuantumInvariant.WeightForm

/-!
# The twist scalar of a simple module

The ribbon element of the quantum group of a Cartan datum `C` acts on the simple module of highest
weight `μ` by the scalar `θ_μ = v ^ (μ, μ + 2ρ)`, the factor by which a positive kink multiplies
the invariant of a framed link coloured by this module.

## Main definition

* `QuantumGroup.CartanDatum.twistScalar C s μ`: the scalar `θ_μ = s ^ (D (μ, μ + 2ρ))`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The twist scalar `θ_μ = q ^ (c_μ / 2)` of the simple module of highest weight `μ`, where
`c_μ = (μ, μ + 2ρ)` is its quadratic Casimir number: the scalar by which one positive kink
multiplies the invariant of a framed link coloured by this module.  With `q = v ^ 2` and
`v = s ^ D`, `D` the determinant of the Cartan matrix, it is `s` to the integer power
`D (μ, μ + 2ρ)`, for `C` of finite type.  Replacing `s` by an `m`-th root of `s` gives the
root `θ_μ ^ (1 / m)`.

See more: cdm-vassiliev-book p.57
Convention: `q = s ^ (2 D)`, `D` the Cartan determinant, `v = s ^ D`; for `C` of finite type, a default of no meaning outside; the form is the symmetrizers', short roots of square length 2, so with long roots so normalised it is `q₁ ^ (⟨μ, μ+2ρ⟩/2)`, `q₁ = q ^ r`, `r` the ratio of square lengths. -/
def twistScalar {K : Type*} [CommRing K] (s : Kˣ) (μ : I → ℤ) : Kˣ :=
  s ^ C.scaledWeightForm μ (μ + 2 • C.rho)

end CartanDatum

end QuantumGroup
