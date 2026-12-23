/-
Full twists of the 3-sphere about a great circle.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Full twists about a great circle

The 3-sphere is the unit sphere of `ℝ⁴`, read as `ℂ²` with `z₁ = y₀ + i y₁`, `z₂ = y₂ + i y₃`.
The great circle `z₂ = 0` spans the discs `arg z₂ = θ`, and a full twist about this circle turns
the disc with angle `θ` in itself by the angle `θ`.

## Main definition

* `Kirby.fullTwist m`: `m` full twists about the great circle `z₂ = 0`, as a map of `ℝ⁴`.
-/

namespace Kirby

/-- The map of `ℝ⁴ = ℂ²` that rotates the plane of the first two coordinates by the angle `m θ`,
where `θ = arg (y₂ + i y₃)` is the argument of the last two coordinates; in complex coordinates
`(z₁, z₂) ↦ (e^{i m arg z₂} z₁, z₂)`.  Away from the plane `z₂ = 0` it is `m` full twists about
the great circle `z₂ = 0` of the unit sphere: the disc `arg z₂ = θ` spanned by this circle is
turned in itself by the angle `m θ`.  On the plane `z₂ = 0`, where the twist is not continuous,
the formula gives the identity, `arg 0` being `0`. -/
noncomputable def fullTwist (m : ℤ) (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[Real.cos (m * Complex.arg ⟨y 2, y 3⟩) * y 0 - Real.sin (m * Complex.arg ⟨y 2, y 3⟩) * y 1,
    Real.sin (m * Complex.arg ⟨y 2, y 3⟩) * y 0 + Real.cos (m * Complex.arg ⟨y 2, y 3⟩) * y 1,
    y 2, y 3]

end Kirby
