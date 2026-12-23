/-
The series of Garoufalidis, Gu and Mariño at the Galois conjugates of a solution.
-/
import Canon.KnotResurgence.GaloisFamily

/-!
# The normalised series at the Galois conjugates

At each Galois conjugate `σ` of the complete structure of a hyperbolic knot Garoufalidis, Gu and
Mariño have the exponential series `exp (V(σ) / (2 π i τ)) δ(σ)^(-1/2) φ_σ(2 π i τ)`, made of the
complex volume, the one-loop torsion and the perturbative series of Dimofte and Garoufalidis.

## Main definitions

* `Supplements.IsComplexVolumeLift`: the complex volumes `V(σ)`, with lifts.
* `FurtherNotions.IsNormalisedGaloisFamily`: the family of these series.
-/

noncomputable section

open Complex

open scoped Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι)

namespace Supplements

/-- `V` gives **the complex volumes `V(σ) = i (Vol + i CS)(σ)` with lifts** at the Galois conjugates
`σ` of the solution of a datum.  The complex conjugates of its values are the values `S₀` of the
printed formula of Dimofte and Garoufalidis at these conjugates (theorem
`Supplements.isComplexVolumeLift_iff_printed`), and at the complete hyperbolic structure its
imaginary part is the volume (theorem `Supplements.IsComplexVolumeLift.im_eq_volume`).  The values
are complex numbers over the critical values of the state integral, which are defined modulo `4 π²`,
up to a multiple of `π² / 6` that is the same for all `σ` (theorem
`Supplements.isComplexVolumeLift_iff_criticalValue`).  This multiple depends on the quad types and
the flattening of the datum, and it is left free, so that `V` does not depend on them (theorems
`Supplements.isComplexVolumeLift_withFlattening_iff` and
`Supplements.isComplexVolumeLift_withQuadTypes_iff`).  At positively oriented shapes the formula
has minus the volume as imaginary part, so it is taken at the complex conjugate shapes, and `CS` is
that of the opposite orientation.

Convention: `V` is `i` times GGM's; every lift is allowed, theirs among them; a datum gives the values only up to one multiple of `π² / 6`, left free as in DG; their formula is taken at the complex conjugate shapes, so that geometric ones have positive volume, and `CS` is of the other orientation. 

See more: ggm-resurgent-structure-quantum p.3 ; dimofte-garoufalidis-quantum-content-gluing p.27
See more: ggm-resurgent-structure-quantum p.6 -/
def IsComplexVolumeLift (V : D.galoisOrbit → ℂ) : Prop :=
  ∃ m : ℤ, ∀ (p : D.galoisOrbit) (σ : ℂ →+* ℂ),
    (∀ t, starRingEnd ℂ ((p : ι → ℂ) t) = σ (D.z t)) →
      ∃ k : ℤ, (D.conjugate σ).IsLeadingValue m (V p + 4 * π ^ 2 * k)

end Supplements

namespace FurtherNotions

/-- `F` is **the family of the series `Φ_σ(τ) = exp (V(σ) / (2 π i τ)) δ(σ)^(-1/2) φ_σ(2 π i τ)`**
of Garoufalidis, Gu and Mariño at the Galois conjugates `σ` of the solution of a datum, for the sign
`ε` of the torsion.  At these conjugates the printed formulas of Dimofte and Garoufalidis give the
series `Φ_σ(-τ)` with complex conjugate coefficients (theorem
`FurtherNotions.isNormalisedGaloisFamily_iff_printed`).  Here `V(σ)` is the complex volume, with any
lift, `δ(σ)` is `2 i ε` times the one-loop invariant of Dimofte and Garoufalidis, and `φ_σ` is their
perturbative series; like the volumes, these are taken at the complex conjugate shapes.  The
one-loop invariant has no sign of its own: the formula for it changes sign when two edges of the
triangulation are numbered the other way round.  The series is determined up to a factor
`exp (n ħ / 24)`, the same for all `σ`, which depends on the quad types and the flattening of the
datum and is left free.

See more: ggm-resurgent-structure-quantum p.5 ; ggm-resurgent-structure-quantum p.6
See more: dimofte-garoufalidis-quantum-content-gluing p.28
Convention: `σ`: conjugates of one solution; `V` is `i` times the source's; `δ = 2iε τ_DG`, as the series of `4₁` begins with `3^(-1/4)`; DG's formulas at the complex conjugate shapes; free, as in DG: signs of the roots, one `exp (nħ/24)`, one multiple of `π²/6` in all `V`; domain `det B ≠ 0`. -/
def IsNormalisedGaloisFamily (ε : ℤˣ) (F : Resurgence.ExponentialFamily D.galoisOrbit) : Prop :=
  D.B.det ≠ 0 ∧ Supplements.IsComplexVolumeLift D F.action ∧
    ∃ n : ℤ, ∀ (p : D.galoisOrbit) (σ : ℂ →+* ℂ),
      (∀ t, starRingEnd ℂ ((p : ι → ℂ) t) = σ (D.z t)) →
        ∃ c : ℂ, c ^ 2 * (2 * I * (ε : ℤ) * (D.conjugate σ).oneLoop) = 1 ∧
          F.series p = c • PowerSeries.rescale (2 * π * I) ((D.conjugate σ).normalisedSeries n)

end FurtherNotions

end
