/-
Lemmas only: functions of framed links that satisfy the skein relations.
-/
import Canon.Homfly.ClosedSkein
import Canon.Lemmas.Knot.FramedTwist

/-!
# Functions with the relations of the framed skein

The value of a curve with boundary on a thickened surface is a function of the framed link that
bounds it.  All that is used of this function are the relations of the skein.

## Main definitions

* `BareCurves.IsFramingValue part a Φ`: the function `Φ` satisfies the relation of a curl.
* `BareCurves.IsSkeinValue part a z Φ`: the function `Φ` satisfies all these relations.
* `BareCurves.HasTurns T f g k`: the field `g` makes `k` more turns than `f`.
* `BareCurves.twoStrands s`, `BareCurves.TurnBy s α`: two strands in a cube and their turning.

This file contains definitions for lemmas only.
-/

open Homfly Set

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The function `Φ` of the framed links over `F` depends on the isotopy class only, and a curl in
the part `k` of the thickened surface is the factor `a k`. -/
structure IsFramingValue {F : Set ℂ} {ι R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (part : R3 → ι) (a : ι → Rˣ) (Φ : ClosedLink F → V) : Prop where
  isotopic : ∀ D D' : ClosedLink F, FramedCurves.Isotopic _ D D' → Φ D = Φ D'
  curl : ∀ (φ : R3 → R3) (T T' : ClosedLink F), IsChartIn (thickening F) φ →
    ShowsPicture φ (twistedStrand 1) T → ShowsPicture φ (twistedStrand 0) T' → AgreeOff φ T T' →
    Φ T = a (part (φ 0)) • Φ T'

/-- The function `Φ` of the framed links over `F` satisfies the relations of the framed skein, with
the variable `a k` for the framing in the part `k` of the thickened surface. -/
structure IsSkeinValue {F : Set ℂ} {ι R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (part : R3 → ι) (a : ι → Rˣ) (z : R) (Φ : ClosedLink F → V) : Prop
    extends IsFramingValue part a Φ where
  crossing : ∀ (φ : R3 → R3) (Tp Tm Tz : ClosedLink F), IsChartIn (thickening F) φ →
    ShowsPicture φ positiveCrossing Tp → ShowsPicture φ negativeCrossing Tm →
    ShowsPicture φ orientedSmoothing Tz → AgreeOff φ Tp Tm → AgreeOff φ Tp Tz →
    Φ Tp - Φ Tm = z • Φ Tz
  circle : ∀ (φ : R3 → R3) (T T' : ClosedLink F), IsChartIn (thickening F) φ →
    ShowsPicture φ ∅ T → ShowsPicture φ trivialCircle T' → AgreeOff φ T T' →
    z • Φ T' = ((a (part (φ 0)) : R) - ((a (part (φ 0)))⁻¹ : Rˣ)) • Φ T

/-- The field `f` is transverse to `T`, and `g` makes `k` more turns than `f` about the direction
`T`, in one period. -/
def HasTurns (T f g : ℝ → R3) (k : ℤ) : Prop :=
  ∃ θ : ℝ → ℝ, Continuous θ ∧ (∀ t, θ (t + 1) = θ t + k * (2 * Real.pi)) ∧
    ∀ t, LinearIndependent ℝ ![T t, f t] ∧ ∃ r > (0 : ℝ), ∃ b : ℝ,
      g t = r • Knot.normalRot (T t) (Knot.normalPart (T t) (f t)) (θ t) + b • T t

/-- Two strands along the first axis of the cube, at the points `s r θ` of the planes across it,
with the vertical field. -/
def twoStrands (s : Fin 2 → ℝ → ℂ) : Set (R3 × R3 × R3) :=
  ⋃ r, framedPointsOn (fun θ => !₂[θ, (s r θ).re, (s r θ).im]) (fun _ => vertical) univ

/-- The two strands turn round each other by the angle `α` while `θ` runs from `-3` to `3`. -/
def TurnBy (s : Fin 2 → ℝ → ℂ) (α : ℝ) : Prop :=
  ∃ ϑ : ℝ → ℝ, Continuous ϑ ∧ ϑ 3 = ϑ (-3) + α ∧ ∀ θ ∈ Icc (-3 : ℝ) 3, s 0 θ ≠ s 1 θ ∧
    s 0 θ - s 1 θ = ‖s 0 θ - s 1 θ‖ * Complex.exp (ϑ θ * Complex.I)

end BareCurves
