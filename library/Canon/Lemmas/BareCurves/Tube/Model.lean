/-
Lemmas only: a product with three Lagrangians, in which circles around the standard tube are moved.
-/
import Canon.Homfly.SkeinPush
import Canon.Lemmas.BareCurves.Tube.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The model around the standard tube

The standard tube is a part of the product of the punctured plane and `ℂ²`.  A third Lagrangian runs
round it.  For one slope of the almost complex structure this bounds an annulus together with the
first solid torus, for another one together with the second solid torus.  So the circles around both
tori act in the same way on the count of the tube.

## Main definitions

* `BareCurves.modelSpace`, `BareCurves.modelBrane`: the space and the three Lagrangians.
* `BareCurves.modelSlope t`, `BareCurves.modelStructure t`: the slopes and the almost complex
  structure at the time `t`.
* `BareCurves.modelTube ρ`: the standard tube in the model.
* `BareCurves.modelPoints t`, `BareCurves.modelPiece x ρ`: the curves with boundary on the third
  Lagrangian.
* `BareCurves.modelField t`: a vector field on the three Lagrangians.
* `BareCurves.IsRinged l R D L`: the link `L` consists of the link `D` and a ring around it.

This file contains definitions for lemmas only.
-/

open Homfly hiding thickening
open Manifold Set SkeinCount TopologicalSpace
open scoped ComplexConjugate

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The product of the punctured plane and `ℂ²`. -/
def modelSpace : Opens (Fin 3 → ℂ) :=
  ⟨{z | z 0 ≠ 0}, isOpen_ne_fun (continuous_apply 0) continuous_const⟩

/-- Three rings. -/
def modelRegion : Set ℂ :=
  {w | ‖w‖ ∈ Ioo (1 / 4) (1 / 2) ∪ Ioo 1 2 ∪ Ioo 4 8}

/-- The three Lagrangians of the model. The first two contain those of the standard tube. In the
third one `z 0` is positive, and for `z k = xₖ - i yₖ` the vector `x` has length two, and the part
of `y` tangent to the circle is `-1`. -/
def modelBrane (m : thickening modelRegion) : modelSpace :=
  let w := shadow m.1
  let e := w / ‖w‖
  let r (t : ℝ) : ℝ := t / √(1 - t ^ 2)
  ⟨if ‖w‖ < 3 / 4 then ![conj e, m.1 2, r (8 * ‖w‖ - 3)]
    else if ‖w‖ < 3 then ![2 * e, -Complex.I * m.1 2, -Complex.I * r (2 * ‖w‖ - 3)]
    else ![Real.exp (m.1 2), (2 - Complex.I * r (‖w‖ / 2 - 3)) * e.re - Complex.I * e.im,
      (2 - Complex.I * r (‖w‖ / 2 - 3)) * e.im + Complex.I * e.re], by
    have hw : w ∈ modelRegion := interior_subset m.2
    have h0 : w ≠ 0 := fun h => by
      rw [h] at hw
      norm_num [modelRegion] at hw
    have he : e ≠ 0 := div_ne_zero h0 (by simpa using h0)
    split_ifs
    · simpa [modelSpace] using he
    · simpa [modelSpace] using he
    · simp [modelSpace]⟩

/-- The slopes at the time `t`, as functions of `‖z 0‖`: between `1 / 2` and `4` they sink from `1`
to `1 / 4`. -/
def modelSlope (t v : ℝ) : ℝ :=
  1 - 3 / 4 * (Real.smoothTransition t * Real.smoothTransition (4 * v - 1) *
    Real.smoothTransition (2 - v / 4))

theorem modelSlope_pos (t v : ℝ) : 0 < modelSlope t v := by
  have h (x : ℝ) := Real.smoothTransition.nonneg x
  have h1 := mul_le_one₀ (mul_le_one₀ (Real.smoothTransition.le_one t) (h (4 * v - 1))
    (Real.smoothTransition.le_one _)) (h (2 - v / 4)) (Real.smoothTransition.le_one _)
  rw [modelSlope]
  linarith

/-- The almost complex structure at the time `t`. -/
def modelStructure (t : ℝ) : EndoField (Fin 3 → ℂ) modelSpace :=
  productStructure 1 (modelSlope t)

/-- The standard tube as a part of the model, where the slope is `ρ`. -/
def modelTube (ρ : ℝ) (z : tube) : modelSpace :=
  ⟨![z.1 0, (z.1 1).re + ρ * (z.1 1).im * Complex.I, (z.1 2).re + ρ * (z.1 2).im * Complex.I],
    fun h => by
      have h1 : ‖z.1 0‖ ∈ Ioo (1 / 2 : ℝ) 4 := z.2.1
      rw [show z.1 0 = 0 from h, norm_zero] at h1
      linarith [h1.1]⟩

/-- The fibres `z 0 = x` with curves with boundary on the third Lagrangian at the time `t`. -/
def modelPoints (t : ℝ) : Set ℝ :=
  {x | x = 1 ∧ 1 / 2 < modelSlope t x ∨ x = 2 ∧ modelSlope t x < 1 / 2 ∨
    0 < x ∧ modelSlope t x = 1 / 2}

/-- The curve with boundary on the third Lagrangian in the fibre `z 0 = x`, for the slope `ρ`: an
annulus, or a disc for `ρ = 1 / 2`. -/
def modelPiece (x ρ : ℝ) : Set modelSpace :=
  {z | z.1 0 = x ∧
    let ζ : Fin 3 → ℂ := fun k => (z.1 k).re + ρ⁻¹ * (z.1 k).im * Complex.I
    ζ 1 ^ 2 + ζ 2 ^ 2 = (4 - (ρ ^ 2)⁻¹ : ℝ) ∧ ‖ζ 1 + Complex.I * ζ 2‖ ^ 2 ≤ |4 - (ρ ^ 2)⁻¹| ∧
      ‖ζ 1 - Complex.I * ζ 2‖ ≤ 2 + ρ⁻¹}

/-- The number of the ring. -/
def modelIndex (p : R3) : Fin 3 :=
  if ‖shadow p‖ < 3 / 4 then 0 else if ‖shadow p‖ < 3 then 1 else 2

/-- The embeddings of the thickened annulus in the three parts of the thickened surface. -/
def modelPart (k : Fin 3) (p : R3) : R3 :=
  !₂[![1 / 4, 1, 4] k * p 0, ![1 / 4, 1, 4] k * p 1, p 2]

/-- A vector field on the three Lagrangians at the time `t`.  It is vertical, but far from the
middle of the first two solid tori also turns round them. -/
def modelField (t : ℝ) (m : thickening modelRegion) : TangentSpace (𝓡 3) m :=
  let w := shadow m.1
  let x := if ‖w‖ < 3 / 4 then 8 * ‖w‖ - 3 else 2 * ‖w‖ - 3
  let ρ := if ‖w‖ < 3 / 4 then 1 else modelSlope t 2
  if ‖w‖ < 3 then vertical + Real.smoothTransition ((m.1 2 ^ 2 + x ^ 2 / (1 - x ^ 2)) / ρ ^ 2 - 2) •
    !₂[-w.im / ‖w‖, w.re / ‖w‖, 0] else vertical

/-- The thickened annulus, squeezed in itself. -/
def squeeze (l : ℝ) (p : R3) : R3 :=
  let w := shadow p
  let x := l * (2 * ‖w‖ - 3)
  let r := (3 + x / √(1 + x ^ 2)) / (2 * ‖w‖)
  !₂[r * w.re, r * w.im, l * p 2 / √(1 + p 2 ^ 2)]

/-- A ring around the middle of the thickened annulus. -/
def ringCurve (R φ : ℝ) : R3 :=
  let x := R * Real.sin φ
  !₂[(3 + x / √(1 + x ^ 2)) / 2, 0, R * Real.cos φ]

/-- The link `L` consists of the link `D`, squeezed by the factor `l`, and a ring around it. -/
def IsRinged (l R : ℝ) (D L : ClosedLink Annulus.region) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ L.1.points = pushPoints (squeeze l) '' D.1.points ∪
    framedPointsOn (ringCurve R) (fun _ => !₂[0, a, b]) univ

end BareCurves
