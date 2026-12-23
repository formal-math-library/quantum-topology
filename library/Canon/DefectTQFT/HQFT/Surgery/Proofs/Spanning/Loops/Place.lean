/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.Loops.Space

/-!
# Cylindrical coordinates about the first hole, in the cube

The loops and the sector of their coupon are boxes in cylindrical coordinates about the first hole
of the standard handlebody.  Here these coordinates are read in the cube.

## Main definitions

* `ShortProofs.SurgeryHQFT.loopPlace`: the point of the cube at a height, a radius and an angle.
* `ShortProofs.SurgeryHQFT.loopArcs`: the coloured arcs of the loops outside the sector.
* `ShortProofs.SurgeryHQFT.loopSquare`: the square of the coupon.

## Main results

* `ShortProofs.SurgeryHQFT.loopPlace_eq_iff`: when two such points agree.
* `ShortProofs.SurgeryHQFT.det3_fderiv_loopPlace_pos`: the coordinates keep the orientation.
* `ShortProofs.SurgeryHQFT.toCube_couponSpace`: the coupon of the loops in these coordinates.
-/

open scoped ContDiff
open Set DGGPR.Spanning RibbonGraphB FieldTheoryResults.SurgeryHQFT SkeinStructure.GraphBasis

noncomputable section

universe u

namespace ShortProofs.SurgeryHQFT

/-- The point at the height `p.1`, the radius `p.2.1` and the angle `p.2.2` about the first hole,
in space. -/
def polarSpace (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (3 + p.2.1 * Real.cos p.2.2, p.2.1 * Real.sin p.2.2, p.1)

/-- The point at the height `p.1`, the radius `p.2.1` and the angle `p.2.2` about the first hole,
in the cube. -/
def loopPlace (g : ℕ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  toCube g (polarSpace p)

/-- The coloured arcs of the loops outside the sector of the coupon, upwards in the angle and
framed across the middle plane. -/
def loopArcs {C : Type u} (g : ℕ) (a : Fin g → C) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ i : Fin g, ∃ φ ∈ Icc (-(3 * Real.pi / 4)) (3 * Real.pi / 4),
    ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), ∃ ε : ℝ,
      z = (loopPlace g (0, loopRadius i, φ),
        α • fderiv ℝ (loopPlace g) (0, loopRadius i, φ) (0, 0, 1),
        β • fderiv ℝ (loopPlace g) (0, loopRadius i, φ) (1, 0, 0) +
          ε • fderiv ℝ (loopPlace g) (0, loopRadius i, φ) (0, 0, 1), a i)}

/-- The square of the coupon of the loops, in the cube. -/
def loopSquare (g : ℕ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  loopPlace g (0, loopScale g ((4 * (g : ℝ) - 1) * q.1), 3 * Real.pi / 4 + Real.pi / 2 * q.2)

/-- The coordinates are smooth. -/
theorem contDiff_polarSpace : ContDiff ℝ ∞ polarSpace := by
  unfold polarSpace
  fun_prop

/-- The coordinates in the cube are smooth. -/
theorem contDiff_loopPlace (g : ℕ) : ContDiff ℝ ∞ (loopPlace g) :=
  (contDiff_toCube g).comp contDiff_polarSpace

/-- Carried back from the cube a point has its coordinates in space. -/
theorem cubeShear_loopPlace (g : ℕ) (p : ℝ × ℝ × ℝ) :
    cubeShear g (loopPlace g p) = polarSpace p :=
  cubeShear_toCube g _

/-- At positive radii two points agree exactly where the heights, the radii and the angles up to
turns agree. -/
theorem loopPlace_eq_iff {g : ℕ} {p q : ℝ × ℝ × ℝ} (hp : 0 < p.2.1) (hq : 0 < q.2.1) :
    loopPlace g p = loopPlace g q ↔
      p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ ∃ m : ℤ, p.2.2 = q.2.2 + m * (2 * Real.pi) := by
  rw [loopPlace, loopPlace, (injective_toCube g).eq_iff]
  constructor
  · intro h
    simp only [polarSpace, Prod.mk.injEq, add_right_inj] at h
    obtain ⟨h₁, h₂, h₃⟩ := h
    have hc : Braid.ClosedBraid.cyl (p.2.1, (0 : ℝ)) p.2.2 =
        Braid.ClosedBraid.cyl (q.2.1, (0 : ℝ)) q.2.2 := by
      ext i
      fin_cases i <;> simp [Braid.ClosedBraid.cyl, h₁, h₂]
    obtain ⟨e₁, m, hm⟩ := Braid.ClosedBraid.cyl_eq_cyl (p := (p.2.1, (0 : ℝ)))
      (p' := (q.2.1, (0 : ℝ))) hp hq hc
    exact ⟨h₃, (Prod.ext_iff.1 e₁).1, m, by linarith⟩
  · rintro ⟨h₁, h₂, m, h₃⟩
    simp only [polarSpace, h₁, h₂, h₃, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- The coordinates keep the orientation at positive radii. -/
theorem det3_fderiv_loopPlace_pos (g : ℕ) {p : ℝ × ℝ × ℝ} (hp : 0 < p.2.1) :
    0 < det3 (fderiv ℝ (loopPlace g) p (1, 0, 0)) (fderiv ℝ (loopPlace g) p (0, 1, 0))
      (fderiv ℝ (loopPlace g) p (0, 0, 1)) := by
  let π₁ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let π₂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let π₃ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have h₁ : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.2.1) π₂ p := π₂.hasFDerivAt
  have h₂ : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.2.2) π₃ p := π₃.hasFDerivAt
  have h₀ : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.1) π₁ p := π₁.hasFDerivAt
  have hd : HasFDerivAt (loopPlace g) _ p :=
    (((((h₁.mul h₂.cos).const_add 3).mul_const (2 * halfSide g)⁻¹).add_const (1 / 2)).prodMk
      ((((h₁.mul h₂.sin).mul_const (2 * halfSide g)⁻¹).add_const (1 / 2)).prodMk
        ((h₀.mul_const (2 * sheetHeight g)⁻¹).add_const (1 / 2))))
  rw [hd.fderiv]
  simp [det3, π₁, π₂, π₃]
  have hH := sheetHeight_pos g
  have hS := halfSide_pos g
  have := Real.cos_sq_add_sin_sq p.2.2
  calc (0 : ℝ) < p.2.1 / (2 * halfSide g) / (2 * halfSide g) / (2 * sheetHeight g) := by
        positivity
    _ = _ := by
      field_simp
      linear_combination (-(1 : ℝ)) * this

/-- The square of the coupon of the loops, read in the cube. -/
theorem toCube_couponSpace (g : ℕ) (q : ℝ × ℝ) :
    toCube g (couponSpace g (q.1, q.2, 0)) = loopSquare g q := by
  simp [loopSquare, loopPlace, polarSpace, couponSpace, loopBox]

end ShortProofs.SurgeryHQFT

end
