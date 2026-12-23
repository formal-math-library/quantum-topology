/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Homfly.GraphBasis.Proofs.Existence.Lift
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The radii of the loops in the standard handlebody

The loops of the spine are circles about the centre of the first hole of the standard handlebody,
one around each number of holes.  The radius across the coupon is a smooth function of the place
on its bases that is nearly constant at the places of the arcs and jumps over the holes between.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.loopRadius`: the radius of a loop.
* `FieldTheoryResults.SurgeryHQFT.loopScale`: the radius across the coupon.
* `FieldTheoryResults.SurgeryHQFT.planePoint`: the point of the plane with a complex coordinate about the
  first hole.

## Main results

* `FieldTheoryResults.SurgeryHQFT.loopScale_place`: the radius at the places of an arc.
* `FieldTheoryResults.SurgeryHQFT.planePoint_mem_flat_of_re_nonpos`: the left half of the band of the radii
  lies in the flat part.
-/

open Set SkeinStructure.GraphBasis
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

/-- The radius of the loop around the first `i + 1` holes. -/
def loopRadius (i : ℕ) : ℝ := 3 * (i : ℝ) + 3 / 2

/-- The radius across the coupon of `g` loops: it grows slowly and by steps between the places of
the arcs. -/
def loopScale (g : ℕ) (v : ℝ) : ℝ :=
  57 / 40 + v / 20 + 14 / 5 * ∑ j ∈ Finset.range (g - 1), Real.smoothTransition (v - (4 * j + 3))

/-- The inner end of the coupon. -/
def innerRadius : ℝ := 57 / 40

/-- The outer end of the coupon of `g` loops. -/
def outerRadius (g : ℕ) : ℝ := 3 * (g : ℝ) - 57 / 40

/-- The point of the plane with the coordinate `w` about the centre of the first hole. -/
def planePoint (w : ℂ) : ℝ × ℝ := (3 + w.re, w.im)

/-- The coordinate of a point of the plane. -/
def planeCoord (q : ℝ × ℝ) : ℂ := ⟨q.1 - 3, q.2⟩

/-- The coordinate of a point with a coordinate. -/
@[simp] theorem planeCoord_planePoint (w : ℂ) : planeCoord (planePoint w) = w := by
  apply Complex.ext <;> simp [planeCoord, planePoint]

/-- The point of a coordinate of a point. -/
@[simp] theorem planePoint_planeCoord (q : ℝ × ℝ) : planePoint (planeCoord q) = q := by
  simp [planeCoord, planePoint]

/-- The point of a coordinate is continuous in it. -/
theorem continuous_planePoint : Continuous planePoint :=
  (continuous_const.add Complex.continuous_re).prodMk Complex.continuous_im

/-- The coordinate is continuous. -/
theorem continuous_planeCoord : Continuous planeCoord := by
  have h : planeCoord = fun q : ℝ × ℝ => ((q.1 - 3 : ℝ) : ℂ) + (q.2 : ℂ) * Complex.I :=
    funext fun q => by apply Complex.ext <;> simp [planeCoord]
  rw [h]
  fun_prop

/-- The radius across the coupon is smooth. -/
theorem contDiff_loopScale (g : ℕ) : ContDiff ℝ ∞ (loopScale g) := by
  unfold loopScale
  refine (contDiff_const.add (contDiff_id.div_const 20)).add (contDiff_const.mul ?_)
  exact ContDiff.sum fun j _ =>
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

/-- The radius grows across the coupon. -/
theorem strictMono_loopScale (g : ℕ) : StrictMono (loopScale g) := fun a b h => by
  have hs : ∑ j ∈ Finset.range (g - 1), Real.smoothTransition (a - (4 * j + 3)) ≤
      ∑ j ∈ Finset.range (g - 1), Real.smoothTransition (b - (4 * j + 3)) :=
    Finset.sum_le_sum fun j _ => Real.smoothTransition.monotone (by linarith)
  unfold loopScale
  linarith

/-- The derivative of the radius is not zero. -/
theorem deriv_loopScale_pos (g : ℕ) (v : ℝ) : 0 < deriv (loopScale g) v := by
  set p : ℝ → ℝ := fun v =>
    14 / 5 * ∑ j ∈ Finset.range (g - 1), Real.smoothTransition (v - (4 * j + 3))
  have hp : ContDiff ℝ ∞ p := contDiff_const.mul (ContDiff.sum fun j _ =>
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  have hm : Monotone p := fun a b h => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ => Real.smoothTransition.monotone (by linarith)) (by norm_num)
  have hd : HasDerivAt (loopScale g) (1 / 20 + deriv p v) v :=
    (((hasDerivAt_id v).div_const 20).const_add (57 / 40)).add
      ((hp.differentiable (by simp)).differentiableAt.hasDerivAt)
  rw [hd.deriv]
  linarith [hm.deriv_nonneg (x := v)]

/-- Over the places of an arc all earlier steps are taken and no later one. -/
theorem loopScale_place {g i : ℕ} (hi : i < g) {v : ℝ} (h₀ : 4 * (i : ℝ) ≤ v)
    (h₁ : v ≤ 4 * (i : ℝ) + 3) : loopScale g v = 57 / 40 + v / 20 + 14 / 5 * i := by
  have hs : ∀ j ∈ Finset.range (g - 1),
      Real.smoothTransition (v - (4 * j + 3)) = if j < i then 1 else 0 := fun j _ => by
    split_ifs with h
    · refine Real.smoothTransition.one_of_one_le ?_
      have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith
    · refine Real.smoothTransition.zero_of_nonpos ?_
      have : (i : ℝ) ≤ j := by exact_mod_cast not_lt.1 h
      linarith
  rw [loopScale, Finset.sum_congr rfl hs, Finset.sum_boole,
    show (Finset.range (g - 1)).filter (fun j => j < i) = Finset.range i by
      ext j; simp; omega]
  simp

/-- The radius in the middle of an arc is that of its loop. -/
theorem loopScale_middle {g i : ℕ} (hi : i < g) :
    loopScale g (4 * (i : ℝ) + 3 / 2) = loopRadius i := by
  rw [loopScale_place hi (by linarith) (by linarith), loopRadius]
  ring

/-- The coupon starts at the inner radius. -/
theorem loopScale_zero {g : ℕ} (hg : 0 < g) : loopScale g 0 = innerRadius := by
  rw [loopScale_place (i := 0) hg (by simp) (by simp)]
  simp [innerRadius]

/-- The coupon ends at the outer radius. -/
theorem loopScale_end {g : ℕ} (hg : 0 < g) : loopScale g (4 * (g : ℝ) - 1) = outerRadius g := by
  obtain ⟨i, rfl⟩ : ∃ i, g = i + 1 := ⟨g - 1, by omega⟩
  rw [loopScale_place (i := i) (by omega) (by push_cast; linarith) (by push_cast; linarith),
    outerRadius]
  push_cast
  ring

/-- The radii across the coupon. -/
theorem loopScale_mem {g : ℕ} (hg : 0 < g) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) (4 * g - 1)) :
    loopScale g v ∈ Icc innerRadius (outerRadius g) := by
  rw [← loopScale_zero hg, ← loopScale_end hg]
  exact ⟨(strictMono_loopScale g).monotone hv.1, (strictMono_loopScale g).monotone hv.2⟩

/-- The loops run between the ends of the coupon. -/
theorem loopRadius_mem {g i : ℕ} (hi : i < g) :
    loopRadius i ∈ Ioo innerRadius (outerRadius g) := by
  have h : (i : ℝ) + 1 ≤ g := by exact_mod_cast hi
  constructor <;> simp only [loopRadius, innerRadius, outerRadius] <;>
    linarith [Nat.cast_nonneg (α := ℝ) i]

/-- The squared distance of a point to a centre. -/
theorem sq_centre_sub (w : ℂ) (j : ℕ) :
    ((planePoint w).1 - centre j) ^ 2 + (planePoint w).2 ^ 2 =
      ‖w‖ ^ 2 - 6 * j * w.re + 9 * (j : ℝ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [planePoint, centre]
  ring

/-- The left half of the band of the radii lies in the flat part. -/
theorem planePoint_mem_flat_of_re_nonpos {g : ℕ} {w : ℂ} (hre : w.re ≤ 0)
    (h₀ : 13 / 10 ≤ ‖w‖) (h₁ : ‖w‖ ≤ outerRadius g + 1 / 10) :
    planePoint w ∈ Model.flat g := by
  refine (mem_flat_iff g).2 ⟨?_, fun j _ => ?_⟩
  · have hw : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    simp only [planePoint]
    have hg : (1 : ℝ) ≤ g := by
      have h1 : (0 : ℝ) < g := by simp only [outerRadius] at h₁; linarith
      exact_mod_cast Nat.cast_pos.1 h1
    simp only [outerRadius] at h₁
    nlinarith [norm_nonneg w]
  · rw [sq_centre_sub]
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith [mul_nonneg hj (neg_nonneg.2 hre)]

/-- The circles of the radii near a loop lie in the flat part. -/
theorem planePoint_mem_flat_of_near {g i : ℕ} (hi : i < g) {w : ℂ}
    (hw : |‖w‖ - loopRadius i| ≤ 1 / 30) : planePoint w ∈ Model.flat g := by
  rw [abs_le, loopRadius] at hw
  have hre := abs_le.1 (Complex.abs_re_le_norm w)
  have hig : (i : ℝ) + 1 ≤ g := by exact_mod_cast hi
  refine (mem_flat_iff g).2 ⟨?_, fun j _ => ?_⟩
  · have hw' : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    simp only [planePoint]
    nlinarith [norm_nonneg w]
  · rw [sq_centre_sub]
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h2 : (3 * (j : ℝ) - ‖w‖) ^ 2 ≥ (3 / 2 - 1 / 30) ^ 2 := by
      rcases le_or_gt j i with h | h
      · have : (j : ℝ) ≤ i := by exact_mod_cast h
        nlinarith
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hre.2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hj)]

end FieldTheoryResults.SurgeryHQFT

end
