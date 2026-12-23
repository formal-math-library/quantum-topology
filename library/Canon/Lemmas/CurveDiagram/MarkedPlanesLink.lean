/-
The arcs and loops of the plane with two marks, as subsets of the plane.
-/
import Canon.Lemmas.CurveDiagram.MarkedPlanes
import Canon.Lemmas.MarkedSurface.CircleDiagram
import Canon.Lemmas.MarkedSurface.IrreducibleDiagrams
import Canon.MarkedSurface.Lamination

/-!
# The curves of the plane with two marks as subsets of the plane

The library has a second formalisation of diagrams on a marked surface, in which a diagram is
the subset of the surface that its curves cover (`MarkedSurface.IsIrreducible`,
`MarkedSurface.IsIntegerLamination`). This file computes the subsets covered by the unit arc,
the pair loop and the mark loop of the plane with the marks `0` and `1`, and shows what the
second formalisation says about them: the segment from `0` to `1` and the circle of radius `2`
are irreducible, the circle of radius `1 / 4` is not, and the segment with a positive weight is
an integer lamination.
-/

open Set Topology
open scoped Manifold

namespace CurveDiagram

/-- The unit arc covers the segment from `0` to `1`. -/
theorem support_unitArc : unitArc.support = segment ℝ (0 : ℂ) 1 := by
  ext z
  rw [mem_support_unitArc, MarkedSurface.mem_segment_iff_coord zero_ne_one]
  simp

/-- The pair loop covers the circle of radius `2` about `0`. -/
theorem support_pairLoop : pairLoop.support = Metric.sphere (0 : ℂ) 2 := by
  ext z
  rw [mem_support_pairLoop, mem_sphere_zero_iff_norm]

/-- The mark loop covers the circle of radius `1 / 4` about `0`. -/
theorem support_markLoop : markLoop.support = Metric.sphere (0 : ℂ) (1 / 4) := by
  ext z
  rw [mem_support_markLoop, mem_sphere_zero_iff_norm]

/-- Multiplication by a positive real number `r` carries the unit circle to the circle of
radius `r`. -/
theorem image_mulLeft_sphere {r : ℝ} (hr : 0 < r) :
    (Homeomorph.mulLeft₀ (r : ℂ) (Complex.ofReal_ne_zero.2 hr.ne')) '' Metric.sphere (0 : ℂ) 1 =
      Metric.sphere (0 : ℂ) r := by
  ext z
  simp only [mem_image, mem_sphere_zero_iff_norm, Homeomorph.coe_mulLeft₀]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [norm_mul, hw, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  · intro hz
    refine ⟨z / r, ?_, mul_div_cancel₀ z (Complex.ofReal_ne_zero.2 hr.ne')⟩
    rw [norm_div, hz, Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne']

/-- The segment that the unit arc covers is an irreducible diagram of the plane with the marks
`0` and `1`, in the sense of `MarkedSurface.IsIrreducible`. -/
theorem isIrreducible_support_unitArc :
    MarkedSurface.IsIrreducible (↑({0, 1} : Finset ℂ)) unitArc.support := by
  rw [support_unitArc, Finset.coe_pair]
  exact MarkedSurface.isIrreducible_segment zero_ne_one (by simp) (by simp) fun _ hm _ ↦ hm

/-- The circle that the pair loop covers is an irreducible diagram of the plane with the marks
`0` and `1`, in the sense of `MarkedSurface.IsIrreducible`: it is the image under `z ↦ 2 z` of
the unit circle, which has the two marks `0` and `1 / 2` inside. -/
theorem isIrreducible_support_pairLoop :
    MarkedSurface.IsIrreducible (↑({0, 1} : Finset ℂ)) pairLoop.support := by
  have hM : ({0, 1 / 2} : Set ℂ) ∩ Metric.sphere (0 : ℂ) 1 = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro z ⟨rfl | rfl, hz⟩
    · norm_num at hz
    · norm_num at hz
  have h := (MarkedSurface.isIrreducible_unit_circle hM (a := 0) (b := 1 / 2) (by norm_num)
    ⟨by norm_num, Or.inl rfl⟩ ⟨by norm_num, Or.inr rfl⟩).image
    (Homeomorph.mulLeft₀ ((2 : ℝ) : ℂ) (Complex.ofReal_ne_zero.2 two_ne_zero))
  rw [image_mulLeft_sphere two_pos] at h
  rw [support_pairLoop, Finset.coe_pair]
  convert h using 1
  rw [image_pair]
  norm_num

/-- The circle that the mark loop covers is not an irreducible diagram of the plane with the
marks `0` and `1`, in the sense of `MarkedSurface.IsIrreducible`: it is the image under
`z ↦ z / 4` of the unit circle, which bounds a disc with the one mark `0`. -/
theorem not_isIrreducible_support_markLoop :
    ¬ MarkedSurface.IsIrreducible (↑({0, 1} : Finset ℂ)) markLoop.support := fun h ↦ by
  have hM : ({0, 4} : Set ℂ) ∩ Metric.sphere (0 : ℂ) 1 = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro z ⟨rfl | rfl, hz⟩
    · norm_num at hz
    · norm_num at hz
  have h4 : (0 : ℝ) < 4 := by norm_num
  have h' := h.image (Homeomorph.mulLeft₀ ((4 : ℝ) : ℂ) (Complex.ofReal_ne_zero.2 h4.ne'))
  rw [support_markLoop, Finset.coe_pair, image_pair] at h'
  have h1 : (Homeomorph.mulLeft₀ ((4 : ℝ) : ℂ) (Complex.ofReal_ne_zero.2 h4.ne')) ''
      Metric.sphere (0 : ℂ) (1 / 4) = Metric.sphere (0 : ℂ) 1 := by
    ext z
    simp only [mem_image, mem_sphere_zero_iff_norm, Homeomorph.coe_mulLeft₀]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [norm_mul, hw, Complex.norm_real]
      norm_num
    · intro hz
      refine ⟨z / 4, ?_, by push_cast; ring⟩
      rw [norm_div, hz]
      norm_num
  rw [h1] at h'
  have h2 : MarkedSurface.IsIrreducible ({0, 4} : Set ℂ) (Metric.sphere (0 : ℂ) 1) := by
    convert h' using 2
    · simp
    · norm_num
  refine h2.2.2.2.1 ∅ 0 ((MarkedSurface.isLoopRemoval_unit_circle_iff hM).2 ⟨rfl, ?_⟩)
  ext z
  constructor
  · rintro rfl
    exact ⟨by simp, Or.inl rfl⟩
  · rintro ⟨hz, rfl | rfl⟩
    · rfl
    · norm_num at hz

/-- The segment that the unit arc covers, with a positive weight, is an integer lamination of
the plane with the marks `0` and `1`, in the sense of `MarkedSurface.IsIntegerLamination`. -/
theorem isIntegerLamination_single_support_unitArc {n : ℕ} (hn : n ≠ 0) :
    MarkedSurface.IsIntegerLamination (↑({0, 1} : Finset ℂ))
      (Finsupp.single unitArc.support n) := by
  rw [MarkedSurface.IsIntegerLamination, Finsupp.support_single _ hn]
  refine ⟨fun C hC ↦ ?_, fun C hC C' hC' hne ↦ ?_⟩
  · rw [Finset.mem_singleton.1 hC]
    refine ⟨isIrreducible_support_unitArc, ?_⟩
    rw [support_unitArc, Finset.coe_pair]
    exact MarkedSurface.isConnected_segment_diff zero_ne_one (fun _ hm _ ↦ hm) (by simp)
      (by simp)
  · rw [Finset.mem_singleton.1 hC, Finset.mem_singleton.1 hC'] at hne
    exact absurd rfl hne

end CurveDiagram
