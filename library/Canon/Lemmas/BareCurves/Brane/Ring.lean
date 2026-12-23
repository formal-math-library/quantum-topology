/-
The part of the threefold over the ring: the shifted conormal in the coordinates of a solid torus.
-/
import Canon.Lemmas.BareCurves.PhaseBrane
import Canon.Lemmas.Homfly.AnnulusStack

/-!
# The shifted conormal as a solid torus

## Main definition

* `BareCurves.ringPoint`: the points over the ring.

## Main results

* `BareCurves.ringPoint_torusCoord`: they have coordinates.
* `BareCurves.phaseBrane_ringPoint`, `BareCurves.conormalPoint_zero`: the threefold in these
  coordinates.
-/

open Homfly (shadow)
open KnotContact Set SkeinCount
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

theorem isOpen_phaseRegion : IsOpen phaseRegion :=
  (isOpen_lt continuous_norm continuous_const).union (isOpen_Ioo.preimage continuous_norm)

theorem mem_thickening_phaseRegion {p : R3} :
    p ∈ thickening phaseRegion ↔ ‖shadow p‖ < 1 / 2 ∨ ‖shadow p‖ ∈ Ioo 1 2 := by
  change shadow p ∈ interior phaseRegion ↔ _
  rw [isOpen_phaseRegion.interior_eq]
  exact Iff.rfl

/-- The distances of the points of the solid torus from the axis. -/
theorem norm_shadow_torusPoint_mem (x : ℝ × ℂ) : ‖shadow (torusPoint x : R3)‖ ∈ Ioo 1 2 := by
  rw [norm_shadow_torusPoint]
  constructor <;> linarith [Real.sigmoid_pos x.2.im, Real.sigmoid_lt_one x.2.im]

/-- The points of the solid torus as points over the ring. -/
def ringPoint (x : ℝ × ℂ) : thickening phaseRegion :=
  ⟨torusPoint x, mem_thickening_phaseRegion.2 (.inr (norm_shadow_torusPoint_mem x))⟩

theorem phasePart_ringPoint (x : ℝ × ℂ) : phasePart (ringPoint x) = 1 :=
  if_neg (by
    have h : ‖shadow (ringPoint x : R3)‖ ∈ Ioo 1 2 := norm_shadow_torusPoint_mem x
    linarith [h.1])

/-- The points over the ring have coordinates. -/
theorem ringPoint_torusCoord (a : ℝ) {m : thickening phaseRegion} (hm : phasePart m ≠ 0) :
    ringPoint (torusCoord a m) = m := by
  have h1 : ‖shadow (m : R3)‖ ∈ Ioo 1 2 := (mem_thickening_phaseRegion.1 m.2).resolve_left fun h =>
    hm (if_pos (h.trans (by norm_num)))
  have h2 : (torusPoint (torusCoord a m) : R3) = m := congrArg Subtype.val
    (torusPoint_torusCoord a ⟨m, Homfly.Annulus.mem_thickening_region.2 h1⟩)
  exact Subtype.ext h2

section Brane

variable {K : SpaceKnot} {b g : ℝ → ℝ} {N N' : ℝ → Space} (h : IsConormalFrame K b g N N')

include h

/-- The points of the shifted conormal. -/
theorem conormalPoint_zero (x : ℝ × ℂ) : conormalPoint K b g N N' 0 0 0 x =
    (K 0 x.1, (g x.1 * x.2.re) • N x.1 + (g x.1 * x.2.im) • N' x.1 +
      (b x.1 / ‖deriv (K 0) x.1‖ ^ 2) • deriv (K 0) x.1) := by
  simp [conormalPoint, inner_add_left, real_inner_smul_left, h.inner_deriv x.1]

/-- The threefold over the ring. -/
theorem phaseBrane_ringPoint (x : ℝ × ℂ) :
    phaseBrane K b g N N' (ringPoint x) = conormalPoint K b g N N' 0 0 0 x := by
  obtain ⟨k, hk⟩ := torusPoint_eq_iff.1 (torusPoint_torusCoord 0 (torusPoint x)).symm
  have h1 {F : Type} {f : ℝ → F} (hf : f.Periodic (2 * Real.pi)) :
      f (x.1 + k * (2 * Real.pi)) = f x.1 := hf.int_mul k x.1
  refine (if_neg (by rw [phasePart_ringPoint]; exact one_ne_zero)).trans
    ((congrArg (conormalPoint K b g N N' 0 0 0) hk).trans ?_)
  rw [conormalPoint_zero h, conormalPoint_zero h]
  have h2 : Function.Periodic (deriv (K 0)) (2 * Real.pi) := fun t => by
    rw [← deriv_comp_add_const, funext (K.periodic 0)]
  simp [h1 h.periodic.1, h1 h.periodic.2, h1 h.periodic_shift.1, h1 h.periodic_shift.2,
    h1 (K.periodic 0), h1 h2]

end Brane

end BareCurves
