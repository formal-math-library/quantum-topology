/-
Flat discs in vertical planes.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Knot.Isotopy

/-!
# Flat discs in vertical planes

The flat discs inside of the ellipses in `ℝ³` with a horizontal and a vertical half axis.

## Main definition and results

* `Diagram.vertDisc`: such a disc.
* `Diagram.hasFDerivAt_vertDisc`: its tangent vectors.
* `Diagram.vertDisc_injective`: it is embedded, if the half axes do not vanish.
* `Diagram.mem_image_vertDisc`: it contains the points between its lowest and its highest point.
* `Diagram.unknot_eq_vertDisc`, `Diagram.ncard_unknot_inter`: the points of the unit circle on flat
  discs over the `x`-axis.
-/

open Metric
open scoped ContDiff

noncomputable section

namespace Diagram

/-- The linear part of a flat disc in a vertical plane with the half axes `u` and `r`. -/
def vertDiscL (u : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Complex.reCLM.smulRight !₂[u 0, u 1, 0] + Complex.imCLM.smulRight !₂[0, 0, r]

/-- The flat disc in a vertical plane over `p` with the half axes `u` and `r` and the centre at the
height `c`, as the image of the unit disc. -/
def vertDisc (p u : EuclideanSpace ℝ (Fin 2)) (c r : ℝ) (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, p 1, c] + vertDiscL u r z

variable {p u : EuclideanSpace ℝ (Fin 2)} {c r : ℝ} {z : ℂ}

/-- The vertical projection of a tangent vector of a flat disc. -/
theorem vertProj_vertDiscL : vertProj (vertDiscL u r z) = z.re • u := by
  ext k
  fin_cases k <;> simp [vertProj, vertDiscL]

/-- The height of a tangent vector of a flat disc. -/
theorem vertDiscL_apply_two : vertDiscL u r z 2 = z.im * r := by
  simp [vertDiscL]

/-- The vertical projection of a point of a flat disc. -/
theorem vertProj_vertDisc : vertProj (vertDisc p u c r z) = p + z.re • u := by
  rw [← vertProj_vertDiscL (r := r)]
  ext k
  fin_cases k <;> simp [vertProj, vertDisc]

/-- The height of a point of a flat disc. -/
theorem vertDisc_apply_two : vertDisc p u c r z 2 = c + z.im * r := by
  rw [← vertDiscL_apply_two (u := u)]
  simp [vertDisc]

/-- The derivative of the parametrisation of a flat disc. -/
theorem hasFDerivAt_vertDisc : HasFDerivAt (vertDisc p u c r) (vertDiscL u r) z :=
  (vertDiscL u r).hasFDerivAt.const_add _

/-- The parametrisation of a flat disc is smooth. -/
theorem contDiff_vertDisc : ContDiff ℝ ∞ (vertDisc p u c r) :=
  contDiff_const.add (vertDiscL u r).contDiff

/-- Two half axes that do not vanish span a plane. -/
theorem vertDiscL_injective (hu : u ≠ 0) (hr : r ≠ 0) : Function.Injective (vertDiscL u r) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  have h1 : z.re • u = 0 := by
    rw [← vertProj_vertDiscL (r := r), hz]
    simp [vertProj]
  have h2 : z.im * r = 0 := by
    rw [← vertDiscL_apply_two (u := u), hz, PiLp.zero_apply]
  exact Complex.ext ((smul_eq_zero.1 h1).resolve_right hu) ((mul_eq_zero.1 h2).resolve_right hr)

/-- A flat disc with half axes that do not vanish is embedded. -/
theorem vertDisc_injective (hu : u ≠ 0) (hr : r ≠ 0) : Function.Injective (vertDisc p u c r) :=
  (add_right_injective _).comp (vertDiscL_injective hu hr)

/-- A flat disc contains the points of its vertical axis. -/
theorem mem_image_vertDisc {x : EuclideanSpace ℝ (Fin 3)} (hr : 0 < r) (hx : vertProj x = p)
    (h : |x 2 - c| ≤ r) : x ∈ vertDisc p u c r '' closedBall 0 1 := by
  refine ⟨((x 2 - c) / r : ℝ) * Complex.I, ?_, eq_of_vertProj_eq_of_apply_two_eq ?_ ?_⟩
  · rwa [mem_closedBall_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_of_pos hr, div_le_one hr]
  · simp [vertProj_vertDisc, hx]
  · simp [vertDisc_apply_two, hr.ne']

/-- The points of the unit circle on a flat disc over the `x`-axis. -/
theorem unknot_eq_vertDisc {i : Fin 1} {t a b : ℝ}
    (h : Knot.unknot i t = vertDisc !₂[a, 0] !₂[b, 0] 0 1 z) :
    Real.cos t = a + z.re * b ∧ Real.sin t = 0 ∧ z.im = 0 := by
  have h0 := congrArg (fun x => x 0) h
  have h1 := congrArg (fun x => x 1) h
  have h2 := congrArg (fun x => x 2) h
  simp [vertDisc, vertDiscL, Knot.unknot, Knot.unknotCurve] at h0 h1 h2
  exact ⟨h0, h1, h2.symm⟩

/-- The unit circle meets the vertical plane over the `x`-axis in two points. -/
theorem ncard_unknot_inter {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : ∀ x ∈ S, x 1 = 0)
    (h : !₂[1, 0, 0] ∈ S) (h' : !₂[-1, 0, 0] ∈ S) : (Knot.unknot.carrier ∩ S).ncard = 2 := by
  have hpt (i t) : Knot.unknot i t = !₂[Real.cos t, Real.sin t, 0] := rfl
  refine Set.ncard_eq_two.2 ⟨!₂[1, 0, 0], !₂[-1, 0, 0], fun h0 => ?_, Set.Subset.antisymm ?_ ?_⟩
  · have := congrArg (fun x => x 0) h0
    norm_num at this
  · rintro _ ⟨hx, hxS⟩
    obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hx
    have h1 : Real.sin t = 0 := hS _ hxS
    rw [hpt, h1]
    rcases Real.sin_eq_zero_iff_cos_eq.1 h1 with h2 | h2 <;> simp [h2]
  · refine Set.pair_subset ⟨?_, h⟩ ⟨?_, h'⟩
    · simpa [hpt] using Knot.unknot.apply_mem_carrier 0 0
    · simpa [hpt] using Knot.unknot.apply_mem_carrier 0 Real.pi

end Diagram
