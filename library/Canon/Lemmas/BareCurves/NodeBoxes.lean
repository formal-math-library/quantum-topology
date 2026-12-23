/-
Lemmas only: parts of a link near a node.
-/
import Canon.Lemmas.BareCurves.SkeinValue

/-!
# Links near a node

The boundary of a curve with a band is a hyperbola near the node, and the boundary of a curve with a
hole is a circle there.  They are seen in coordinates of three-space.

## Main definitions

* `BareCurves.IsNodeBox`: coordinates of three-space on a cube.
* `BareCurves.nodeCrossing`, `BareCurves.nodeSmoothing`: two strands that follow the hyperbola
  outside, and cross in the middle, and the hyperbola.

This file contains definitions for lemmas only.
-/

open Filter Homfly Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The cube with the side `16` about the origin. -/
def nodeCube : Set R3 :=
  {p | ∀ k, |p k| < 8}

/-- The map `ψ` parametrises a part of `O` by the cube `nodeCube`. It preserves the orientation if
`e = 1`, and reverses it if `e = -1`. -/
structure IsNodeBox (e : ℤˣ) (O : Set R3) (ψ : R3 → R3) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ ψ nodeCube
  det_pos : ∀ p ∈ nodeCube, 0 < (e : ℝ) * (fderiv ℝ ψ p).det
  injOn : InjOn ψ nodeCube
  mapsTo : MapsTo ψ nodeCube O

/-- A smooth function that is `1` on `[-1/2, 1/2]` and `0` outside `[-3/4, 3/4]`. -/
def nodeCut (a : ℝ) : ℝ :=
  Real.smoothTransition (2 - 4 * a ^ 2)

/-- A strand along the first axis: for `1 ≤ |a|` it runs on the hyperbola `x * y = -r`, and in the
middle it passes the origin at the height `h`. -/
def firstStrand (r h a : ℝ) : R3 :=
  !₂[a, -r * (1 - nodeCut a) / a, h * nodeCut a]

/-- The same strand along the second axis. -/
def secondStrand (r h a : ℝ) : R3 :=
  !₂[-r * (1 - nodeCut a) / a, a, h * nodeCut a]

/-- The two strands, the first one at the height `h` and the second one at the height `-h`. -/
def nodeCrossing (r h : ℝ) : Set (R3 × R3 × R3) :=
  framedPointsOn (firstStrand r h) (fun _ => vertical) (Ioo (-8) 8) ∪
    framedPointsOn (secondStrand r (-h)) (fun _ => vertical) (Ioo (-8) 8)

/-- The hyperbola `x * y = -r` in the cube. -/
def nodeSmoothing (r : ℝ) : Set (R3 × R3 × R3) :=
  framedPointsOn (fun a => !₂[a, -r / a, 0]) (fun _ => vertical) {a | r / 8 < |a| ∧ |a| < 8}

/-- The circle with the radius `r` about the origin. -/
def nodeCircle (e : ℤˣ) (r : ℝ) : Set (R3 × R3 × R3) :=
  framedPointsOn (fun t => !₂[r * Real.cos t, r * Real.sin (e * t), 0]) (fun _ => vertical) univ

/-! ### The strands are smooth -/

/-- The cut-off function is smooth. -/
theorem contDiff_nodeCut : ContDiff ℝ ∞ nodeCut :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))

/-- It is `1` in the middle. -/
theorem nodeCut_of_abs_le {a : ℝ} (h : |a| ≤ 1 / 2) : nodeCut a = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs a, abs_nonneg a])

/-- It is `0` outside. -/
theorem nodeCut_of_le_abs {a : ℝ} (h : 3 / 4 ≤ |a|) : nodeCut a = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs a, abs_nonneg a])

/-- The function `1 / a`, cut off near zero, is smooth. -/
theorem contDiff_nodeCut_div : ContDiff ℝ ∞ fun a => (1 - nodeCut a) / a :=
  contDiff_iff_contDiffAt.2 fun a => by
    rcases eq_or_ne a 0 with rfl | ha
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const
        (show |(0 : ℝ)| < 1 / 2 by norm_num)] with b hb
      rw [nodeCut_of_abs_le hb.le, sub_self, zero_div]
    · exact (contDiff_const.sub contDiff_nodeCut).contDiffAt.div contDiffAt_id ha

/-- The first strand is a smooth function of all its arguments. -/
theorem contDiff_firstStrand :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => firstStrand q.1 q.2.1 q.2.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (1 - nodeCut q.2.2) / q.2.2 :=
    contDiff_nodeCut_div.comp (contDiff_snd.comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => nodeCut q.2.2 :=
    contDiff_nodeCut.comp (contDiff_snd.comp contDiff_snd)
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  · exact contDiff_snd.comp contDiff_snd
  · show ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => -q.1 * (1 - nodeCut q.2.2) / q.2.2
    simpa only [mul_div_assoc] using contDiff_fst.neg.mul h1
  · exact (contDiff_fst.comp contDiff_snd).mul h2

/-- The second strand is a smooth function of all its arguments. -/
theorem contDiff_secondStrand :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => secondStrand q.1 q.2.1 q.2.2 := by
  have h := contDiff_euclidean.1 contDiff_firstStrand
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  exacts [h 1, h 0, h 2]

/-- Away from the node the first strand is the hyperbola. -/
theorem firstStrand_of_le_abs {r h a : ℝ} (ha : 3 / 4 ≤ |a|) :
    firstStrand r h a = !₂[a, -r / a, 0] := by
  simp [firstStrand, nodeCut_of_le_abs ha]

/-- Away from the node the second strand is the hyperbola. -/
theorem secondStrand_of_le_abs {r h a : ℝ} (ha : 3 / 4 ≤ |a|) :
    secondStrand r h a = !₂[-r / a, a, 0] := by
  simp [secondStrand, nodeCut_of_le_abs ha]

end BareCurves
