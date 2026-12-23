/-
The planes of hairpins over the arms, read back into the boxes of edges.
-/
import Canon.Bridge.Proofs.Clasper.Model.BackEdge
import Canon.Bridge.Proofs.Clasper.Model.PlaneArm

/-!
# The plane of a hairpin over an arm, read by an edge

Over the arm of a constituent the plane of a hairpin lies over the strip of its slot at the height
`Clasper.ModelBridge.armRise`.  Where the box around the band begins, the map back to the box of
the edge reads it as the plane of the hairpin of the edge.

## Main results

* `Clasper.ModelBridge.armForm`: the points over a strip at that height.
* `Clasper.ModelBridge.nodeMap_plane_armForm`, `endMap_plane_armForm`: the plane has this form.
* `Clasper.ModelBridge.endRead_armForm`: its reading.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Clasper.ModelBridge

open Canon.UnknotTube (V)
open Canon.Clasper (Constituent edgeTurn)
open Canon.ClaspModel (clamp clamp_props)

/-- The point over the position `u` in a slot and `y` across it, in units of `breadth`, at the
height of the plane of the hairpin of an arm. -/
def armForm (k : Constituent) (u y : ℝ) : ℝ × ℂ := (armRise k u y / 100, ⟨u, breadth * y⟩)

/-- The plane of a hairpin beside a node has the form of the arm. -/
theorem nodeMap_plane_armForm {a b : ℝ} (ha : 0 ≤ a) (hb : b < 103 / 50) :
    nodeMap (planePoint a b) = armForm .node (reach * nodeU (sideAlong a b)) (squeeze b) := by
  rw [nodeMap_plane_side ha hb]
  simp only [armForm, armRise, armLift, armSlope, if_true, mul_div_cancel_left₀ _ reach_pos.ne',
    nodeX_props.2.1, sideAlong]
  refine Prod.ext ?_ rfl
  simp only
  ring

/-- The plane of a hairpin at a leaf or disk-leaf has the form of the arm. -/
theorem endMap_plane_armForm {k : Constituent} (hk : k ≠ .node) {a b : ℝ} (ha : -8 / 5 ≤ a) :
    endMap (planePoint a b) = armForm k (endU a) (squeeze b) := by
  have hz0 : squeeze 0 = 0 := squeeze_eq_self (by norm_num)
  refine Prod.ext ?_ (endMap_plane a b)
  rw [← endUExt_eq ha]
  simp [armForm, armRise, armLift, armSlope, hk, endMap, endStages, planePoint, hz0, endX_props.2.1]
  ring

/-- Over the outer part of an arm the first half of an edge reads the plane of the hairpin as its
own plane. -/
theorem halfBack_armForm (k : Constituent) {u y : ℝ} (hu : u ≤ 851 / 400) :
    halfBack k (planeChart.symm (armForm k u y)) = !₂[armRun u - 10, settle y, 0] := by
  have hb : breadth ≠ 0 := by norm_num [breadth]
  have hx : edgeX u ≤ -7 / 2 := by
    have e : edgeU (-7 / 2) = 429 / 200 + (-7 / 2) / 200 := edgeU_eq_outer (by norm_num)
    have := strictMono_edgeX.monotone (show u ≤ edgeU (-7 / 2) by rw [e]; linarith)
    rwa [edgeX_props.2.1] at this
  have l0 : tilt (edgeX u) = 0 := step_eq_zero (by norm_num) hx
  have o : ownScale (edgeX u) = breadth := by
    simp [ownScale,
      mix_eq_left (by norm_num : (-13 / 100 : ℝ) < -1 / 8) (by linarith : edgeX u ≤ -13 / 100), l0]
  have hs0 : settle 0 = 0 := settle_eq_self (by norm_num)
  ext i
  fin_cases i
  · simp [halfBack_zero, planeChart, armForm]
  all_goals
    simp [halfBack, halfSettle, halfUnscale, halfSolve, solveHeight, planeChart, armForm, l0, o, hb,
      hs0]

/-- **The box around the band reads the planes of the hairpins over the arms as planes of hairpins
of the edge.** -/
theorem endRead_armForm (β : Bool) (k₀ k₁ : Constituent) (s₀ s₁ : Bool) {u y : ℝ}
    (hu : u ≤ 851 / 400) :
    endRead β k₀ k₁ s₀ s₁ (armForm (if β then k₁ else k₀) u y) = edgeTurn β !₂[10 - armRun u,
      (if β then twistSign s₀ * twistSign (s₀ == s₁) else twistSign s₀) * settle y, 0] := by
  cases β
  · have h : planeChart.symm (armForm k₀ u y) 0 ≤ 13 / 5 := by
      simp [planeChart, armForm]; linarith
    simp only [Bool.false_eq_true, if_false, endRead, edgeBack, h, if_true,
      halfBack_armForm k₀ hu]
    ext i
    fin_cases i <;> simp [sideTurn, edgeTurn]
  · have e : planeChart.symm (stdFlip (s₀ == s₁) (armForm k₁ u y)) =
        planeFlip (s₀ == s₁) (planeChart.symm (armForm k₁ u y)) := by
      rw [ContinuousLinearEquiv.symm_apply_eq, planeChart_planeFlip,
        ContinuousLinearEquiv.apply_symm_apply]
    have h : ¬ planeFlip (s₀ == s₁) (planeChart.symm (armForm k₁ u y)) 0 ≤ 13 / 5 := by
      simp [planeFlip, planeChart, armForm]; linarith
    simp only [if_true, endRead, e, edgeBack, h, if_false, planeFlip_planeFlip,
      halfBack_armForm k₁ hu]
    ext i
    fin_cases i <;> simp [sideTurn, boxFlip, edgeTurn]
    ring

end Clasper.ModelBridge
