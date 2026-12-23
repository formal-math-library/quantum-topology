/-
The plane of a hairpin under the maps of the box models into star charts.
-/
import Canon.Bridge.Proofs.Clasper.Model.Edge

/-!
# The plane of a hairpin in the star charts

The plane of the hairpins of half an edge is made of the plane `c = 0` at the constituent and of
the plane of the edge beyond the joint, with the coordinate `10 - a` along it.  The map
`Clasper.ModelBridge.planeArm` puts the two maps together on the coordinates `(a, b)`; it does not
see the twist of the edge.

## Main results

* `Clasper.ModelBridge.edgeMap_boxFlip`: the map of an edge commutes with its half turns.
* `Clasper.ModelBridge.edgeMap_plane_eq`: the plane at an edge.
* `Clasper.ModelBridge.nodeMap_plane_centre`, `nodeMap_plane_side`: formulas for the plane at
a node.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Clasper.ModelBridge

open Canon.UnknotTube (V)
open Canon.Clasper (nodeTurn edgeTurn)
open Canon.ClaspModel (clamp clamp_props)

/-- The point of the plane of a hairpin with coordinates `(a, b)`. -/
def planePoint (a b : ℝ) : V := !₂[a, b, 0]

/-- The plane of the hairpins of half an edge: at the constituent up to `a = 5`, then at the
edge. -/
def planeArm (arm : V → ℝ × ℂ) (x : ℝ × ℝ) : ℝ × ℂ :=
  if x.1 ≤ 5 then arm (planePoint x.1 x.2)
  else planeChart (halfStages (planePoint (x.1 - 10) x.2))

/-- A map of the box of a constituent that is the standard one on the far part of the first arm. -/
def IsArmMap (arm : V → ℝ × ℂ) : Prop :=
  ContDiff ℝ ∞ arm ∧
    ∀ p : V, 5 / 2 ≤ p 0 → p 1 < 103 / 50 → p 2 < 103 / 50 → arm p = armPoint p

theorem isArmMap_nodeMap : IsArmMap nodeMap :=
  ⟨contDiff_nodeMap, fun _ h0 h1 h2 => nodeMap_arm h0 h1 h2⟩

theorem isArmMap_endMap : IsArmMap endMap :=
  ⟨contDiff_endMap, fun _ h0 _ _ => endMap_arm (by linarith)⟩

theorem contDiff_planePoint : ContDiff ℝ ∞ fun x : ℝ × ℝ => planePoint x.1 x.2 := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp only [planePoint]
  · simpa using contDiff_fst
  · simpa using contDiff_snd
  · simpa using contDiff_const

/-- On the joint the two parts of the plane agree. -/
theorem planeArm_joint {arm : V → ℝ × ℂ} (harm : IsArmMap arm) {a b : ℝ} (h1 : 39 / 10 ≤ a)
    (h2 : a ≤ 13 / 2) (hb : b < 103 / 50) :
    arm (planePoint a b) = planeChart (halfStages (planePoint (a - 10) b)) := by
  rw [harm.2 _ (by simp [planePoint]; linarith) (by simpa [planePoint] using hb)
    (by simp [planePoint]), halfStages_arm (by simp [planePoint]; linarith)
    (by simp [planePoint]; linarith)]
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [armPoint, planePoint] <;> ring

theorem planeArm_eq_edge {arm : V → ℝ × ℂ} (harm : IsArmMap arm) {a b : ℝ} (h1 : 39 / 10 ≤ a)
    (hb : b < 103 / 50) :
    planeArm arm (a, b) = planeChart (halfStages (planePoint (a - 10) b)) := by
  by_cases h : a ≤ 5
  · simp only [planeArm, h, if_true]
    exact planeArm_joint harm h1 (by linarith) hb
  · simp [planeArm, h]

theorem planeArm_eq_arm {arm : V → ℝ × ℂ} (harm : IsArmMap arm) {a b : ℝ} (h2 : a ≤ 13 / 2)
    (hb : b < 103 / 50) : planeArm arm (a, b) = arm (planePoint a b) := by
  by_cases h : a ≤ 5
  · simp [planeArm, h]
  · simp only [planeArm, h, if_false]
    exact (planeArm_joint harm (by linarith) h2 hb).symm

/-- The plane map is smooth. -/
theorem contDiffAt_planeArm {arm : V → ℝ × ℂ} (harm : IsArmMap arm) {x : ℝ × ℝ}
    (hb : x.2 < 103 / 50) : ContDiffAt ℝ ∞ (planeArm arm) x := by
  have hc : ContDiff ℝ ∞ fun y : ℝ × ℝ => planeChart (halfStages (planePoint (y.1 - 10) y.2)) :=
    planeChart.contDiff.comp (contDiff_halfStages.comp (contDiff_planePoint.comp
      ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)))
  rcases lt_or_ge x.1 6 with h | h
  · refine (harm.1.comp contDiff_planePoint).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds h),
      continuousAt_snd.eventually (gt_mem_nhds hb)] with y hy hy'
    exact planeArm_eq_arm harm (by linarith) hy'
  · refine hc.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds
        (show (39 : ℝ) / 10 < x.1 by linarith)),
      continuousAt_snd.eventually (gt_mem_nhds hb)] with y hy hy'
    exact planeArm_eq_edge harm hy.le hy'

/-! ### The half turns of an edge -/

/-- The map of an edge commutes with its half turns. -/
theorem edgeMap_boxFlip (b : Bool) (p : V) :
    edgeMap b (boxFlip b p) = stdFlip b (edgeMap b p) := by
  rw [edgeMap, edgeMap, ← planeChart_planeFlip]
  refine congrArg _ ?_
  have h0 : boxFlip b p 0 = -p 0 := by simp [boxFlip]
  rcases lt_trichotomy (p 0) 0 with h | h | h
  · simp [edgeStages, h0, h.le, show ¬ -p 0 ≤ 0 by linarith, boxFlip_boxFlip]
  · simp [edgeStages, h0, h, halfStages_boxFlip b (show |p 0| < 1 / 8 by rw [h]; norm_num)]
  · simp [edgeStages, h0, h.le, show ¬ p 0 ≤ 0 by linarith, planeFlip_planeFlip]

/-- The horizontal plane of an edge is mapped by the formula of the first half. -/
theorem edgeMap_plane_eq (b : Bool) {p : V} (h2 : p 2 = 0) (h : p 0 ≤ 8 / 5) :
    edgeMap b p = planeChart (halfStages p) := by
  by_cases hp : p 0 ≤ 0
  · simp [edgeMap, edgeStages, hp]
  have hx : (0 : ℝ) ≤ p 0 := by linarith
  have hz0 : squeeze 0 = 0 := squeeze_eq_self (by norm_num)
  have hu : edgeU (-p 0) = 26 / 5 - edgeU (p 0) := by
    rw [edgeU_eq_middle (by linarith), edgeU_eq_middle (by linarith)]; ring
  have t1 : tilt (p 0) = 1 := tilt_eq_one (by linarith)
  have t2 : tilt (-p 0) = 1 := tilt_eq_one (by linarith)
  simp only [edgeMap, edgeStages, hp, if_false]
  refine congrArg _ ?_
  have hW : halfScale (boxFlip b p) = !₂[-p 0, twistSign b * halfScale p 1,
      twistSign b * (2 * halfScale p 1 - halfScale p 2)] := by
    ext i
    fin_cases i <;>
      simp [halfScale, boxFlip, squeeze_twistSign, h2, hz0, t1, t2,
        ownScale_eq_circScale (by linarith : -1 / 8 ≤ p 0)] <;>
      ring
  have h0 : halfScale p 0 = p 0 := by simp [halfScale]
  rw [halfStages, hW]
  ext i
  fin_cases i <;> simp [halfStages, halfShear, planeFlip, h0]
  · rw [hu]; ring
  · rw [clamp_twistSign, ← mul_assoc, twistSign_mul, one_mul]
  · rw [neg_mul_eq_mul_neg, ← Canon.ClaspModel.clamp_neg, ← clamp_twistSign]
    refine congrArg _ ?_
    simp only [rawHeight, gain, hu, t1, t2, clamp_twistSign, bend_twistSign, sub_sub_cancel]
    rcases twistSign_eq b with e | e <;> rw [e] <;> ring

/-! ### The plane at a node -/

/-- The plane of a hairpin near the middle of a node: where it passes the next arm the compression
of that arm moves it back. -/
theorem nodeMap_plane_centre {a b : ℝ} (ha : a < 1 / 2) (hb : b < 103 / 50) :
    nodeMap (planePoint a b) = ((squeeze a + squeeze b) / 100,
      ⟨reach * (squeeze a - (squeeze a / 2 + nodeU (squeeze b - squeeze a / 2)) / 2),
        breadth * (squeeze a / 2 + nodeU (squeeze b - squeeze a / 2))⟩) := by
  have hz0 : squeeze 0 = 0 := squeeze_eq_self (by norm_num)
  have hA := abs_lt.1 (abs_squeeze_lt a)
  have hB := abs_lt.1 (abs_squeeze_lt b)
  have hA' : squeeze a < 1 / 2 :=
    (strictMono_squeeze ha).trans_eq (squeeze_eq_self (by norm_num))
  have hP : stretchAll (planePoint a b) = !₂[squeeze a, squeeze b, 0] := by
    simp [stretchAll, planePoint, stretch_eq_squeeze (by linarith : a ≤ 103 / 50),
      stretch_eq_squeeze hb.le, stretch_eq_squeeze (by norm_num : (0 : ℝ) ≤ 103 / 50), hz0]
  have hR : patch armShear (stretchAll (planePoint a b)) = !₂[squeeze a, squeeze b, 0] := by
    rw [patch_armShear_eq_self fun i => ?_, hP]
    rw [hP]
    fin_cases i <;> simp <;> linarith
  set C := squeeze a / 2 + nodeU (squeeze b - squeeze a / 2) with hC
  have hc : patch compress !₂[squeeze a, squeeze b, 0] = nodeTurn 1
      (compress (nodeTurn (-1) !₂[squeeze a, squeeze b, 0])) := by
    refine patch_eq_turn 1 fun j hj => compress_eq_self ?_
    obtain rfl | rfl : j = 0 ∨ j = 2 := by omega
    · simp [along, nodeTurn]
      linarith
    · simp [along, nodeTurn, show (2 : Fin 3) + 2 = 1 from rfl]
      linarith
  have hn : narrow (squeeze b - squeeze a / 2) (-squeeze a) = -squeeze a := by
    rw [narrow, (clamp_props (by norm_num) (by norm_num) _).1
      (abs_le.2 ⟨by linarith, by linarith⟩)]
    ring
  rw [nodeMap, nodeStages, hR, hc, starOf_nodeTurn]
  have h1 := along_compress (nodeTurn (-1) !₂[squeeze a, squeeze b, 0])
  have h2 := across_compress (nodeTurn (-1) !₂[squeeze a, squeeze b, 0])
  have e1 : along (nodeTurn (-1) !₂[squeeze a, squeeze b, 0]) = squeeze b - squeeze a / 2 := by
    simp [along, nodeTurn]
  have e2 : across (nodeTurn (-1) !₂[squeeze a, squeeze b, 0]) = -squeeze a := by
    simp [across, nodeTurn]
  rw [e1] at h1
  rw [e2, e1, hn] at h2
  have hr3 : reach * √3 = 2 * breadth := by
    rw [reach, div_mul_cancel₀ _ (by positivity)]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hU : nodeU (squeeze b - squeeze a / 2) = C - squeeze a / 2 := by rw [hC]; ring
  rw [starOf, h1, h2, hU, sum_compress]
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;>
    simp [slotRot, slotDir_eq_cases, nodeTurn]
  · ring
  · linear_combination (squeeze a * reach / 4) * h3 - (squeeze a * √3 / 4) * hr3
  · linear_combination (C - squeeze a / 2) / 2 * hr3

/-- The position along its slot of a point of the plane of a hairpin beside a node. -/
def sideAlong (a b : ℝ) : ℝ :=
  stretch a + ramp (stretch a) * (squeeze b / 2 + 2) - squeeze b / 2

/-- The plane of a hairpin on the arm of a node. -/
theorem nodeMap_plane_side {a b : ℝ} (ha : 0 ≤ a) (hb : b < 103 / 50) :
    nodeMap (planePoint a b) =
      ((stretch a + ramp (stretch a) * (squeeze b / 2 + 2) + squeeze b) / 100,
        ⟨reach * nodeU (sideAlong a b), breadth * squeeze b⟩) := by
  have hz0 : squeeze 0 = 0 := squeeze_eq_self (by norm_num)
  have hB := abs_lt.1 (abs_squeeze_lt b)
  have hA : 0 ≤ stretch a := by
    have := strictMono_stretch.monotone ha
    rwa [stretch_eq_squeeze (by norm_num : (0 : ℝ) ≤ 103 / 50), hz0] at this
  have hP : stretchAll (planePoint a b) = !₂[stretch a, squeeze b, 0] := by
    simp [stretchAll, planePoint, stretch_eq_squeeze hb.le,
      stretch_eq_squeeze (by norm_num : (0 : ℝ) ≤ 103 / 50), hz0]
  set A := stretch a + ramp (stretch a) * (squeeze b / 2 + 2) with hAdef
  have hAA : stretch a ≤ A := by
    have := mul_nonneg (show 0 ≤ ramp (stretch a) from step_nonneg)
      (show 0 ≤ squeeze b / 2 + 2 by linarith)
    linarith
  have hR : patch armShear (stretchAll (planePoint a b)) = !₂[A, squeeze b, 0] := by
    rw [patch_eq_turn 0 fun j hj => armShear_eq_self ?_, hP]
    · ext i
      fin_cases i <;> simp [A, armShear, nodeTurn]
    · obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
      all_goals
        simp [hP, nodeTurn]
        linarith
  have hcl : narrow (A - squeeze b / 2) (squeeze b) = squeeze b := by
    rw [narrow, (clamp_props (by norm_num) (by norm_num) _).1
      (abs_le.2 ⟨by linarith, by linarith⟩)]
    ring
  have hc : patch compress !₂[A, squeeze b, 0] = compress !₂[A, squeeze b, 0] := by
    rw [patch_eq_turn 0 fun j hj => compress_eq_self ?_]
    · simp [nodeTurn]
    · obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
      all_goals
        simp [along, nodeTurn, show (2 : Fin 3) + 2 = 1 from rfl]
        linarith
  rw [nodeMap, nodeStages, hR, hc]
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp [starOf, sum_compress]
  · show reach * along (compress _) = _
    rw [along_compress]
    simp [along, sideAlong, A]
  · show breadth * across (compress _) = _
    rw [across_compress]
    simp [along, across, hcl]

/-- The plane of a hairpin at a leaf or disk-leaf. -/
theorem endMap_plane (a b : ℝ) :
    (endMap (planePoint a b)).2 = ⟨endU a, breadth * squeeze b⟩ := by
  refine Complex.ext ?_ ?_ <;> simp [endMap, endStages, planePoint]

end Clasper.ModelBridge
