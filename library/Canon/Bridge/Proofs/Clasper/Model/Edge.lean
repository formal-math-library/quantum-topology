/-
The map of the box model of an edge into the box around the band of a star chart.
-/
import Canon.Bridge.Proofs.Clasper.Model.EdgeHalf

/-!
# The box model of an edge in the star chart

The half turn of a band about its middle, read in the box model, exchanges the horizontal and
the vertical hairpin.  The first half of the map of an edge commutes with these half turns near
the middle, so that together with its conjugate it is one map of the box into the box around the
band, with the given twist.

## Main results

* `Clasper.ModelBridge.edgeMap_mem`, `injective_edgeMap`, `posDerivAt_edgeStages`
* `Clasper.ModelBridge.edgeMap_join_false`, `edgeMap_join_true`: at both ends the map is the arm
  of a constituent, joined by `Canon.Clasper.joinMap`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Clasper.ModelBridge

open Canon.UnknotTube (V contDiff_coord)
open Canon.Clasper (edgeTurn joinMap hairpinProfile profileQuot profileQuot_mul)
open Canon.ClaspModel (clamp clamp_props clamp_neg contDiff_clamp)

/-- The sign of a twist: `1` when the band is turned over. -/
def twistSign (b : Bool) : ℝ := if b then 1 else -1

/-- The half turn of the box of an edge which exchanges the two planes of the hairpins. -/
def boxFlip (b : Bool) (p : V) : V := !₂[-p 0, twistSign b * p 2, twistSign b * p 1]

/-- The half turn of a band, in the coordinates `(u, v, h)`. -/
def planeFlip (b : Bool) (q : V) : V := !₂[26 / 5 - q 0, twistSign b * q 1, -twistSign b * q 2]

/-- The map of the box of an edge, in the coordinates `(u, v, h)`. -/
def edgeStages (b : Bool) (p : V) : V :=
  if p 0 ≤ 0 then halfStages p else planeFlip b (halfStages (boxFlip b p))

/-- The map of the box of an edge with twist `b` into the box around the band. -/
def edgeMap (b : Bool) (p : V) : ℝ × ℂ := planeChart (edgeStages b p)

/-- A neighbourhood of the box of an edge. -/
def edgeNhd : Set V := {p | |p 0| < 61 / 10}

theorem isOpen_edgeNhd : IsOpen edgeNhd :=
  isOpen_lt (contDiff_coord 0).continuous.abs continuous_const

theorem edgeRegion_subset_edgeNhd : Canon.Clasper.edgeRegion ⊆ edgeNhd := by
  intro p hp
  simp only [Canon.Clasper.edgeRegion, mem_iUnion] at hp
  obtain ⟨b, q, ⟨h0, -, -⟩, rfl⟩ := hp
  show |edgeTurn b q 0| < 61 / 10
  cases b <;> simp [edgeTurn, abs_lt] <;> constructor <;> linarith [h0.1, h0.2]

theorem twistSign_mul (b : Bool) : twistSign b * twistSign b = 1 := by
  cases b <;> simp [twistSign]

theorem planeChart_planeFlip (b : Bool) (q : V) :
    planeChart (planeFlip b q) = stdFlip b (planeChart q) := by
  cases b <;> refine Prod.ext ?_ (Complex.ext ?_ ?_) <;>
    simp [planeFlip, twistSign, stdFlip]

theorem twistSign_eq (b : Bool) : twistSign b = 1 ∨ twistSign b = -1 := by
  cases b <;> simp [twistSign]

theorem boxFlip_boxFlip (b : Bool) (p : V) : boxFlip b (boxFlip b p) = p := by
  cases b <;> ext i <;> fin_cases i <;> simp [boxFlip, twistSign]

theorem planeFlip_planeFlip (b : Bool) (q : V) : planeFlip b (planeFlip b q) = q := by
  cases b <;> ext i <;> fin_cases i <;> simp [planeFlip, twistSign]

theorem squeeze_neg (x : ℝ) : squeeze (-x) = -squeeze x := clamp_neg x

theorem squeeze_twistSign (b : Bool) (x : ℝ) : squeeze (twistSign b * x) = twistSign b * squeeze
    x := by
  cases b <;> simp [twistSign, squeeze_neg]

theorem clamp_twistSign (β B : ℝ) (b : Bool) (x : ℝ) :
    clamp β B (twistSign b * x) = twistSign b * clamp β B x := by
  cases b <;> simp [twistSign, clamp_neg]

theorem bend_twistSign (b : Bool) (u v : ℝ) : bend u (twistSign b * v) = bend u v := by
  cases b <;> simp [twistSign, bend_neg]

theorem ownScale_eq_circScale {x : ℝ} (h : -1 / 8 ≤ x) : ownScale x = circScale x :=
  mix_eq_right (by norm_num) h

theorem tilt_eq_one {x : ℝ} (h : -2 ≤ x) : tilt x = 1 := step_eq_one (by norm_num) h

/-- Near the middle the first half commutes with the half turns. -/
theorem halfStages_boxFlip (b : Bool) {p : V} (h : |p 0| < 1 / 8) :
    halfStages (boxFlip b p) = planeFlip b (halfStages p) := by
  rw [abs_lt] at h
  have hW : halfScale (boxFlip b p) = !₂[-p 0, twistSign b * halfScale p 1,
      twistSign b * (2 * halfScale p 1 - halfScale p 2)] := by
    ext i
    fin_cases i <;>
      simp [halfScale, boxFlip, squeeze_twistSign, ownScale_eq_circScale
          (by linarith : -1 / 8 ≤ -p 0),
        ownScale_eq_circScale (by linarith : -1 / 8 ≤ p 0), tilt_eq_one (by linarith : -2 ≤ -p 0),
        tilt_eq_one (by linarith : -2 ≤ p 0)] <;>
      ring
  have hu : edgeU (-p 0) = 26 / 5 - edgeU (p 0) := by
    rw [edgeU_eq_middle (by linarith), edgeU_eq_middle (by linarith)]; ring
  rw [halfStages, hW]
  ext i
  fin_cases i <;> simp [halfStages, halfShear, planeFlip]
  · exact hu.trans (by simp [halfScale])
  · simp [clamp_twistSign, halfScale]
  · rw [neg_mul_eq_mul_neg, ← clamp_neg, ← clamp_twistSign]
    refine congrArg _ ?_
    have h0 : halfScale p 0 = p 0 := by simp [halfScale]
    simp only [rawHeight, gain, h0, hu, clamp_twistSign, bend_twistSign,
      tilt_eq_one (by linarith : -2 ≤ -p 0), tilt_eq_one (by linarith : -2 ≤ p 0),
      sub_sub_cancel]
    ring

theorem edgeStages_eventuallyEq (b : Bool) {p : V} :
    (p 0 < 1 / 8 → edgeStages b =ᶠ[𝓝 p] halfStages) ∧
      (-1 / 8 < p 0 → edgeStages b =ᶠ[𝓝 p] planeFlip b ∘ halfStages ∘ boxFlip b) := by
  have hc : Continuous fun q : V => q 0 := (contDiff_coord 0).continuous
  refine ⟨fun h => ?_, fun h => ?_⟩
  · filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with q (hq : q 0 < 1 / 8)
    by_cases h0 : q 0 ≤ 0
    · simp [edgeStages, h0]
    · have h' : |q 0| < 1 / 8 := abs_lt.2 ⟨by linarith, hq⟩
      simp [edgeStages, h0, halfStages_boxFlip b h', planeFlip_planeFlip]
  · filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h] with q (hq : -1 / 8 < q 0)
    by_cases h0 : q 0 ≤ 0
    · have h' : |q 0| < 1 / 8 := abs_lt.2 ⟨by linarith, by linarith⟩
      simp [edgeStages, h0, halfStages_boxFlip b h', planeFlip_planeFlip]
    · simp [edgeStages, h0]

theorem contDiff_boxFlip (b : Bool) : ContDiff ℝ ∞ (boxFlip b) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp only [boxFlip]
  · simpa using (contDiff_coord 0).neg
  · simpa using contDiff_const.mul (contDiff_coord 2)
  · simpa using contDiff_const.mul (contDiff_coord 1)

theorem contDiff_planeFlip (b : Bool) : ContDiff ℝ ∞ (planeFlip b) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp only [planeFlip]
  · simpa using contDiff_const.sub (contDiff_coord 0)
  · simpa using contDiff_const.mul (contDiff_coord 1)
  · simpa using (contDiff_const.mul (contDiff_coord 2)).neg

theorem contDiff_edgeStages (b : Bool) : ContDiff ℝ ∞ (edgeStages b) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  rcases lt_or_ge (p 0) (1 / 8) with h | h
  · exact contDiff_halfStages.contDiffAt.congr_of_eventuallyEq ((edgeStages_eventuallyEq b).1 h)
  · exact ((contDiff_planeFlip b).comp (contDiff_halfStages.comp (contDiff_boxFlip b))).contDiffAt
      |>.congr_of_eventuallyEq ((edgeStages_eventuallyEq b).2 (by linarith))

theorem contDiff_edgeMap (b : Bool) : ContDiff ℝ ∞ (edgeMap b) :=
  planeChart.contDiff.comp (contDiff_edgeStages b)

theorem posDerivAt_boxFlip (b : Bool) (p : V) : PosDerivAt (boxFlip b) p := by
  let L : V →L[ℝ] V := LinearMap.toContinuousLinearMap
    { toFun := boxFlip b
      map_add' := fun q r => by ext i; fin_cases i <;> simp [boxFlip] <;> ring
      map_smul' := fun c q => by ext i; fin_cases i <;> simp [boxFlip] <;> ring }
  refine ⟨L, L.hasFDerivAt, ?_⟩
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  cases b <;> simp [L, boxFlip, twistSign, LinearMap.toMatrix_apply]

theorem posDerivAt_planeFlip (b : Bool) (q : V) : PosDerivAt (planeFlip b) q := by
  let L : V →L[ℝ] V := LinearMap.toContinuousLinearMap
    { toFun := fun r => !₂[-r 0, twistSign b * r 1, -twistSign b * r 2]
      map_add' := fun r s => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c r => by ext i; fin_cases i <;> simp <;> ring }
  have e : planeFlip b = fun r => L r + !₂[26 / 5, 0, 0] := by
    funext r; ext i; fin_cases i <;> simp [planeFlip, L]; ring
  refine ⟨L, e ▸ L.hasFDerivAt.add_const _, ?_⟩
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  cases b <;> simp [L, twistSign, LinearMap.toMatrix_apply]

theorem posDerivAt_edgeStages (b : Bool) (p : V) : PosDerivAt (edgeStages b) p := by
  rcases lt_or_ge (p 0) (1 / 8) with h | h
  · exact (posDerivAt_halfStages p).congr ((edgeStages_eventuallyEq b).1 h)
  · exact ((posDerivAt_planeFlip b _).comp
      ((posDerivAt_halfStages _).comp (posDerivAt_boxFlip b p))).congr
        ((edgeStages_eventuallyEq b).2 (by linarith))

theorem halfStages_zero_iff {p : V} : halfStages p 0 ≤ 13 / 5 ↔ p 0 ≤ 0 := by
  have e : edgeU 0 = 13 / 5 := by rw [edgeU_eq_middle (by norm_num)]; norm_num
  have h : halfStages p 0 = edgeU (p 0) := by simp [halfStages, halfShear, halfScale]
  rw [h, ← e, strictMono_edgeU.le_iff_le]

theorem injective_edgeStages (b : Bool) : Injective (edgeStages b) := by
  have key : ∀ p, p 0 ≤ 0 ↔ edgeStages b p 0 ≤ 13 / 5 := fun p => by
    by_cases h : p 0 ≤ 0
    · simp [edgeStages, h, halfStages_zero_iff]
    · have h' : ¬ 13 / 5 ≤ halfStages (boxFlip b p) 0 := by
        rw [not_le]
        have h0 : boxFlip b p 0 < 0 := by simp [boxFlip]; linarith
        have := halfStages_zero_iff.2 h0.le
        refine lt_of_le_of_ne this fun he => h0.ne ?_
        refine strictMono_edgeU.injective ?_
        rw [show edgeU 0 = 13 / 5 by rw [edgeU_eq_middle (by norm_num)]; norm_num, ← he]
        simp [halfStages, halfShear, halfScale]
      simp [edgeStages, h, planeFlip]
      linarith [not_le.1 h']
  intro p q h
  by_cases hp : p 0 ≤ 0
  · have hq : q 0 ≤ 0 := (key q).2 (h ▸ (key p).1 hp)
    simp only [edgeStages, hp, hq, if_true] at h
    exact injective_halfStages h
  · have hq : ¬ q 0 ≤ 0 := fun hq => hp ((key p).2 (h ▸ (key q).1 hq))
    simp only [edgeStages, hp, hq, if_false] at h
    have := injective_halfStages ((Function.LeftInverse.injective (planeFlip_planeFlip b)) h)
    exact (Function.LeftInverse.injective (boxFlip_boxFlip b)) this

theorem injective_edgeMap (b : Bool) : Injective (edgeMap b) :=
  planeChart.injective.comp (injective_edgeStages b)

/-- The map of an edge goes into the box around the band. -/
theorem edgeMap_mem (b : Bool) {p : V} (hp : p ∈ edgeNhd) : edgeMap b p ∈ stdOverlap := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (show |p 0| < 61 / 10 from hp)
  by_cases h : p 0 ≤ 0
  · obtain ⟨a, a', v, z⟩ := halfStages_bounds (p := p) (by linarith) (by linarith)
    simp only [edgeMap, edgeStages, h, if_true, planeChart_apply]
    exact ⟨z, a, by show halfStages p 0 < 7 / 2; linarith, v⟩
  · have h0 : boxFlip b p 0 = -p 0 := by simp [boxFlip]
    obtain ⟨a, a', v, z⟩ := halfStages_bounds (p := boxFlip b p) (by linarith) (by linarith)
    simp only [edgeMap, edgeStages, h, if_false, planeChart_apply]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> cases b <;> simp_all [planeFlip, twistSign] <;> linarith

/-- The band sense at the end `β` of an edge with twist `b`. -/
def joinSense (b β : Bool) : Bool := if β then b else true

/-- The coordinates of the far part of an arm. -/
def armPoint (q : V) : ℝ × ℂ :=
  ((4 + 2 * q 0 + 3 / 2 * squeeze (q 1) + 3 * squeeze (q 2)) / 100,
    ⟨419 / 200 + q 0 / 200, breadth * squeeze (q 1)⟩)

/-- At the first end the map is the arm of a constituent. -/
theorem edgeMap_join_false (b : Bool) {q : V} (hq : q ∈ Canon.Clasper.joint) :
    edgeMap b (edgeTurn false (joinMap (joinSense b false) q)) = armPoint q := by
  obtain ⟨⟨h4, h6⟩, -, -⟩ := hq
  set p := edgeTurn false (joinMap (joinSense b false) q)
  have e0 : p 0 = q 0 - 10 := by simp [p, edgeTurn, joinMap]
  have e1 : p 1 = q 1 := by simp [p, edgeTurn, joinMap, joinSense]
  have e2 : p 2 = q 2 := by simp [p, edgeTurn, joinMap, joinSense]
  simp only [edgeMap, edgeStages, e0, show q 0 - 10 ≤ 0 by linarith, if_true]
  rw [halfStages_arm (by rw [e0]; linarith) (by rw [e0]; linarith)]
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [armPoint, e0, e1, e2] <;> ring_nf

/-- At the second end the map is the arm of a constituent, turned by the twist. -/
theorem edgeMap_join_true (b : Bool) {q : V} (hq : q ∈ Canon.Clasper.joint) :
    edgeMap b (edgeTurn true (joinMap (joinSense b true) q)) = stdFlip b (armPoint q) := by
  obtain ⟨⟨h4, h6⟩, -, -⟩ := hq
  set p := edgeTurn true (joinMap (joinSense b true) q)
  have e0 : p 0 = 10 - q 0 := by simp [p, edgeTurn, joinMap]
  have hf : boxFlip b p = !₂[q 0 - 10, q 1, q 2] := by
    cases b <;> ext i <;> fin_cases i <;>
      simp [p, boxFlip, edgeTurn, joinMap, joinSense, twistSign]
  simp only [edgeMap, edgeStages, e0, show ¬ 10 - q 0 ≤ 0 by linarith, if_false]
  rw [planeChart_planeFlip, hf, halfStages_arm (by simp; linarith) (by simp; linarith)]
  refine congrArg _ (Prod.ext ?_ (Complex.ext ?_ ?_)) <;> simp [armPoint] <;> ring

end Clasper.ModelBridge
