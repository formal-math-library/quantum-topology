/-
The chart which straightens the hanging arcs of the cube into segments of vertical lines.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LineCap.Germ
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LineCap.Isotopy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The chart of the cube in space with lines

The cube, with its first coordinate stretched, unbent and pressed into the open slab of heights
between `0` and `1`, has as image of the bent straight arcs segments of the vertical lines.  The
bent images of the strands of a pure word are the arcs of its bent drawing.

## Main definitions

* `FiniteTypeFoundations.LineCap.chart`, `chartInv`: the chart and its inverse on the slab.

## Main results

* `FiniteTypeFoundations.LineCap.boxToCube_drawnArc`: the arcs of the bent drawing.
* `FiniteTypeFoundations.LineCap.chart_mem_lineTubes`: the points over the lines.
* `FiniteTypeFoundations.LineCap.carries_chart`: the orientation below the arcs.
-/

open Set Filter Topology
open Canon (BraidWord)
open Canon.BraidGroup (ofWord toPerm)
open Canon.BraidWord (strandX strandY)
open Canon.SlabTangle (straight braidTangle midDepth)
open FiniteTypeFoundations.LocalDegree
open scoped ContDiff Real

noncomputable section

namespace FiniteTypeFoundations.LineCap

variable {m : ℕ}

/-- The cube with the first coordinate that of the box of width `m + 1`. -/
def stretch (m : ℕ) (q : Space) : Space := !₂[((m : ℝ) + 1) * (q 0 + 1) / 2, q 1, q 2]

/-- The stretch undone. -/
def unstretch (m : ℕ) (v : Space) : Space := !₂[2 * v 0 / ((m : ℝ) + 1) - 1, v 1, v 2]

/-- The height in the box of a height in the slab. -/
def boxHeight (z : ℝ) : ℝ := 5 / 8 + Real.tan (π * (z - 1 / 2)) / 16

/-- The straightened box pressed into the slab, with the feet of the arcs on the lines. -/
def slabPlace (v : Space) : Space := !₂[v 0 + 1 / 4, 16 * v 1, slabHeight (v 2)]

/-- The pressing undone. -/
def boxPlace (x : Space) : Space := !₂[x 0 - 1 / 4, x 1 / 16, boxHeight (x 2)]

/-- The chart of the cube in space with lines. -/
def chart (m : ℕ) (q : Space) : Space := slabPlace (unbend (stretch m q))

/-- The inverse of the chart on the open slab. -/
def chartInv (m : ℕ) (x : Space) : Space := unstretch m (bend (boxPlace x))

theorem unstretch_stretch (q : Space) : unstretch m (stretch m q) = q := by
  ext j
  fin_cases j <;> simp [stretch, unstretch]
  field_simp
  ring

theorem stretch_unstretch (v : Space) : stretch m (unstretch m v) = v := by
  ext j
  fin_cases j <;> simp [stretch, unstretch]
  field_simp

theorem slabHeight_mem (z : ℝ) : slabHeight z ∈ Ioo (0 : ℝ) 1 := by
  have h1 := Real.arctan_lt_pi_div_two (16 * (z - 5 / 8))
  have h2 := Real.neg_pi_div_two_lt_arctan (16 * (z - 5 / 8))
  have hp := Real.pi_pos
  have e1 : Real.arctan (16 * (z - 5 / 8)) / π < 1 / 2 := by
    rw [div_lt_iff₀ hp]; linarith
  have e2 : -(1 / 2) < Real.arctan (16 * (z - 5 / 8)) / π := by
    rw [lt_div_iff₀ hp]; linarith
  constructor <;> simp only [slabHeight] <;> linarith

theorem boxHeight_slabHeight (z : ℝ) : boxHeight (slabHeight z) = z := by
  rw [boxHeight, slabHeight, show π * (1 / 2 + Real.arctan (16 * (z - 5 / 8)) / π - 1 / 2) =
    Real.arctan (16 * (z - 5 / 8)) by field_simp; ring, Real.tan_arctan]
  ring

theorem slabHeight_boxHeight {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) : slabHeight (boxHeight z) = z := by
  have hp := Real.pi_pos
  rw [boxHeight, slabHeight,
    show 16 * (5 / 8 + Real.tan (π * (z - 1 / 2)) / 16 - 5 / 8) = Real.tan (π * (z - 1 / 2)) by
      ring, Real.arctan_tan (by nlinarith [hz.1]) (by nlinarith [hz.2])]
  field_simp
  ring

theorem strictMono_slabHeight : StrictMono slabHeight := fun a b h => by
  have := div_lt_div_of_pos_right
    (Real.arctan_strictMono (show 16 * (a - 5 / 8) < 16 * (b - 5 / 8) by linarith)) Real.pi_pos
  simp only [slabHeight]
  linarith

/-- The middle half of the slab comes from a small band of heights. -/
theorem boxHeight_mem {z : ℝ} (hz : z ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    boxHeight z ∈ Icc (9 / 16 : ℝ) (11 / 16) := by
  have e := slabHeight_boxHeight (z := z) ⟨by linarith [hz.1], by linarith [hz.2]⟩
  constructor <;> by_contra h <;> rw [not_le] at h
  · linarith [strictMono_slabHeight h, slabHeight_le_quarter (le_refl (9 / 16 : ℝ)), hz.1]
  · linarith [strictMono_slabHeight h, quarter_le_slabHeight (le_refl (11 / 16 : ℝ)), hz.2]

theorem chart_two_mem (q : Space) : chart m q 2 ∈ Ioo (0 : ℝ) 1 := by
  simpa [chart, slabPlace] using slabHeight_mem (unbend (stretch m q) 2)

theorem chartInv_chart (q : Space) : chartInv m (chart m q) = q := by
  have h : boxPlace (chart m q) = unbend (stretch m q) := by
    ext j
    fin_cases j <;> simp [boxPlace, chart, slabPlace, boxHeight_slabHeight]
  rw [chartInv, h, bend_unbend, unstretch_stretch]

theorem chart_chartInv {x : Space} (hx : x 2 ∈ Ioo (0 : ℝ) 1) : chart m (chartInv m x) = x := by
  rw [chart, chartInv, stretch_unstretch, unbend_bend]
  ext j
  fin_cases j <;> simp [boxPlace, slabPlace, slabHeight_boxHeight hx]
  ring

theorem injective_chart : Function.Injective (chart m) :=
  Function.LeftInverse.injective chartInv_chart

theorem mem_image_chart {S : Set Space} {x : Space} :
    x ∈ chart m '' S ↔ x 2 ∈ Ioo (0 : ℝ) 1 ∧ chartInv m x ∈ S :=
  ⟨fun ⟨q, hq, e⟩ => e ▸ ⟨chart_two_mem q, (chartInv_chart (m := m) q).symm ▸ hq⟩,
    fun ⟨h, hS⟩ => ⟨_, hS, chart_chartInv h⟩⟩

theorem contDiff_chart : ContDiff ℝ ∞ (chart m) := by
  have h1 : ContDiff ℝ ∞ (stretch m) := contDiff_euclidean.2 fun j => by
    fin_cases j <;> simp [stretch] <;> fun_prop
  have h2 : ContDiff ℝ ∞ slabPlace := contDiff_euclidean.2 fun j => by
    fin_cases j <;> simp [slabPlace]
    exacts [by fun_prop, by fun_prop,
      contDiff_slabHeight.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff]
  exact h2.comp (contDiff_unbend.comp h1)

theorem contDiffAt_chartInv {x : Space} (hx : x 2 ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (chartInv m) x := by
  have hp := Real.pi_pos
  have hc : ContDiffAt ℝ ∞ boxHeight (x 2) := by
    refine contDiffAt_const.add (((Real.contDiffAt_tan.2 ?_).comp (x 2)
      (by fun_prop : ContDiffAt ℝ ∞ (fun z : ℝ => π * (z - 1 / 2)) (x 2))).div_const 16)
    exact (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩).ne'
  have h2 : ContDiffAt ℝ ∞ boxPlace x := contDiffAt_euclidean.2 fun j => by
    fin_cases j <;> simp [boxPlace]
    exacts [by fun_prop, by fun_prop,
      ContDiffAt.comp (f := fun v : Space => v 2) x hc
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt]
  have h1 : ContDiff ℝ ∞ (unstretch m) := contDiff_euclidean.2 fun j => by
    fin_cases j <;> simp [unstretch] <;> fun_prop
  exact (h1.comp contDiff_bend).contDiffAt.comp x h2

theorem isOpen_slab : IsOpen {x : Space | x 2 ∈ Ioo (0 : ℝ) 1} :=
  isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ (2 : Fin 3))

/-- The chart is open. -/
theorem isOpen_image_chart {S : Set Space} (hS : IsOpen S) : IsOpen (chart m '' S) := by
  have e : chart m '' S = {x : Space | x 2 ∈ Ioo (0 : ℝ) 1} ∩ chartInv m ⁻¹' S :=
    Set.ext fun x => mem_image_chart
  rw [e]
  exact ContinuousOn.isOpen_inter_preimage
    (fun x hx => (contDiffAt_chartInv hx).continuousAt.continuousWithinAt) isOpen_slab hS

/-- In the window the inverse only moves along the second axis. -/
theorem chartInv_of_window {x : Space} (h1 : |x 1| ≤ 4 / 3)
    (h2 : x 2 ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    chartInv m x = unstretch m !₂[x 0 - 1 / 4,
      x 1 / 16 + rightSide (x 0 - 1 / 4) * rightLevel (boxHeight (x 2)), boxHeight (x 2)] := by
  rw [chartInv, bend_of_window (v := boxPlace x)]
  · rfl
  · show |x 1 / 16| ≤ 1 / 12
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 16 by norm_num)]
    linarith
  · show 1 / 4 ≤ boxHeight (x 2)
    linarith [(boxHeight_mem h2).1]

/-- The box of the germ lies in the cube. -/
theorem chartInv_mem_openCube {x : Space} (hx : x ∈ moveBox m) : chartInv m x ∈ openCube := by
  obtain ⟨⟨a, b⟩, hy, hz⟩ := hx
  rw [chartInv_of_window (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩) hz]
  obtain ⟨l, u⟩ := boxHeight_mem hz
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have k0 := rightSide_nonneg (x 0 - 1 / 4)
  have k1 := rightSide_le_one (x 0 - 1 / 4)
  have l0 : 0 ≤ rightLevel (boxHeight (x 2)) := by unfold rightLevel; linarith
  have l1 : rightLevel (boxHeight (x 2)) ≤ 11 / 16 := by unfold rightLevel; linarith
  have := mul_nonneg k0 l0
  have := (mul_le_of_le_one_left l0 k1).trans l1
  refine ⟨?_, ?_, ?_⟩ <;> simp [unstretch, abs_lt]
  · constructor
    · have : 0 < 2 * (x 0 - 1 / 4) / ((m : ℝ) + 1) := by
        have : 0 < 2 * (x 0 - 1 / 4) := by linarith
        positivity
      linarith
    · have := (div_lt_iff₀ hm).2 (show 2 * (x 0 - 1 / 4) < 2 * ((m : ℝ) + 1) by linarith)
      linarith
  · constructor <;> linarith [hy.1, hy.2]
  · constructor <;> linarith

/-- The point of the bent straight arc `a` at the parameter `t`. -/
theorem chartInv_straight (a : Fin m) (t : ℝ) :
    chartInv m ((straight m 0).toFun a (slabHeight (1 - 3 * t))) =
      unstretch m !₂[(a : ℝ) + 3 / 4 + legShift t, legDepth ((a : ℝ) + 3 / 4) t, legHeight t] := by
  rw [chartInv, show boxPlace ((straight m 0).toFun a (slabHeight (1 - 3 * t))) =
    !₂[(a : ℝ) + 3 / 4, 0, 1 - 3 * t] from ?_, bend_line]
  ext j
  fin_cases j <;> simp [boxPlace, boxHeight_slabHeight]
  ring

section pure

variable {w : BraidWord m} (hw : toPerm (ofWord w) = 1)

include hw

/-- **The arcs of the bent drawing are the bent strands.** -/
theorem boxToCube_drawnArc
    (h : IsDrawing 1 (fun a : Fin m => (1 - 1) * stagger a) (movingLegs w 1 1 1 1))
    (a : Fin m) (t : ℝ) :
    boxToCube h.tangle.toTangleB (h.tangle.arc a t) =
      chartInv m ((braidTangle w hw).toFun a (slabHeight (1 - 3 * t))) := by
  show boxToCube h.tangle.toTangleB (drawnArc 1 _ _ a t) = _
  have hp : pulledHeight ((1 - 1) * stagger a) t = legHeight t := by simp [pulledHeight]
  by_cases hz : slabHeight (1 - 3 * t) ∈ Icc (1 / 4 : ℝ) (3 / 4)
  · -- in the band, on the left leg
    have hb := boxHeight_mem hz
    rw [boxHeight_slabHeight] at hb
    have ht : t ≤ 1 / 4 := by linarith [hb.1]
    obtain ⟨⟨hX, hX'⟩, hY⟩ :=
      Canon.BraidWord.strand_mem_box w a (midDepth w (slabHeight (1 - 3 * t)))
    rw [braidTangle, Canon.SlabTangle.trackTangle_toFun,
      chartInv_of_window (by simp; linarith) (by simpa using hz)]
    ext j
    fin_cases j <;>
      simp [boxToCube, IsDrawing.tangle, drawnArc, bandShift, pulledHeight, movingLegs_one,
        footPlace, legShift_of_le ht, legHeight_of_le ht, legDepth_left _ ht, unstretch,
        boxHeight_slabHeight, strandPlace, strandLift, show t < 2⁻¹ by linarith] <;> ring_nf
  · -- the rest is the bent line
    have hout : slabHeight (1 - 3 * t) ≤ 1 / 4 ∨ 3 / 4 ≤ slabHeight (1 - 3 * t) :=
      (not_and_or.1 hz).imp (fun h => (not_le.1 h).le) fun h => (not_le.1 h).le
    have hb : bandShift (fun a : Fin m => (1 - 1) * stagger a) (movingLegs w 1 1 1 1) a t = 0 := by
      unfold bandShift
      split_ifs with ht <;> rw [hp]
      · by_cases ht' : t ≤ 1 / 4
        · obtain ⟨e1, e2⟩ := Canon.SlabTangle.strandXY_of_outside hw a
            (u := midDepth w (slabHeight (1 - 3 * t)))
            (hout.imp (fun h => (Canon.SlabTangle.midDepth_of_le w h).ge)
              fun h => (Canon.SlabTangle.midDepth_of_ge w h).le)
          have ha : strandPlace w a (1 - 3 * t) = (a : ℝ) + 3 / 4 := by
            rw [strandPlace, e1]; ring
          simp [movingLegs_one, legHeight_of_le ht', ha, strandLift, e2, rightSide_left, footPlace]
        · have := strictAntiOn_legHeight.antitoneOn (show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num) ht.le
            (not_le.1 ht').le
          rw [legHeight_of_le le_rfl] at this
          rw [movingLegs_outside hw (right_mem_Icc.2 zero_le_one) _ (.inl (by linarith)), sub_self]
      · simp [movingLegs_one]
    have hs : strandShift w a (slabHeight (1 - 3 * t)) = 0 := strandShift_of_notMem hw a hout
    simp only [braidTangle_eq_straight_add hw, hs, add_zero]
    rw [chartInv_straight]
    simp only [sub_self, zero_mul] at hb hp
    ext j
    fin_cases j <;> simp [boxToCube, IsDrawing.tangle, drawnArc, hb, hp, unstretch]

end pure

/-- Over the lines lie only the bent straight arcs. -/
theorem chart_mem_lineTubes {q : Space} :
    chart m q ∈ lineTubes m 0 ↔ ∃ (a : Fin m) (t : ℝ), q = unstretch m
      !₂[(a : ℝ) + 3 / 4 + legShift t, legDepth ((a : ℝ) + 3 / 4) t, legHeight t] := by
  rw [Slots.lineTubes_zero_eq_iUnion, mem_iUnion]
  refine exists_congr fun a => ⟨fun ⟨s, hs⟩ => ?_, fun ⟨t, ht⟩ => ?_⟩
  · have hs2 : s = chart m q 2 := by rw [← hs]; simp
    obtain ⟨t, rfl⟩ : ∃ t, s = slabHeight (1 - 3 * t) :=
      ⟨(1 - boxHeight s) / 3, by
        rw [show 1 - 3 * ((1 - boxHeight s) / 3) = boxHeight s by ring,
          slabHeight_boxHeight (hs2 ▸ chart_two_mem q)]⟩
    exact ⟨t, by rw [← chartInv_straight, hs, chartInv_chart]⟩
  · refine ⟨slabHeight (1 - 3 * t), ?_⟩
    rw [ht, ← chartInv_straight, chart_chartInv]
    simpa using slabHeight_mem (1 - 3 * t)

/-- Below the middle of the bottom the chart keeps the orientation. -/
theorem carries_chart : Carries spaceClass spaceClass (chart m) !₂[0, 0, -1] := by
  set p : Space := !₂[0, 0, -1]
  have hd := (contDiff_chart (m := m)).differentiable (by simp) p
  refine (carries_spaceClass_of_hasFDerivAt isOpen_univ (mem_univ p)
    contDiff_chart.continuous.continuousOn injective_chart.injOn hd.hasFDerivAt).1 ?_
  let g : Space → Space := fun q =>
    !₂[((m : ℝ) + 1) * (q 0 + 1) / 2 + 1 / 4,
      16 * (bendDepth ((1 - q 2) / 3) - flatDepth (stretch m q)), slabHeight (q 2)]
  have hg : chart m =ᶠ[𝓝 p] g := by
    have hc : Continuous fun q => flatDepth (stretch m q) := by
      unfold flatDepth stretch
      fun_prop
    have h0 : flatDepth (stretch m p) < 1 / 12 := by
      have := rightSide_le_one (((m : ℝ) + 1) * ((0 : ℝ) + 1) / 2)
      simp [p, flatDepth, stretch, rightLevel] at this ⊢
      nlinarith
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h0] with q hq
    simp only [g, chart, slabPlace, unbend, crossOver_of_le hq.le, bendRise_of_le hq.le]
    ext j
    fin_cases j <;> simp [stretch]
  have line : ∀ i j : Fin 3, ∀ {φ : ℝ → ℝ} {c : ℝ},
      (∀ s : ℝ, g (p + s • EuclideanSpace.single j 1) i = φ s) → HasDerivAt φ c 0 →
      fderiv ℝ (chart m) p (EuclideanSpace.single j 1) i = c := by
    intro i j φ c e hφ
    rw [hg.fderiv_eq]
    have h1 : HasFDerivAt g (fderiv ℝ g p) p := (hd.congr_of_eventuallyEq hg.symm).hasFDerivAt
    have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p h1).comp_hasDerivAt_of_eq
      (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single j 1) |>.const_add p)
      (by simp)
    exact HasDerivAt.unique (f := φ) (by simpa [Function.comp_def, e] using h2) hφ
  have c0 : ∀ x : ℝ, HasDerivAt (fun _ : ℝ => x) 0 0 := fun x => hasDerivAt_const 0 x
  have l01 := line 0 1 (φ := fun _ => g p 0) (fun s => by simp [g, p]) (c0 _)
  have l02 := line 0 2 (φ := fun _ => g p 0) (fun s => by simp [g, p]) (c0 _)
  have l20 := line 2 0 (φ := fun _ => g p 2) (fun s => by simp [g, p]) (c0 _)
  have l21 := line 2 1 (φ := fun _ => g p 2) (fun s => by simp [g, p]) (c0 _)
  have l00 := line 0 0 (φ := fun s => ((m : ℝ) + 1) * (s + 1) / 2 + 1 / 4)
    (fun s => by simp [g, p]) ((((hasDerivAt_id' (0 : ℝ)).add_const 1).const_mul _).div_const 2
      |>.add_const _)
  have l11 := line 1 1 (φ := fun s => g p 1 + 16 * s)
    (fun s => by simp [g, p, stretch, flatDepth]; ring)
    (((hasDerivAt_id' (0 : ℝ)).const_mul 16).const_add _)
  have hz : HasDerivAt slabHeight (16 / (1 + (16 * (-1 - 5 / 8) : ℝ) ^ 2) / π) (-1) := by
    refine (((Real.hasDerivAt_arctan _).comp (-1 : ℝ)
      (((hasDerivAt_id' (-1 : ℝ)).sub_const (5 / 8)).const_mul 16)).div_const π
      |>.const_add (1 / 2)).congr_deriv ?_
    ring
  have l22 := line 2 2 (φ := fun s => slabHeight (-1 + s)) (fun s => by simp [g, p])
    (hz.comp_of_eq (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add (-1)) (by simp))
  rw [det_eq_entries, Matrix.det_fin_three]
  simp only [Matrix.of_apply, l00, l01, l02, l11, l20, l21, l22, mul_zero, zero_mul, sub_zero,
    add_zero]
  positivity

end FiniteTypeFoundations.LineCap

end
