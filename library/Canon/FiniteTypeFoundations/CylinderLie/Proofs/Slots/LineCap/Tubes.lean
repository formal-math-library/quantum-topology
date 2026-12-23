/-
Tubes round the bent braids, made by the germ from tubes round the bent straight arcs.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LineCap.Chart
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LineCap.Cups
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.Confine
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.Shrink
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.TubesExist

/-!
# Tubes round the bent braids

Read in the cube, the germ of a pure word carries thin tubes round the bent straight arcs to tubes
round the bent strands, keeping their framing and their ends.

## Main definitions

* `FiniteTypeFoundations.LineCap.cubeMove`: the germ read in the cube.

## Main results

* `FiniteTypeFoundations.LineCap.exists_bentTubes`.
-/

open Set Filter Topology
open Canon (BraidWord)
open Canon.BraidGroup (ofWord toPerm)
open Canon.SlabTangle (straight braidTangle)
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.LineCap

variable {m : ℕ} {w : BraidWord m} {r : ℝ}

/-- The germ read in the cube. -/
def cubeMove (w : BraidWord m) (r : ℝ) (q : Space) : Space :=
  chartInv m (strandGerm w r (chart m q))

/-- Where the germ is defined in the cube. -/
def cubeDomain (m : ℕ) (r : ℝ) : Set Space := chart m ⁻¹' germDomain m r

/-- The bent drawing of a pure word is a drawing. -/
theorem isDrawing_bent (hw : toPerm (ofWord w) = 1) :
    IsDrawing 1 (fun a : Fin m => (1 - 1) * stagger a) (movingLegs w 1 1 1 1) :=
  isDrawing_movingLegs hw (right_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) (.inl rfl) (.inl rfl) (.inl rfl)

theorem toPerm_ofWord_nil : toPerm (ofWord ([] : BraidWord m)) = 1 := by simp

/-- The tangle of the empty word is straight. -/
theorem braidTangle_nil_toFun (i : Fin m) (z : ℝ) :
    (braidTangle ([] : BraidWord m) toPerm_ofWord_nil).toFun i z = (straight m 0).toFun i z := by
  simp [braidTangle, Canon.SlabTangle.trackTangle_toFun, Canon.BraidWord.strandX,
    Canon.BraidWord.strandY]

theorem chartInv_add {x : Space} (hz : x 2 ∈ Icc (1 / 4 : ℝ) (3 / 4)) {s : ℝ}
    (h : |x 1| ≤ 4 / 3) (h' : |x 1 + 16 * s| ≤ 4 / 3) :
    chartInv m (x + (16 * s) • EuclideanSpace.single 1 1) =
      chartInv m x + s • EuclideanSpace.single 1 1 := by
  rw [chartInv_of_window h hz,
    chartInv_of_window (by simpa using h') (by simpa using hz)]
  ext j
  fin_cases j <;> simp [unstretch]
  ring

/-- The cube point of the bent straight arc, seen by the chart. -/
theorem chart_bentLine (a : Fin m) (t : ℝ) :
    chart m (boxToCube (isDrawing_bent (w := ([] : BraidWord m)) toPerm_ofWord_nil).tangle.toTangleB
        ((isDrawing_bent (w := ([] : BraidWord m)) toPerm_ofWord_nil).tangle.arc a t)) =
      (straight m 0).toFun a (slabHeight (1 - 3 * t)) := by
  rw [boxToCube_drawnArc toPerm_ofWord_nil, braidTangle_nil_toFun, chart_chartInv]
  simpa using slabHeight_mem (1 - 3 * t)

theorem lineCoord_straight (a : Fin m) (z : ℝ) :
    lineCoord a ((straight m 0).toFun a z) = 0 := by
  simp [lineCoord, Complex.ext_iff]

section germ

variable (hw : toPerm (ofWord w) = 1) (hr₀ : 0 < r) (hr : r ≤ 1 / 8)

include hw hr

theorem cubeMove_of_notMem {q : Space} (h : chart m q ∉ moveBox m) : cubeMove w r q = q := by
  rw [cubeMove, strandGerm_of_notMem hw (by linarith) h, chartInv_chart]

/-- The boundary of the cube stays. -/
theorem cubeMove_of_notMem_openCube {q : Space} (h : q ∉ openCube) : cubeMove w r q = q :=
  cubeMove_of_notMem hw hr fun hm => h (chartInv_chart (m := m) q ▸ chartInv_mem_openCube hm)

theorem cubeMove_mem_openCube {q : Space} (hq : q ∈ openCube) (hd : q ∈ cubeDomain m r) :
    cubeMove w r q ∈ openCube := by
  by_cases h : chart m q ∈ moveBox m
  · obtain ⟨p, hp⟩ := mem_tube_of_mem_germDomain hd h
    exact chartInv_mem_openCube (strandGerm_mem_moveBox (by linarith) hp h.2.2)
  · rwa [cubeMove_of_notMem hw hr h]

omit hw hr in
theorem chart_cubeMove (q : Space) : chart m (cubeMove w r q) = strandGerm w r (chart m q) :=
  chart_chartInv (by rw [strandGerm_two]; exact chart_two_mem q)

omit hw hr in
theorem isOpen_cubeDomain : IsOpen (cubeDomain m r) :=
  (isClosed_moveBox.isOpen_compl.union (isOpen_iUnion fun p => isOpen_lineTube p r)).preimage
    contDiff_chart.continuous

theorem contDiffAt_cubeMove {q : Space} (hd : q ∈ cubeDomain m r) :
    ContDiffAt ℝ ∞ (cubeMove w r) q :=
  (contDiffAt_chartInv (by rw [strandGerm_two]; exact chart_two_mem q)).comp q
    ((strandGerm_smooth_at hw (by linarith) hd).1.comp q contDiff_chart.contDiffAt)

omit hw hr in
theorem injOn_cubeMove (hi : InjOn (strandGerm w r) (germDomain m r)) :
    InjOn (cubeMove w r) (cubeDomain m r) := fun q hq q' hq' e => by
  have := congrArg (chart m) e
  rw [chart_cubeMove, chart_cubeMove] at this
  exact injective_chart (hi hq hq' this)

include hr₀

/-- **The germ carries the bent straight arcs to the bent strands.** -/
theorem cubeMove_arc (a : Fin m) (t : ℝ) :
    cubeMove w r
      (boxToCube (isDrawing_bent (w := ([] : BraidWord m)) toPerm_ofWord_nil).tangle.toTangleB
        ((isDrawing_bent (w := ([] : BraidWord m)) toPerm_ofWord_nil).tangle.arc a t)) =
      boxToCube (isDrawing_bent hw).tangle.toTangleB ((isDrawing_bent hw).tangle.arc a t) := by
  rw [cubeMove, chart_bentLine, boxToCube_drawnArc hw, braidTangle_eq_straight_add hw,
    strandGerm_of_lt (p := a) (by linarith) (by rw [lineCoord_straight, norm_zero]; exact hr₀)]
  simp

/-- **The germ keeps the framing along the arcs.** -/
theorem hasDerivAt_cubeMove_side (a : Fin m) (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ =>
        cubeMove w r (chartInv m ((straight m 0).toFun a z) + s • EuclideanSpace.single 1 1))
      (EuclideanSpace.single 1 1) 0 := by
  set x := (straight m 0).toFun a z with hx
  set e : Space := EuclideanSpace.single 1 1 with he
  have hx2 : x 2 = z := by simp [hx]
  have hlin : ∀ c : Space, HasDerivAt (fun s : ℝ => c + s • e) e 0 := fun c => by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add c
  by_cases hm : z ∈ Icc (1 / 4 : ℝ) (3 / 4)
  · obtain ⟨-, hY⟩ := Canon.BraidWord.strand_mem_box w a (Canon.SlabTangle.midDepth w z)
    refine (hlin (chartInv m (x + strandShift w a z))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < r / 16 by positivity)] with s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    obtain ⟨s0, s1⟩ := abs_lt.1 hs
    obtain ⟨y0, y1⟩ := abs_le.1 hY
    have h1 : chartInv m x + s • e = chartInv m (x + (16 * s) • e) :=
      (chartInv_add (by rwa [hx2]) (by simp [hx]; norm_num)
        (by simp [hx]; linarith)).symm
    have h2 : chart m (chartInv m (x + (16 * s) • e)) = x + (16 * s) • e :=
      chart_chartInv (by simpa [hx2, he] using hz)
    have h3 : strandGerm w r (x + (16 * s) • e) = x + strandShift w a z + (16 * s) • e := by
      rw [strandGerm_of_lt (p := a) (by linarith)]
      · rw [show (x + (16 * s) • e) 2 = z by simp [he, hx2]]
        abel
      · have : lineCoord a (x + (16 * s) • e) = ((16 * s : ℝ) : ℂ) * Complex.I := by
          simp [lineCoord, Complex.ext_iff, hx, he]
        rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_mul]
        norm_num
        linarith
    rw [cubeMove, h1, h2, h3, he,
      chartInv_add (by simpa [hx, strandShift_two] using hm) (by
        simp [hx, strandShift]; rw [abs_le]; constructor <;> linarith) (by
        simp [hx, strandShift]; rw [abs_le]; constructor <;> linarith)]
  · refine (hlin (chartInv m x)).congr_of_eventuallyEq ?_
    have hc : Continuous fun s : ℝ => chart m (chartInv m x + s • e) :=
      contDiff_chart.continuous.comp (by fun_prop)
    have h0 : chart m (chartInv m x + (0 : ℝ) • e) ∈ (moveBox m)ᶜ := by
      rw [zero_smul, add_zero, chart_chartInv (by rwa [hx2])]
      exact fun h => hm (hx2 ▸ h.2.2)
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (isClosed_moveBox.isOpen_compl.mem_nhds h0)] with s hs
    exact cubeMove_of_notMem hw hr hs

omit hw hr hr₀ in
theorem boxToCubeLinear_front {k : ℕ} (T : TangleB (m + 0) k) :
    boxToCubeLinear (g := m) (f := 0) T (0, -1, 0) =
      -EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
  ext j
  fin_cases j <;> simp [boxToCubeLinear]

/-- A tube round a bent straight arc is carried to one round the bent strand. -/
theorem isTubeAlong_cubeMove (a : Fin m) {L : ℝ × ℂ → Space}
    (hL : IsTubeAlong
      (fun t => boxToCube (g := m) (f := 0)
        (isDrawing_bent (w := ([] : BraidWord m)) toPerm_ofWord_nil).tangle.toTangleB
          ((isDrawing_bent (w := ([] : BraidWord m)) toPerm_ofWord_nil).tangle.arc a t))
      (fun t => boxToCubeLinear (g := m) (f := 0)
        (isDrawing_bent (w := ([] : BraidWord m)) toPerm_ofWord_nil).tangle.toTangleB
          ((isDrawing_bent (w := ([] : BraidWord m)) toPerm_ofWord_nil).tangle.arcFrame a t))
      (Icc 0 1) L) (hd : ∀ p, L p ∈ cubeDomain m r) :
    IsTubeAlong
      (fun t => boxToCube (g := m) (f := 0) (isDrawing_bent hw).tangle.toTangleB
        ((isDrawing_bent hw).tangle.arc a t))
      (fun t => boxToCubeLinear (g := m) (f := 0) (isDrawing_bent hw).tangle.toTangleB
        ((isDrawing_bent hw).tangle.arcFrame a t))
      (Icc 0 1) (cubeMove w r ∘ L) := by
  refine hL.map (fun p => contDiffAt_cubeMove hw hr (hd p)) fun t ht => ?_
  obtain ⟨hcore, -⟩ := hL.2 t ht
  set q := boxToCube (g := m) (f := 0)
    (isDrawing_bent (w := ([] : BraidWord m)) toPerm_ofWord_nil).tangle.toTangleB
      ((isDrawing_bent (w := ([] : BraidWord m)) toPerm_ofWord_nil).tangle.arc a t) with hq
  have hqd : q ∈ cubeDomain m r := (show L (t, 0) = q from hcore) ▸ hd _
  have hF := ((contDiffAt_cubeMove hw hr hqd).differentiableAt (by simp)).hasFDerivAt
  refine ⟨(cubeMove_arc hw hr₀ hr a t).symm, ?_, ?_⟩
  · have h1 := ((contDiff_boxToCube_comp (g := m) (f := 0)
      (isDrawing_bent (w := ([] : BraidWord m)) toPerm_ofWord_nil).tangle.toTangleB
      ((isDrawing_bent (w := ([] : BraidWord m)) toPerm_ofWord_nil).tangle.arc_contDiff a)
        ).differentiable (by simp) t).hasDerivAt
    have h2 := hF.comp_hasDerivAt t h1
    rw [← h2.deriv]
    exact congrArg (fun φ => deriv φ t) (funext fun s => (cubeMove_arc hw hr₀ hr a s).symm)
  · have hqx : q = chartInv m ((straight m 0).toFun a (slabHeight (1 - 3 * t))) := by
      rw [hq, boxToCube_drawnArc toPerm_ofWord_nil, braidTangle_nil_toFun]
    have h2 := hF.comp_hasDerivAt_of_eq (0 : ℝ)
      (((hasDerivAt_id' (0 : ℝ)).smul_const
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).const_add q)
      (by simp)
    have h3 := hasDerivAt_cubeMove_side hw hr₀ hr a _ (slabHeight_mem (1 - 3 * t))
    rw [← hqx] at h3
    have h4 := (h2.congr_deriv (congrArg _ (one_smul ℝ _))).unique h3
    show boxToCubeLinear (g := m) (f := 0) _ (0, -1, 0) =
      fderiv ℝ (cubeMove w r) q (boxToCubeLinear (g := m) (f := 0) _ (0, -1, 0))
    rw [boxToCubeLinear_front, boxToCubeLinear_front, map_neg]
    exact congrArg Neg.neg h4.symm

/-- **Tubes round the bent straight arcs and round the bent strands.** -/
theorem exists_bentTubes (hi : InjOn (strandGerm w r) (germDomain m r)) :
    ∃ K₀ K : ArcIndex m 0 → ℝ × ℂ → Space,
      AreTubesOf (isDrawing_bent (w := ([] : BraidWord m)) toPerm_ofWord_nil).tangle K₀
        Fin.elim0 ∧
      AreTubesOf (isDrawing_bent hw).tangle K Fin.elim0 ∧
      (∀ a p, K₀ a p ∈ cubeDomain m r) ∧ ∀ a p, K a p = cubeMove w r (K₀ a p) := by
  set h₀ := isDrawing_bent (w := ([] : BraidWord m)) toPerm_ofWord_nil
  obtain ⟨K₁, J₁, hT₁, -⟩ := h₀.hasStandardEnds_tangle.exists_areTubesOf_linear_ends
    h₀.hasVerticalEnds h₀.isBlackboard_tangle.hasBlackboardEnds
  set C : Set Space := chartInv m '' (moveBox m \ ⋃ p : Fin m, {u | ‖lineCoord p u‖ < r})
  have hC : IsCompact C :=
    (isCompact_moveBox.diff (isOpen_iUnion fun p => isOpen_lineTube p r)).image_of_continuousOn
      fun x hx => (contDiffAt_chartInv
        ⟨by linarith [hx.1.2.2.1], by linarith [hx.1.2.2.2]⟩).continuousAt.continuousWithinAt
  obtain ⟨K₂, J₂, hT₂, hdisj⟩ := hT₁.exists_disjoint_tubeSet hC
    (fun q ⟨x, hx, e⟩ => e ▸ (chartInv_mem_openCube hx.1).2.2)
    (fun a t ht ⟨x, hx, e⟩ => by
      refine hx.2 (mem_iUnion.2 ⟨finSumFinEquiv a, ?_⟩)
      rw [((hT₁.1 a).2 t ht).1] at e
      have := congrArg (chart m) e
      rw [chart_chartInv ⟨by linarith [hx.1.2.2.1], by linarith [hx.1.2.2.2]⟩,
        chart_bentLine] at this
      show ‖lineCoord (finSumFinEquiv a : Fin m) x‖ < r
      rw [this]
      exact (norm_eq_zero.2 (lineCoord_straight _ _)).trans_lt hr₀)
    fun j => j.elim0
  have hdom : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : ℂ, ‖v‖ ≤ 2 → K₂ a (t, v) ∈ cubeDomain m r := by
    intro a t ht v hv
    by_contra hn
    obtain ⟨hm, htube⟩ := not_or.1 hn
    exact disjoint_left.1 hdisj (hT₂.mem_tubeSet_arc a ht hv)
      ⟨_, ⟨not_not.1 hm, htube⟩, chartInv_chart _⟩
  choose L hL hLd hLe using fun a =>
    (exists_confined (hT₂.1 a).1 isOpen_cubeDomain (hdom a)).1
  have hval : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : ℂ, ‖v‖ ≤ 2 → L a (t, v) = K₂ a (t, v) :=
    fun a t ht v hv => (hLe a t ht v hv).self_of_nhds
  have htube : ∀ a, IsTubeAlong _ _ (Icc (0 : ℝ) 1) (L a) := fun a =>
    (hT₂.1 a).congr (hL a) fun t ht => hLe a t ht 0 (by simp)
  have hfix : ∀ a v, ‖v‖ ≤ 2 → ∀ e : Bool,
      cubeMove w r (endPoint (g := m) (f := 0) a e v : Space) = endPoint a e v := fun a v hv e => by
    refine cubeMove_of_notMem_openCube hw hr fun h => ?_
    have h2 := h.2.2
    rw [coe_endPoint a e hv] at h2
    cases hh : a.isTop <;> simp [hh, faceHeight] at h2
  refine ⟨L, fun a => cubeMove w r ∘ L a,
    ⟨htube, fun j => j.elim0, fun a v hv => ?_, fun a t ht v hv => ?_, fun j => j.elim0, ?_,
      fun p => p.1.elim0, fun _ j => j.elim0⟩,
    ⟨fun a => isTubeAlong_cubeMove hw hr₀ hr (finSumFinEquiv a) (htube a) (hLd a),
      fun j => j.elim0, fun a v hv => ?_, fun a t ht v hv => ?_, fun j => j.elim0, ?_,
      fun p => p.1.elim0, fun _ j => j.elim0⟩, hLd, fun _ _ => rfl⟩
  · rw [hval a 0 (by simp) v hv, hval a 1 (by simp) v hv]
    exact hT₂.2.2.1 a v hv
  · rw [hval a t (Ioo_subset_Icc_self ht) v hv]
    exact hT₂.2.2.2.1 a t ht v hv
  · exact hT₂.2.2.2.2.2.1.congr fun p hp => (hval p.1 p.2.1 hp.1 p.2.2 hp.2).symm
  · show cubeMove w r (L a (0, v)) = _ ∧ cubeMove w r (L a (1, v)) = _
    rw [hval a 0 (by simp) v hv, hval a 1 (by simp) v hv, (hT₂.2.2.1 a v hv).1,
      (hT₂.2.2.1 a v hv).2]
    exact ⟨hfix a v hv false, hfix a v hv true⟩
  · refine cubeMove_mem_openCube hw hr ?_ (hLd a _)
    rw [hval a t (Ioo_subset_Icc_self ht) v hv]
    exact hT₂.2.2.2.1 a t ht v hv
  · refine fun p hp p' hp' e => ?_
    refine (hT₂.2.2.2.2.2.1.congr fun p hp => (hval p.1 p.2.1 hp.1 p.2.2 hp.2).symm) hp hp' ?_
    exact injOn_cubeMove hi (hLd p.1 _) (hLd p'.1 _) e

end germ

end FiniteTypeFoundations.LineCap

end
