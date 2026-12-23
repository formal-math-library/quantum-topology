import Canon.CobordismGeneral.Generation.Proofs.Legs.StarFrames
import Canon.CobordismGeneral.Generation.Proofs.Legs.StarScale
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarBlow
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarPart

/-!
# The velocity of the collar under a blow-up across the axis

In a chart of a collared star with its fold on the wall the velocity of the collar near the wall
has no component along the axis and moves no row.  So the blown difference moves with the first
position only along it, the zoomed last time at twice the blown first position, and the frames
carried along the shrink keep their first positions on the wall, through scale zero.

## Main definitions

* `CobordismProgram.Transfer.collarLift`: the coordinates of the velocity.
* `CobordismProgram.Transfer.collarRegion`: where it is tangent, a neighbourhood of the wall.

## Main results

* `CobordismProgram.Transfer.fibreDeriv_axisBlow_collarLift`: the blown difference.
* `CobordismProgram.Transfer.fibreDeriv_scaledTimes_collarLift`: the scaled times.
* `CobordismProgram.Transfer.headCoord_fibreDeriv_axisBlow_blowFrame`: the frames on the wall.
-/

open Set Filter Function Canon Canon.Bordism CobordismLow
open CobordismGeneral (labelType CriticalData)
open CobordismGeneral.Generation (Coord BirthChart axisBlow axisScale axisZoom blowDom blowFrame
  pushBasis axisPush axisVector rowPart scaledTimes scaledDom lowerPart IsAxisPatch)
open CobordismGeneral.Sites (inclLinear_fst frameCoords frameCoords_combination)
open CobordismLow.Sites (dotMap dotMap_apply)
open CobordismProgram.Collar (HasCollar collarVec)
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Transfer

variable {j m N : ℕ} {k : Fin (j + 2) → ℕ} {a : SimplexCategory} {p : Fin (j + 2)}
  {Q : CriticalData (j + 2) → Prop}
  {σ : StructuredFamily (fieldStructure (labelType (j + 2))) m k a}

/-- A vector sent to the velocity of the collar reads the first position and the last time. -/
theorem dotMap_eq_headCoord {z w : (Fin N → ℝ) × Coord (j + 2)} {y : ℝ}
    (hz : inclLinear (j + 2) N z = collarVec (j + 1) y) :
    dotMap z w = headCoord N w.1 + 2 * y * w.2 (Fin.last (j + 1)) := by
  have hx : ∀ i : Fin N, z.1 i = Pi.single (M := fun _ ↦ ℝ) 0 1 (i : ℕ) := fun i ↦ by
    simpa [inclLinear, collarVec, i.2] using congrArg (fun e : Ambient (j + 2) ↦ e.1 i) hz
  have ht : z.2 = Pi.single (Fin.last (j + 1)) (2 * y) := congrArg Prod.snd hz
  rw [dotMap_apply]
  rcases N with _ | N
  · simp [headCoord, ht, Pi.single_apply]
  · simp [headCoord, ht, hx, Pi.single_apply]

/-- A vector with no component along the axis is scaled. -/
theorem axisScale_eq_smul {v : Coord (j + 2)} (hv : v p = 0) (r : ℝ) :
    axisScale p r v = r • v := by
  rw [CobordismGeneral.Generation.axisScale_apply, hv, Pi.single_zero, zero_add,
    CobordismGeneral.Generation.axisCross_eq_self p hv]

variable (C : BirthChart p Q σ)

/-- The first position in the coordinates of a chart. -/
def chartHead (q : Coord (j + 2) × Canon.TopologicalSimplex a.len) : ℝ :=
  headCoord C.size (C.map q).1

/-- The coordinates of the velocity of the collar. -/
def collarLift (q : Coord (j + 2) × Canon.TopologicalSimplex a.len) : Coord (j + 2) :=
  frameCoords (pushBasis C.map q) (projLinear (j + 2) C.size (collarVec (j + 1) (chartHead C q)))

/-- Where the velocity of the collar is tangent, with a neighbourhood. -/
def collarRegion : Set (Coord (j + 2) × Canon.TopologicalSimplex a.len) :=
  interior {q | q ∈ C.dom ∧ collarVec (j + 1) (chartHead C q) ∈
    verticalTangent σ.family.total (inclPoint C.size (C.map q, q.2))}

variable {C} {q : Coord (j + 2) × Canon.TopologicalSimplex a.len}

/-- The first position of a point of the chart in `ℝ^∞`. -/
theorem inclPoint_fst_zero :
    ((inclPoint C.size (C.map q, q.2)).1).1 0 = chartHead C q := by
  simp only [inclPoint_eq, chartHead]
  exact (headCoord_eq (C.map q).1 (C.map q).2).symm

/-- **The region is a neighbourhood of the wall.** -/
theorem mem_collarRegion (hcol : HasCollar σ) (hq : q ∈ C.dom) (h0 : chartHead C q = 0) :
    q ∈ collarRegion C := by
  have hc : ContinuousAt (fun q ↦ inclPoint C.size (C.map q, q.2)) q :=
    ((continuous_inclPoint C.size).comp_continuousOn
      (C.isPatch.smooth.continuousOn.prodMk continuousOn_snd)).continuousAt
      (C.isPatch.isOpen.mem_nhds hq)
  refine mem_interior_iff_mem_nhds.2 ?_
  filter_upwards [C.isPatch.isOpen.mem_nhds hq, hc.eventually
    (hcol.product ⟨_, (C.isPatch.mem_inter hq).2⟩
      (inclPoint_fst_zero.trans h0)).eventually_nhds] with q' h₁ h₂
  refine ⟨h₁, ?_⟩
  have h := Collar.collarVec_mem_verticalTangent (C.isPatch.mem_inter h₁).2 h₂
  rwa [inclPoint_fst_zero] at h

/-- It lies in the domain. -/
theorem collarRegion_subset : collarRegion C ⊆ C.dom := fun _ hq ↦ (interior_subset hq).1

/-- **The coordinates are sent to the velocity.** -/
theorem fibreDeriv_collarLift (hq : q ∈ collarRegion C) :
    inclLinear (j + 2) C.size (fibreDeriv C.map q (collarLift C q)) =
      collarVec (j + 1) (chartHead C q) := by
  obtain ⟨hd, ht⟩ := interior_subset hq
  rw [C.isPatch.verticalTangent_eq (q := q) hd] at ht
  obtain ⟨_, ⟨e, rfl⟩, he⟩ := ht
  have hl : collarLift C q = e := by
    rw [collarLift, ← he]
    refine (congrArg _ (projLinear_inclLinear _)).trans ?_
    refine (congrArg _ (CobordismGeneral.Generation.fibreDeriv_eq_sum e)).trans ?_
    exact frameCoords_combination
      (CobordismGeneral.Generation.linearIndependent_pushBasis
        (C.isPatch.injective_fibreDeriv q hd)) e
  rw [hl]
  exact he

/-- The times of the velocity. -/
theorem fibreDeriv_collarLift_snd (hq : q ∈ collarRegion C) :
    (fibreDeriv C.map q (collarLift C q)).2 =
      Pi.single (Fin.last (j + 1)) (2 * chartHead C q) :=
  congrArg Prod.snd (fibreDeriv_collarLift hq)

/-- **It has no component along the axis.** -/
theorem collarLift_self (hq : q ∈ collarRegion C) : collarLift C q p = 0 := by
  rw [← CobordismGeneral.Generation.fibreDeriv_axisTime p (Fin.last j).castSucc C.isPatch.isOpen
    C.isPatch.smooth C.time_axis (collarRegion_subset hq) (collarLift C q),
    fibreDeriv_collarLift_snd hq,
    Pi.single_eq_of_ne (Fin.castSucc_lt_last _).ne]

/-- **It moves no row.** -/
theorem rowPart_collarLift (hq : q ∈ collarRegion C)
    (ha : (Pi.single p (q.1 p), q.2) ∈ C.dom) : rowPart p (collarLift C q) = 0 := funext fun r ↦ by
  by_cases hr : (r : ℕ) < j ∧ j ≤ (r : ℕ) + p
  · have hd := collarRegion_subset hq
    have e := C.isAxisPatch.fibreDeriv_row (v := collarLift C q) hd ha hr.1 hr.2
    rw [CobordismGeneral.Generation.fibreDeriv_snd_apply C.isPatch.smooth hd,
      fibreDeriv_collarLift_snd hq, collarLift_self hq,
      Pi.single_eq_of_ne (fun e ↦ by simp [e] at hr)] at e
    simpa using e.symm
  · exact CobordismGeneral.Generation.rowPart_of_not p hr _

/-- The coordinates of the velocity are continuous. -/
theorem continuousOn_collarLift : ContinuousOn (collarLift C) C.dom := by
  have hv : ContinuousOn (pushBasis C.map) C.dom := continuousOn_pi.2 fun i ↦
    (C.isPatch.smooth.fibreDeriv C.isPatch.isOpen).continuousOn.clm_apply continuousOn_const
  have hc : Continuous fun y : ℝ ↦ collarVec (j + 1) y :=
    continuous_const.prodMk ((continuous_single (A := fun _ : Fin (j + 2) ↦ ℝ)
      (Fin.last (j + 1))).comp (continuous_const.mul continuous_id))
  have hh : ContinuousOn (chartHead C) C.dom :=
    (headCoord C.size).continuous.comp_continuousOn C.isPatch.smooth.continuousOn.fst
  have hx : ContinuousOn (fun q ↦ projLinear (j + 2) C.size (collarVec (j + 1) (chartHead C q)))
      C.dom := ((projLinear (j + 2) C.size).continuous.comp hc).comp_continuousOn hh
  exact ContinuousOn.comp (f := fun q ↦
      (pushBasis C.map q, projLinear (j + 2) C.size (collarVec (j + 1) (chartHead C q))))
    CobordismGeneral.Generation.contDiffOn_frameCoords.continuousOn (hv.prodMk hx)
    fun q hq ↦ (CobordismGeneral.Sites.isUnit_det_dotGram
      (CobordismGeneral.Generation.linearIndependent_pushBasis
        (C.isPatch.injective_fibreDeriv q hq))).ne_zero

section Wall

variable (hwall : FoldOnWall σ) {s : Canon.TopologicalSimplex a.len} {X : ℝ}
include hwall

/-- The axis is on the wall. -/
theorem chartHead_single (hX : (Pi.single p X, s) ∈ C.dom) :
    chartHead C (Pi.single p X, s) = 0 := by
  have h := (foldOnWall_iff C).1 hwall s X hX
  refine (headCoord_eq (C.map (Pi.single p X, s)).1 (C.map (Pi.single p X, s)).2).trans ?_
  simpa [CobordismGeneral.Generation.BirthChart.axisPoint,
    CobordismGeneral.Generation.axisLine, inclPoint_eq] using h

/-- So is the velocity of the axis. -/
theorem headCoord_fibreDeriv_axis (hX : (Pi.single p X, s) ∈ C.dom) (c : ℝ) :
    headCoord C.size (fibreDeriv C.map (Pi.single p X, s) (Pi.single p c)).1 = 0 := by
  have hl : HasDerivAt (fun Y : ℝ ↦ (Pi.single p Y : Coord (j + 2))) (Pi.single p 1) X := by
    simpa using ((ContinuousLinearMap.single ℝ (fun _ : Fin (j + 2) ↦ ℝ) p).hasFDerivAt
      (x := X)).hasDerivAt
  have h₁ := ((headCoord C.size).comp (ContinuousLinearMap.fst ℝ (Fin C.size → ℝ)
    (Coord (j + 2)))).hasFDerivAt.comp_hasDerivAt X
      ((C.isPatch.smooth.hasFDerivAt (q := (Pi.single p X, s)) hX).comp_hasDerivAt X hl)
  have h₂ := (hasDerivAt_const X (0 : ℝ)).congr_of_eventuallyEq
    (f₁ := fun Y : ℝ ↦ chartHead C (Pi.single p Y, s))
    (eventually_of_mem ((C.isPatch.isOpen.preimage
      ((continuous_single p).prodMk continuous_const)).mem_nhds hX)
      fun Y hY ↦ chartHead_single hwall hY)
  have e : fibreDeriv C.map (Pi.single p X, s) (Pi.single p c) =
      c • fibreDeriv C.map (Pi.single p X, s) (Pi.single p 1) := by
    rw [← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one]
  rw [e, Prod.smul_fst, map_smul]
  exact smul_eq_zero_of_right _ (h₁.unique h₂)

variable {u : Coord (j + 2)} {r : ℝ}

/-- The first position of the scaled point is the scaled blown one. -/
theorem chartHead_axisScale (hu : (u, s, r) ∈ blowDom p C.dom) :
    chartHead C (axisScale p r u, s) = r * headCoord C.size (axisBlow p C.map (u, s, r)).1 := by
  have e : chartHead C (Pi.single p (u p), s) = 0 := chartHead_single hwall hu.1
  simp only [chartHead] at e ⊢
  rw [← CobordismGeneral.Generation.smul_axisBlow p (φ := C.map) (u := u) (s := s) (r := r),
    Prod.fst_add, Prod.smul_fst, map_add, map_smul, smul_eq_mul, e, add_zero]

omit hwall in
/-- **The blown difference moves as the scaled point.** -/
theorem fibreDeriv_axisBlow_collarLift (hu : (u, s, r) ∈ blowDom p C.dom)
    (hq : (axisScale p r u, s) ∈ collarRegion C) :
    fibreDeriv (axisBlow p C.map) (u, s, r) (collarLift C (axisScale p r u, s)) =
      fibreDeriv C.map (axisScale p r u, s) (collarLift C (axisScale p r u, s)) := by
  have hp := collarLift_self hq
  set e := collarLift C (axisScale p r u, s)
  rcases eq_or_ne r 0 with rfl | hr
  · rw [CobordismGeneral.Generation.fibreDeriv_axisBlow_zero p C.isPatch.isOpen C.isPatch.smooth hu
      hp, CobordismGeneral.Generation.axisScale_zero]
  · rw [CobordismGeneral.Generation.fibreDeriv_axisBlow_of_ne p C.isPatch.isOpen C.isPatch.smooth
      hu hr, hp, Pi.single_zero, map_zero, sub_zero, axisScale_eq_smul hp, map_smul,
      inv_smul_smul₀ hr]

/-- The zoomed last time moves at twice the blown first position. -/
theorem fibreDeriv_axisZoom_collarLift (hu : (u, s, r) ∈ blowDom p C.dom)
    (hq : (axisScale p r u, s) ∈ collarRegion C) :
    fibreDeriv (axisZoom p C.func) (u, s, r) (collarLift C (axisScale p r u, s)) =
      2 * headCoord C.size (axisBlow p C.map (u, s, r)).1 := by
  have hne : ∀ t, t ≠ 0 → (u, s, t) ∈ blowDom p C.dom →
      (axisScale p t u, s) ∈ collarRegion C →
        fibreDeriv (axisZoom p C.func) (u, s, t) (collarLift C (axisScale p t u, s)) =
          2 * headCoord C.size (axisBlow p C.map (u, s, t)).1 := fun t ht hut hqt ↦ by
    have hp := collarLift_self hqt
    rw [CobordismGeneral.Generation.fibreDeriv_axisZoom_of_ne p C.smooth C.axis u s ht, hp,
      Pi.single_zero, map_zero, sub_zero, axisScale_eq_smul hp, map_smul,
      ← C.isAxisPatch.fibreDeriv_last hut.2,
      CobordismGeneral.Generation.fibreDeriv_snd_apply C.isPatch.smooth hut.2,
      fibreDeriv_collarLift_snd hqt, Pi.single_eq_same, chartHead_axisScale hwall hut,
      smul_eq_mul]
    field_simp
  rcases eq_or_ne r 0 with rfl | hr
  · have hS : Continuous fun t : ℝ ↦ ((axisScale p t u, s) :
        Coord (j + 2) × Canon.TopologicalSimplex a.len) := by
      simp only [CobordismGeneral.Generation.axisScale_apply]
      fun_prop
    have hl : Continuous fun t : ℝ ↦ (u, s, t) := by fun_prop
    have hB := CobordismGeneral.Generation.isOpen_blowDom p C.isPatch.isOpen
    refine ((ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (f := fun t ↦ fibreDeriv (axisZoom p C.func) (u, s, t) (collarLift C (axisScale p t u, s)))
      (g := fun t ↦ 2 * headCoord C.size (axisBlow p C.map (u, s, t)).1) ?_ ?_).1
      (eventually_nhdsWithin_iff.2 (eventually_of_mem (inter_mem ((hB.preimage hl).mem_nhds hu)
        ((isOpen_interior.preimage hS).mem_nhds hq))
        fun t ht h0 ↦ hne t h0 ht.1 ht.2))).eq_of_nhds
    · exact ContinuousAt.clm_apply
        ((((CobordismGeneral.Generation.isSmoothAlongFibres_axisZoom p C.smooth).fibreDeriv
          isOpen_univ).continuousOn.continuousAt univ_mem).comp hl.continuousAt)
        ((continuousOn_collarLift.continuousAt (C.isPatch.isOpen.mem_nhds hu.2)).comp
          (f := fun t : ℝ ↦ (axisScale p t u, s)) hS.continuousAt)
    · exact continuousAt_const.mul ((headCoord C.size).continuous.continuousAt.comp
        (((CobordismGeneral.Generation.isSmoothAlongFibres_axisBlow p C.isPatch.isOpen
          C.isPatch.smooth).continuousOn.continuousAt (hB.mem_nhds hu)).comp
            (f := fun t : ℝ ↦ (u, s, t)) hl.continuousAt).fst)
  · exact hne r hr hu hq

/-- **The scaled times move in the last one only.** -/
theorem fibreDeriv_scaledTimes_collarLift {c : ℝ}
    (hu : (u, s, r, c) ∈ scaledDom p C.dom) (hq : (axisScale p r u, s) ∈ collarRegion C) :
    fibreDeriv (scaledTimes p (fun q ↦ (C.map q).2) C.func) (u, s, r, c)
        (collarLift C (axisScale p r u, s)) =
      Pi.single (Fin.last (j + 1)) (c * (2 * headCoord C.size (axisBlow p C.map (u, s, r)).1)) := by
  have hp := collarLift_self hq
  funext i
  rcases eq_or_ne i (Fin.last (j + 1)) with rfl | hi
  · rw [C.isAxisPatch.fibreDeriv_scaledTimes_last hu, hp, Pi.single_zero, map_zero, zero_add,
      fibreDeriv_axisZoom_collarLift hwall hu hq, Pi.single_eq_same]
  · rw [C.isAxisPatch.fibreDeriv_scaledTimes_of_ne hu hi, Pi.single_eq_of_ne hi,
      rowPart_collarLift hq (by simpa using hu.1), Pi.zero_apply, mul_zero, add_zero,
      axisScale_eq_smul hp, map_smul, Pi.smul_apply,
      CobordismGeneral.Generation.fibreDeriv_snd_apply C.isPatch.smooth hu.2,
      fibreDeriv_collarLift_snd hq, Pi.single_eq_of_ne hi, smul_zero]

/-- **On the wall the frames carried along the shrink keep their first positions**, through
scale zero. -/
theorem headCoord_fibreDeriv_axisBlow_blowFrame (hu : (u, s, r) ∈ blowDom p C.dom)
    (hq : (axisScale p r u, s) ∈ collarRegion C)
    (hD : headCoord C.size (axisBlow p C.map (u, s, r)).1 = 0)
    {K : Coord (j + 2) × Canon.TopologicalSimplex a.len → Fin (j + 2) → Coord (j + 2)}
    (hK : ContinuousOn K C.dom) (i : Fin (j + 2)) :
    headCoord C.size (fibreDeriv (axisBlow p C.map) (u, s, r)
        (blowFrame p (Fin.last j).castSucc C.map K (u, s, r) i)).1 =
      headCoord C.size (fibreDeriv C.map (axisScale p r u, s) (K (axisScale p r u, s) i)).1 := by
  set x := (Fin.last j).castSucc
  set H : ℝ → ℝ := fun t ↦ headCoord C.size (fibreDeriv (axisBlow p C.map) (u, s, t)
    (blowFrame p x C.map K (u, s, t) i)).1
  set G : ℝ → ℝ := fun t ↦
    headCoord C.size (fibreDeriv C.map (axisScale p t u, s) (K (axisScale p t u, s) i)).1 +
      (1 - t) * K (axisScale p t u, s) i p * (2 * headCoord C.size (axisBlow p C.map (u, s, t)).1 *
        ((fibreDeriv C.map (Pi.single p (u p), s) (Pi.single p 1)).2 (Fin.last (j + 1)) -
          (fibreDeriv C.map (axisScale p t u, s) (axisVector p x C.map (axisScale p t u, s))).2
            (Fin.last (j + 1))))
  suffices H r = G r by simpa [H, G, hD] using this
  have hne : ∀ t, t ≠ 0 → (u, s, t) ∈ blowDom p C.dom →
      (axisScale p t u, s) ∈ collarRegion C → H t = G t := fun t ht hut hqt ↦ by
    have hV : fibreDeriv (axisBlow p C.map) (u, s, t) (blowFrame p x C.map K (u, s, t) i) =
        t⁻¹ • (fibreDeriv C.map (axisScale p t u, s)
            (t • K (axisScale p t u, s) i + ((1 - t) * K (axisScale p t u, s) i p) •
              axisVector p x C.map (axisScale p t u, s)) -
          fibreDeriv C.map (Pi.single p (u p), s)
            (Pi.single p (blowFrame p x C.map K (u, s, t) i p))) := by
      rw [CobordismGeneral.Generation.fibreDeriv_axisBlow_of_ne p C.isPatch.isOpen
        C.isPatch.smooth hut ht, CobordismGeneral.Generation.axisScale_blowFrame p x
          C.isPatch.isOpen C.isPatch.smooth C.time_axis C.isPatch.injective_fibreDeriv hut]
    have hdot := CobordismGeneral.Generation.dotMap_axisVector p x
      (CobordismGeneral.Generation.fibreDeriv_axisTime p x C.isPatch.isOpen C.isPatch.smooth
        C.time_axis hut.2) (C.isPatch.injective_fibreDeriv _ hut.2) (collarLift_self hqt)
    rw [dotMap_eq_headCoord (fibreDeriv_collarLift hqt),
      dotMap_eq_headCoord (fibreDeriv_collarLift hqt), chartHead_axisScale hwall hut] at hdot
    simp only [axisPush, CobordismGeneral.Generation.axisScale_self,
      headCoord_fibreDeriv_axis hwall hut.1, zero_add] at hdot
    simp only [H, G, hV, Prod.smul_fst, map_smul, Prod.fst_sub, map_sub, map_add, Prod.fst_add,
      headCoord_fibreDeriv_axis hwall hut.1, smul_eq_mul, sub_zero]
    field_simp
    linear_combination (1 - t) * K (axisScale p t u, s) i p * hdot
  rcases eq_or_ne r 0 with rfl | hr
  · have hS : Continuous fun t : ℝ ↦ ((axisScale p t u, s) :
        Coord (j + 2) × Canon.TopologicalSimplex a.len) := by
      simp only [CobordismGeneral.Generation.axisScale_apply]
      fun_prop
    have hl : Continuous fun t : ℝ ↦ (u, s, t) := by fun_prop
    have hB := CobordismGeneral.Generation.isOpen_blowDom p C.isPatch.isOpen
    have hX := CobordismGeneral.Generation.isSmoothAlongFibres_axisBlow p C.isPatch.isOpen
      C.isPatch.smooth
    have hw : ContinuousAt (fun t ↦ K (axisScale p t u, s) i) 0 :=
      (continuous_apply i).continuousAt.comp ((hK.continuousAt
        (C.isPatch.isOpen.mem_nhds hu.2)).comp (f := fun t : ℝ ↦ (axisScale p t u, s))
          hS.continuousAt)
    have hd : ContinuousAt (fun t ↦ fibreDeriv C.map (axisScale p t u, s)) 0 :=
      ((C.isPatch.smooth.fibreDeriv C.isPatch.isOpen).continuousOn.continuousAt
        (C.isPatch.isOpen.mem_nhds hu.2)).comp (f := fun t : ℝ ↦ (axisScale p t u, s))
          hS.continuousAt
    have hξ : ContinuousAt (fun t ↦ axisVector p x C.map (axisScale p t u, s)) 0 :=
      ((CobordismGeneral.Generation.isSmoothAlongFibres_axisVector p x C.isPatch.isOpen
        C.isPatch.smooth C.time_axis C.isPatch.injective_fibreDeriv).continuousOn.continuousAt
        ((CobordismGeneral.Generation.isOpen_axisDom p C.isPatch.isOpen).mem_nhds
          (CobordismGeneral.Generation.mem_blowDom_axisDom p hu).2)).comp
        (f := fun t : ℝ ↦ (axisScale p t u, s)) hS.continuousAt
    refine ((ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE (f := H) (g := G) ?_ ?_).1
      (eventually_nhdsWithin_iff.2 (eventually_of_mem (inter_mem ((hB.preimage hl).mem_nhds hu)
        ((isOpen_interior.preimage hS).mem_nhds hq))
        fun t ht h0 ↦ hne t h0 ht.1 ht.2))).eq_of_nhds
    · exact (headCoord C.size).continuous.continuousAt.comp (ContinuousAt.clm_apply
        (((hX.fibreDeriv hB).continuousOn.continuousAt (hB.mem_nhds hu)).comp
          (f := fun t : ℝ ↦ (u, s, t)) hl.continuousAt)
        (((continuous_apply i).continuousAt.comp
          ((CobordismGeneral.Generation.continuousOn_blowFrame p x C.isPatch.isOpen
            C.isPatch.smooth C.time_axis C.isPatch.injective_fibreDeriv hK).continuousAt
            (hB.mem_nhds hu))).comp (f := fun t : ℝ ↦ (u, s, t)) hl.continuousAt)).fst
    · refine ((headCoord C.size).continuous.continuousAt.comp (hd.clm_apply hw).fst).add
        (((continuousAt_const.sub continuousAt_id).mul
          ((continuous_apply p).continuousAt.comp hw)).mul ?_)
      exact (continuousAt_const.mul ((headCoord C.size).continuous.continuousAt.comp
        ((hX.continuousOn.continuousAt (hB.mem_nhds hu)).comp
          (f := fun t : ℝ ↦ (u, s, t)) hl.continuousAt).fst)).mul
        (continuousAt_const.sub ((continuous_apply (A := fun _ : Fin (j + 2) ↦ ℝ)
          (Fin.last (j + 1))).continuousAt.comp (hd.clm_apply hξ).snd))
  · exact hne r hr hu hq

end Wall

end CobordismProgram.Transfer
