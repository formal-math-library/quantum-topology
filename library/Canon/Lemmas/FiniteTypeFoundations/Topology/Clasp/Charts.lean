/-
Maps of convex sets into the exterior of a row of clasps, in the turned coordinates of a slab.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.Clasp.ModelExterior
import Canon.Lemmas.FiniteTypeFoundations.Topology.Dig

/-!
# Charts into the exterior of a row of clasps

In the turned coordinates of a slab, seen from either face, the two hooks are the round hook
hanging in the plane `x = 0` and the one standing in the plane `y = 0`.  Each of a few regions
missing both is the image of a retraction of a space of coordinates, hence gives a map of a convex
set into the exterior, along which paths with the same ends are homotopic.

## Main definitions

* `FiniteTypeFoundations.Clasp.slabChart`: a map into the exterior from a retraction.
* `FiniteTypeFoundations.Clasp.legPoint`, `bandPoint`, `lowPoint`, `ringPoint`: the regions.
-/

open Set Topology Real

noncomputable section

namespace FiniteTypeFoundations

namespace Clasp

/-- A point of the turned coordinates outside both round hooks. -/
def IsClear (p : ℝ × ℝ × ℝ) : Prop :=
  p ∉ roundTop ∧ turnHalf p ∉ roundTop

theorem isClear_faceTurn {top : Bool} {p : ℝ × ℝ × ℝ} :
    IsClear (faceTurn top p) ↔ IsClear p := by
  cases top
  · simp only [IsClear, faceTurn, turnHalf_turnHalf, and_comm]
  · exact Iff.rfl

theorem sq_le_of_notMem_roundTop {p : ℝ × ℝ × ℝ}
    (h : p.2.2 ≤ 240 → (20 * radiusScale p.2.2) ^ 2 ≤ (hookGauge p.2 - 60) ^ 2 + p.1 ^ 2) :
    p ∉ roundTop := fun hp => (h hp.1).not_gt hp.2

/-- Beside a hook. -/
theorem notMem_roundTop_of_le_abs {p : ℝ × ℝ × ℝ} (h : 20 * radiusScale p.2.2 ≤ |p.1|) :
    p ∉ roundTop := by
  refine sq_le_of_notMem_roundTop fun _ => ?_
  have := mul_self_le_mul_self (show 0 ≤ 20 * radiusScale p.2.2 by
    linarith [(radiusScale_mem p.2.2).1]) h
  nlinarith [sq_abs p.1, sq_nonneg (hookGauge p.2 - 60)]

/-- Inside a hook above the middle. -/
theorem notMem_roundTop_of_le {p : ℝ × ℝ × ℝ} (hz : 0 ≤ p.2.2) (hy : |p.2.1| ≤ 40) :
    p ∉ roundTop := fun hp => by
  have h := (roundTop_bounds hp).2.1
  rw [hookGauge_of_nonneg hz] at h
  linarith [(abs_lt.1 h).1]

/-- The part of a hook within `|y| ≤ 20` is a small bar. -/
theorem bar_bounds {p : ℝ × ℝ × ℝ} (hp : p ∈ roundTop) (hy : |p.2.1| ≤ 20) :
    |p.1| < 5 ∧ p.2.2 ∈ Ioo (-39 : ℝ) (-(33 / 2)) := by
  have hz : p.2.2 < 0 := by
    by_contra h
    exact notMem_roundTop_of_le (not_lt.1 h) (hy.trans (by norm_num)) hp
  have hr := radiusScale_of_le (show p.2.2 ≤ 96 by linarith)
  have h := hp.2
  rw [hr] at h
  have hG : |hookGauge p.2 - 60| < 5 :=
    abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg p.1]) (by norm_num)
  rw [abs_lt] at hG
  obtain ⟨h1, h2⟩ := squareGauge_le_hookGauge p.2
  have hX : |p.1| < 5 :=
    abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (hookGauge p.2 - 60)]) (by norm_num)
  refine ⟨hX, ?_, ?_⟩
  · have := le_max_right |p.2.1| (-(5 / 3) * p.2.2)
    simp only [squareGauge] at h1
    linarith
  · rcases max_cases |p.2.1| (-(5 / 3) * p.2.2) with ⟨e, -⟩ | ⟨e, -⟩ <;>
      simp only [squareGauge, e] at h2 <;> linarith

theorem hookGauge_middle {z : ℝ} (hz : z ≤ 0) : hookGauge (0, z) = -(5 / 3) * z := by
  have h0 : hookSlopeIso.symm 0 = 0 := hookSlopeIso.symm_apply_eq.2 (by
    rw [hookSlopeIso_apply, hookSlope_eq (by norm_num), hookSide_zero, zero_div])
  rw [hookGauge, abs_zero, zero_div, h0, zero_add, max_eq_right (by linarith),
    clamp_eq (by norm_num), hookWeight, hookSide_zero]
  norm_num
  ring

/-! ### Into the exterior -/

variable {g : ℕ}

/-- A point of space in the exterior of the row of clasps. -/
def InExterior (g : ℕ) (q : Space) : Prop :=
  q ∈ standardCube ∧ ∀ top, q ∉ claspTubes g top

/-- A point of space as one of the exterior, with a junk value outside. -/
def extPoint (g : ℕ) (q : Space) : (claspBottomTop g).exterior := by
  classical
  exact if h : InExterior g q then ⟨(⟨q, h.1⟩ : standardCube), (coe_mem_exterior_iff (g := g) ⟨q, h.1⟩).2 h.2⟩
    else ⟨(claspBottomTop g).param (facePoint true 0 (-1)),
      (claspBottomTop g).param_mem_exterior true le_rfl (by norm_num)⟩

theorem spacePoint_extPoint {q : Space} (h : InExterior g q) :
    spacePoint (extPoint g q : (claspBottomTop g).carrier) = q := by
  rw [extPoint, dif_pos h]
  rfl

theorem eq_extPoint (x : (claspBottomTop g).exterior) :
    x = extPoint g (spacePoint (x : (claspBottomTop g).carrier)) := by
  have h : InExterior g (spacePoint (x : (claspBottomTop g).carrier)) :=
    ⟨spacePoint_mem _, (coe_mem_exterior_iff _).1 x.2⟩
  exact Subtype.ext (Subtype.ext (spacePoint_extPoint h).symm)

/-- A map into the exterior given in space. -/
def extMap {V : Type*} [TopologicalSpace V] (f : V → Space) (hf : Continuous f)
    (h : ∀ v, InExterior g (f v)) : C(V, (claspBottomTop g).exterior) where
  toFun v := extPoint g (f v)
  continuous_toFun := by
    refine (Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal).continuous_iff.2 ?_
    exact hf.congr fun v => (spacePoint_extPoint (h v)).symm

theorem extMap_apply {V : Type*} [TopologicalSpace V] (f : V → Space) (hf : Continuous f)
    (h : ∀ v, InExterior g (f v)) (v : V) : extMap f hf h v = extPoint g (f v) := rfl

/-- The point of a slab with given turned coordinates in the view of a face. -/
def viewPoint (i : Fin g) (top : Bool) (p : ℝ × ℝ × ℝ) : Space :=
  (chart i).symm (planeTurn (-1) (faceTurn top p))

theorem continuous_viewPoint (i : Fin g) (top : Bool) : Continuous (viewPoint i top) :=
  (chart i).symm.continuous.comp ((continuous_planeTurn (-1)).comp (faceTurn top).continuous)

/-- A point of the turned coordinates within the box of the slab. -/
def InBox (p : ℝ × ℝ × ℝ) : Prop :=
  |p.1| ≤ 120 ∧ |p.2.1| ≤ 240 ∧ |p.2.2| ≤ 240

theorem inBox_planeTurn {c : ℝ} {p : ℝ × ℝ × ℝ} (h : InBox p) : InBox (planeTurn c p) := by
  by_cases hr : 118 ≤ √(p.1 ^ 2 + p.2.1 ^ 2)
  · have e : turnTaper √(p.1 ^ 2 + p.2.1 ^ 2) = 0 :=
      max_eq_left ((min_le_right _ _).trans (by linarith))
    simpa [planeTurn, e] using h
  · rw [not_le] at hr
    set θ := c * planeAngle p.2.2 * turnTaper √(p.1 ^ 2 + p.2.1 ^ 2) with hθ
    have hsq : p.1 ^ 2 + p.2.1 ^ 2 < 118 ^ 2 := (Real.sqrt_lt' (by norm_num)).1 hr
    have e : (p.1 * cos θ - p.2.1 * sin θ) ^ 2 + (p.1 * sin θ + p.2.1 * cos θ) ^ 2 =
        p.1 ^ 2 + p.2.1 ^ 2 := by
      linear_combination (p.1 ^ 2 + p.2.1 ^ 2) * sin_sq_add_cos_sq θ
    refine ⟨?_, ?_, h.2.2⟩
    · show |p.1 * cos θ - p.2.1 * sin θ| ≤ 120
      exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p.1 * sin θ + p.2.1 * cos θ)])
        (by norm_num)
    · show |p.1 * sin θ + p.2.1 * cos θ| ≤ 240
      exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p.1 * cos θ - p.2.1 * sin θ)])
        (by norm_num)

/-- A clear point of the box gives a point of the exterior. -/
theorem inExterior_viewPoint (i : Fin g) (top : Bool) {p : ℝ × ℝ × ℝ}
    (hb : InBox (faceTurn top p)) (hc : IsClear p) : InExterior g (viewPoint i top p) := by
  set q := viewPoint i top p with hq
  have hchart : chart i q = planeTurn (-1) (faceTurn top p) := by
    rw [hq, viewPoint, Homeomorph.apply_symm_apply]
  have hturn : planeTurn 1 (chart i q) = faceTurn top p := by
    rw [hchart]
    simpa using planeTurn_planeTurn (-1) (faceTurn top p)
  obtain ⟨hX, hy, hz⟩ : InBox (chart i q) := hchart ▸ inBox_planeTurn hb
  have hcube : q ∈ standardCube := by
    simp only [chart_apply, abs_mul, abs_of_pos (show (0 : ℝ) < 240 by norm_num)] at hX hy hz
    exact ⟨(abs_zero_lt_one (i := i) (by linarith)).le, by linarith, by linarith⟩
  refine ⟨hcube, fun top' ht => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 ht
  have hji : j = i := by
    obtain ⟨⟨t, w⟩, ⟨-, hw⟩, e⟩ := hj
    by_contra hne
    rw [mem_ball_zero_iff] at hw
    have h := (abs_claspTube_le (faceArc top' j) t (hw.le.trans one_le_two)).1
    rw [pair_faceArc, e] at h
    have hj' := le_abs_chart_of_ne (Ne.symm hne) hX
    rw [chart_apply, abs_mul, abs_of_pos (show (0 : ℝ) < 240 by norm_num)] at hj'
    linarith
  subst hji
  obtain ⟨hc1, hc2⟩ := (isClear_faceTurn (top := top)).2 hc
  obtain ⟨m1, m2⟩ := mem_tube_iff j q hX
  rw [hturn] at m1 m2
  cases top'
  exacts [hc2 (m2.2 hj), hc1 (m1.2 hj)]

/-- The clamping of the view of a face to the box. -/
def clampBox (top : Bool) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (max (-(if top then 120 else 240)) (min (if top then 120 else 240) p.1),
    max (-(if top then 240 else 120)) (min (if top then 240 else 120) p.2.1),
    max (-240) (min 240 p.2.2))

theorem continuous_clampBox (top : Bool) : Continuous (clampBox top) := by
  unfold clampBox; fun_prop

theorem clampBox_of_inBox {top : Bool} {p : ℝ × ℝ × ℝ} (h : InBox (faceTurn top p)) :
    clampBox top p = p := by
  obtain ⟨h0, h1, h2⟩ := h
  rw [abs_le] at h0 h1 h2
  cases top <;>
    simp only [faceTurn, turnHalf_apply, Homeomorph.refl_apply, id_eq] at h0 h1 h2 <;>
    simp only [clampBox, Bool.false_eq_true, ↓reduceIte] <;>
    (rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right (by linarith),
      max_eq_right (by linarith), min_eq_right (by linarith), max_eq_right (by linarith)])

theorem inBox_clampBox (top : Bool) (p : ℝ × ℝ × ℝ) : InBox (faceTurn top (clampBox top p)) := by
  have key : ∀ a x : ℝ, 0 ≤ a → |max (-a) (min a x)| ≤ a := fun a x ha =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  cases top <;>
    simp only [faceTurn, turnHalf_apply, Homeomorph.refl_apply, id_eq, clampBox, InBox,
      Bool.false_eq_true, ↓reduceIte, abs_neg] <;>
    exact ⟨key _ _ (by norm_num), key _ _ (by norm_num), key _ _ (by norm_num)⟩

/-- The chart of a retraction in the view of a face. -/
def slabChart {V : Type*} [TopologicalSpace V] (i : Fin g) (top : Bool) (r : V → ℝ × ℝ × ℝ)
    (hr : Continuous r) (h : ∀ v, InBox (faceTurn top (r v)) ∧ IsClear (r v)) :
    C(V, (claspBottomTop g).exterior) :=
  extMap (fun v => viewPoint i top (r v)) ((continuous_viewPoint i top).comp hr)
    fun v => inExterior_viewPoint i top (h v).1 (h v).2

/-! ### The regions, for a side `σ = ±1` -/

/-- Beside a leg of the hook of the face and under it, pulled in. -/
def legPoint (top : Bool) (σ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let b := clampBox top p
  let x := -σ * b.1
  let y := σ * b.2.1
  let m := min (max (20 - y) 0) (max (max b.2.2 0) (max (x - 40) 0))
  let z' := b.2.2 - min m (max b.2.2 0)
  (-σ * max (x - min m (max (x - 40) 0)) (20 * radiusScale z'), σ * (y + m), z')

/-- Between the walls `|y| = 20 ρ` and `|y| = 20` off the bar, pulled in. -/
def bandPoint (top : Bool) (σ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let b := clampBox top p
  let z' := max b.2.2 (-16 - 240 * max 0 (|b.1| - 5))
  (b.1, σ * min 20 (max (20 * radiusScale (-z')) (σ * b.2.1)), z')

/-- Under the bar in the plane `y = 20 σ`. -/
def lowPoint (top : Bool) (σ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let b := clampBox top p
  (b.1, σ * 20, min b.2.2 (-56))

/-- The circle around the middle of the hook, grown to a rectangle, moved and grown again. -/
def ringPoint (σ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let l₁ := max 0 (min 1 v.2)
  let l₂ := max 0 (min 1 (v.2 - 1))
  let l₃ := max 0 (min 1 (v.2 - 2))
  let c := max (-1) (min 1 (2 * cos v.1))
  let s := max (-1) (min 1 (2 * sin v.1))
  (-σ * ((1 - l₁) * (5 * cos v.1) + l₁ * ((15 + 45 * l₃) * c)), σ * 20 * l₂,
    -36 - ((1 - l₁) * (3 * sin v.1) +
      l₁ * ((21 + 183 * l₃) * max 0 s + (21 + 15 * l₃) * min 0 s)))

theorem continuous_legPoint (top : Bool) (σ : ℝ) : Continuous (legPoint top σ) := by
  have hb := continuous_clampBox top
  have hρ := continuous_radiusScale
  unfold legPoint
  fun_prop

theorem continuous_bandPoint (top : Bool) (σ : ℝ) : Continuous (bandPoint top σ) := by
  have hb := continuous_clampBox top
  have hρ := continuous_radiusScale
  unfold bandPoint
  fun_prop

theorem continuous_lowPoint (top : Bool) (σ : ℝ) : Continuous (lowPoint top σ) := by
  have hb := continuous_clampBox top
  unfold lowPoint
  fun_prop

theorem continuous_ringPoint (σ : ℝ) : Continuous (ringPoint σ) := by
  unfold ringPoint; fun_prop

theorem clampBox_bounds (top : Bool) (p : ℝ × ℝ × ℝ) :
    |(clampBox top p).1| ≤ (if top then 120 else 240) ∧
      |(clampBox top p).2.1| ≤ (if top then 240 else 120) ∧ |(clampBox top p).2.2| ≤ 240 := by
  have key : ∀ a x : ℝ, 0 ≤ a → |max (-a) (min a x)| ≤ a := fun a x ha =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  exact ⟨key _ _ (by split <;> norm_num), key _ _ (by split <;> norm_num), key _ _ (by norm_num)⟩

theorem inBox_of_bounds {top : Bool} {p : ℝ × ℝ × ℝ}
    (h0 : |p.1| ≤ (if top then 120 else 240)) (h1 : |p.2.1| ≤ (if top then 240 else 120))
    (h2 : |p.2.2| ≤ 240) : InBox (faceTurn top p) := by
  cases top
  · exact ⟨by simpa [faceTurn, turnHalf_apply] using h1,
      by simpa [faceTurn, turnHalf_apply] using h0, by simpa [faceTurn, turnHalf_apply] using h2⟩
  · exact ⟨by simpa [faceTurn] using h0, by simpa [faceTurn] using h1, h2⟩

theorem legPoint_spec {top : Bool} {σ : ℝ} (hσ : |σ| = 1) (p : ℝ × ℝ × ℝ) :
    InBox (faceTurn top (legPoint top σ p)) ∧ IsClear (legPoint top σ p) := by
  obtain ⟨h0, h1, h2⟩ := clampBox_bounds top p
  have hss : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  set b := clampBox top p with hb
  set x := -σ * b.1 with hx
  set y := σ * b.2.1 with hy
  set m := min (max (20 - y) 0) (max (max b.2.2 0) (max (x - 40) 0)) with hm
  set z' := b.2.2 - min m (max b.2.2 0) with hz'
  set x' := max (x - min m (max (x - 40) 0)) (20 * radiusScale z') with hx'
  have e : legPoint top σ p = (-σ * x', σ * (y + m), z') := rfl
  obtain ⟨hr0, hr1⟩ := radiusScale_mem z'
  have hA : 20 ≤ (if top then (120 : ℝ) else 240) ∧ 20 ≤ (if top then (240 : ℝ) else 120) := by
    split <;> norm_num
  have hxa : |x| ≤ (if top then 120 else 240) := by
    rw [hx, abs_mul, abs_neg, hσ, one_mul]; exact h0
  have hya : |y| ≤ (if top then 240 else 120) := by rw [hy, abs_mul, hσ, one_mul]; exact h1
  rw [abs_le] at hxa hya h2
  have hm0 : 0 ≤ m := le_min (le_max_right _ _) (le_max_of_le_right (le_max_right _ _))
  have hy' : |y + m| ≤ (if top then 240 else 120) := by
    rw [abs_le]
    refine ⟨by linarith, ?_⟩
    have : m ≤ max (20 - y) 0 := min_le_left _ _
    rcases max_cases (20 - y) 0 with ⟨e', -⟩ | ⟨e', -⟩ <;> rw [e'] at this <;> linarith
  have hz'b : |z'| ≤ 240 := by
    have h3 : 0 ≤ min m (max b.2.2 0) := le_min hm0 (le_max_right _ _)
    have h4 : min m (max b.2.2 0) ≤ max b.2.2 0 := min_le_right _ _
    obtain ⟨k, hk⟩ : ∃ k, k = min m (max b.2.2 0) := ⟨_, rfl⟩
    rw [← hk] at h3 h4
    rw [hz', ← hk, abs_le]
    rcases max_cases b.2.2 0 with ⟨e', -⟩ | ⟨e', -⟩ <;> rw [e'] at h4 <;>
      constructor <;> linarith
  have hx'b : |x'| ≤ (if top then 120 else 240) := by
    rw [abs_le]
    refine ⟨le_trans (by linarith) (le_max_right _ _), max_le ?_ (by linarith)⟩
    linarith [le_min hm0 (le_max_right (x - 40) 0)]
  -- in the region
  have hreg : 20 ≤ y + m ∨ (z' ≤ 0 ∧ x' ≤ 40) := by
    rcases le_total (max (20 - y) 0) (max (max b.2.2 0) (max (x - 40) 0)) with h | h
    · left
      rw [hm, min_eq_left h]
      linarith [le_max_left (20 - y) 0]
    · right
      have em : m = max (max b.2.2 0) (max (x - 40) 0) := min_eq_right h
      have e1 : min m (max b.2.2 0) = max b.2.2 0 := min_eq_right (em ▸ le_max_left _ _)
      have e2 : min m (max (x - 40) 0) = max (x - 40) 0 := min_eq_right (em ▸ le_max_right _ _)
      refine ⟨by rw [hz', e1]; linarith [le_max_left b.2.2 0], ?_⟩
      rw [hx', e2]
      exact max_le (by linarith [le_max_left (x - 40) 0]) (by linarith)
  rw [e]
  refine ⟨inBox_of_bounds ?_ ?_ hz'b, notMem_roundTop_of_le_abs ?_, ?_⟩
  · rwa [abs_mul, abs_neg, hσ, one_mul]
  · rwa [abs_mul, hσ, one_mul]
  · rw [abs_mul, abs_neg, hσ, one_mul]
    exact (le_max_right _ _).trans (le_abs_self _)
  · rcases hreg with h | ⟨h, h'⟩
    · refine notMem_roundTop_of_le_abs ?_
      rw [turnHalf_apply, abs_mul, hσ, one_mul]
      exact le_trans (by linarith [(radiusScale_mem (-z')).2]) (h.trans (le_abs_self _))
    · refine notMem_roundTop_of_le ?_ ?_
      · rw [turnHalf_apply]; linarith
      · rw [turnHalf_apply, abs_mul, abs_neg, hσ, one_mul, abs_le]
        exact ⟨by linarith [le_max_right (x - min m (max (x - 40) 0)) (20 * radiusScale z')], h'⟩

theorem bandPoint_spec {top : Bool} {σ : ℝ} (hσ : |σ| = 1) (p : ℝ × ℝ × ℝ) :
    InBox (faceTurn top (bandPoint top σ p)) ∧ IsClear (bandPoint top σ p) := by
  obtain ⟨h0, h1, h2⟩ := clampBox_bounds top p
  set b := clampBox top p with hb
  set z' := max b.2.2 (-16 - 240 * max 0 (|b.1| - 5)) with hz'
  set y' := min 20 (max (20 * radiusScale (-z')) (σ * b.2.1)) with hy'
  have e : bandPoint top σ p = (b.1, σ * y', z') := rfl
  obtain ⟨hr0, hr1⟩ := radiusScale_mem (-z')
  have hylo : 20 * radiusScale (-z') ≤ y' := le_min (by linarith) (le_max_left _ _)
  have hyhi : y' ≤ 20 := min_le_left _ _
  have hya : |σ * y'| ≤ 20 := by
    rw [abs_mul, hσ, one_mul, abs_le]; constructor <;> linarith
  have hA : 20 ≤ (if top then (240 : ℝ) else 120) := by split <;> norm_num
  rw [abs_le] at h2
  rw [e]
  refine ⟨inBox_of_bounds h0 (hya.trans hA) (abs_le.2 ⟨h2.1.trans (le_max_left _ _),
    max_le h2.2 (by linarith [le_max_left (0 : ℝ) (|b.1| - 5)])⟩), fun hp => ?_,
    notMem_roundTop_of_le_abs ?_⟩
  · obtain ⟨hX, -, hz⟩ := bar_bounds hp hya
    simp only at hz hX
    have h16 : -16 ≤ z' := le_trans
      (by rw [max_eq_left (by linarith : |b.1| - 5 ≤ 0)]; norm_num)
      (le_max_right b.2.2 (-16 - 240 * max 0 (|b.1| - 5)))
    linarith
  · rw [turnHalf_apply, abs_mul, hσ, one_mul]
    exact hylo.trans (le_abs_self _)

theorem lowPoint_spec {top : Bool} {σ : ℝ} (hσ : |σ| = 1) (p : ℝ × ℝ × ℝ) :
    InBox (faceTurn top (lowPoint top σ p)) ∧ IsClear (lowPoint top σ p) := by
  obtain ⟨h0, -, h2⟩ := clampBox_bounds top p
  set b := clampBox top p with hb
  have e : lowPoint top σ p = (b.1, σ * 20, min b.2.2 (-56)) := rfl
  have hy : |σ * 20| = 20 := by rw [abs_mul, hσ]; norm_num
  rw [abs_le] at h2
  rw [e]
  refine ⟨inBox_of_bounds h0 ?_ (abs_le.2 ⟨le_min h2.1 (by norm_num),
    (min_le_right _ _).trans (by norm_num)⟩), fun hp => ?_, notMem_roundTop_of_le_abs ?_⟩
  · rw [hy]; split <;> norm_num
  · obtain ⟨-, hz, -⟩ := bar_bounds hp hy.le
    linarith [min_le_right b.2.2 (-56)]
  · rw [turnHalf_apply, hy]
    linarith [(radiusScale_mem (-min b.2.2 (-56))).2]

theorem abs_cos_le_or_sin (θ : ℝ) : 1 ≤ |2 * cos θ| ∨ 1 ≤ |2 * sin θ| := by
  by_contra h
  rw [not_or, not_le, not_le] at h
  obtain ⟨h1, h2⟩ := h
  nlinarith [sin_sq_add_cos_sq θ, sq_abs (2 * cos θ), sq_abs (2 * sin θ),
    abs_nonneg (2 * cos θ), abs_nonneg (2 * sin θ)]

/-- Clamping the double to `[-1, 1]` moves a value of `[-1, 1]` away from `0`. -/
theorem clampTwice_spec {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    (0 ≤ x → x ≤ max (-1) (min 1 (2 * x))) ∧ (x ≤ 0 → max (-1) (min 1 (2 * x)) ≤ x) :=
  ⟨fun h => le_max_of_le_right (le_min hx.2 (by linarith)),
    fun h => max_le hx.1 ((min_le_right _ _).trans (by linarith))⟩

/-- A blend with a value further from `0` is no nearer to it. -/
theorem mul_abs_le_abs_blend {k l x w : ℝ} (hl : l ∈ Icc (0 : ℝ) 1)
    (hp : 0 ≤ x → k * x ≤ w) (hn : x ≤ 0 → w ≤ k * x) :
    k * |x| ≤ |(1 - l) * (k * x) + l * w| := by
  rcases le_total 0 x with h | h
  · have := mul_le_mul_of_nonneg_left (hp h) hl.1
    rw [abs_of_nonneg h]
    exact le_trans (by linarith) (le_abs_self _)
  · have := mul_le_mul_of_nonneg_left (hn h) hl.1
    rw [abs_of_nonpos h]
    exact le_trans (by linarith) (neg_le_abs _)

theorem abs_clampTwice {x : ℝ} (h : 1 ≤ |2 * x|) :
    max (-1) (min 1 (2 * x)) = 1 ∨ max (-1) (min 1 (2 * x)) = -1 := by
  rcases le_abs.1 h with h | h
  · exact Or.inl (by rw [min_eq_left h, max_eq_right (by norm_num)])
  · exact Or.inr (by rw [min_eq_right (by linarith), max_eq_left (by linarith)])

/-- A rectangle around the bar misses the hook. -/
theorem notMem_roundTop_rectangle {σ θ y a b₁ b₂ : ℝ} (hσ : |σ| = 1) (ha : 15 ≤ a)
    (hb₁ : 21 ≤ b₁) (hb₂ : 21 ≤ b₂) (hy : |y| ≤ 20) :
    (-σ * (a * max (-1) (min 1 (2 * cos θ))), y,
      -36 - (b₁ * max 0 (max (-1) (min 1 (2 * sin θ))) +
        b₂ * min 0 (max (-1) (min 1 (2 * sin θ))))) ∉ roundTop := fun hp => by
  obtain ⟨hX, hz1, hz2⟩ := bar_bounds hp hy
  simp only [abs_mul, abs_neg, hσ, one_mul, abs_of_nonneg (show (0 : ℝ) ≤ a by linarith)]
    at hX hz1 hz2
  rcases abs_cos_le_or_sin θ with h | h
  · rcases abs_clampTwice h with e | e <;> rw [e] at hX <;> norm_num at hX <;> linarith
  · rcases abs_clampTwice h with e | e <;> rw [e] at hz1 hz2 <;> norm_num at hz1 hz2 <;> linarith

theorem ringPoint_spec {top : Bool} {σ : ℝ} (hσ : |σ| = 1) (v : ℝ × ℝ) :
    InBox (faceTurn top (ringPoint σ v)) ∧ IsClear (ringPoint σ v) := by
  obtain ⟨θ, u⟩ := v
  set l₁ := max 0 (min 1 u) with hl₁
  set l₂ := max 0 (min 1 (u - 1)) with hl₂
  set l₃ := max 0 (min 1 (u - 2)) with hl₃
  set c := max (-1) (min 1 (2 * cos θ)) with hc
  set s := max (-1) (min 1 (2 * sin θ)) with hs
  set X := (1 - l₁) * (5 * cos θ) + l₁ * ((15 + 45 * l₃) * c) with hX
  set W := (1 - l₁) * (3 * sin θ) +
    l₁ * ((21 + 183 * l₃) * max 0 s + (21 + 15 * l₃) * min 0 s) with hW
  have e : ringPoint σ (θ, u) = (-σ * X, σ * 20 * l₂, -36 - W) := rfl
  have hl : ∀ w : ℝ, max 0 (min 1 w) ∈ Icc (0 : ℝ) 1 := fun w =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  obtain ⟨a0, a1⟩ := hl u
  obtain ⟨b0, b1⟩ := hl (u - 1)
  obtain ⟨d0, d1⟩ := hl (u - 2)
  rw [← hl₁] at a0 a1; rw [← hl₂] at b0 b1; rw [← hl₃] at d0 d1
  have hcm : c ∈ Icc (-1 : ℝ) 1 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hsm : s ∈ Icc (-1 : ℝ) 1 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hcos := abs_le.1 (abs_cos_le_one θ)
  have hsin := abs_le.1 (abs_sin_le_one θ)
  have hWlo : -(21 + 15 * l₃) ≤ W := by
    have : -(21 + 15 * l₃) ≤ (21 + 183 * l₃) * max 0 s + (21 + 15 * l₃) * min 0 s := by
      rcases le_total 0 s with h | h
      · rw [max_eq_right h, min_eq_left h]; nlinarith
      · rw [max_eq_left h, min_eq_right h]; nlinarith [hsm.1]
    nlinarith
  have hWhi : W ≤ 21 + 183 * l₃ := by
    have : (21 + 183 * l₃) * max 0 s + (21 + 15 * l₃) * min 0 s ≤ 21 + 183 * l₃ := by
      rcases le_total 0 s with h | h
      · rw [max_eq_right h, min_eq_left h]; nlinarith [hsm.2]
      · rw [max_eq_left h, min_eq_right h]; nlinarith
    nlinarith
  have hXb : |X| ≤ 15 + 45 * l₃ := by
    have hk : (0 : ℝ) ≤ 15 + 45 * l₃ := by linarith
    have h1 := mul_le_mul_of_nonneg_left hcm.2 hk
    have h2 := mul_le_mul_of_nonneg_left hcm.1 hk
    rw [abs_le, hX]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left h2 a0,
        mul_le_mul_of_nonneg_left (show -(15 + 45 * l₃) ≤ 5 * cos θ by linarith)
          (sub_nonneg.2 a1)]
    · nlinarith [mul_le_mul_of_nonneg_left h1 a0,
        mul_le_mul_of_nonneg_left (show 5 * cos θ ≤ 15 + 45 * l₃ by linarith) (sub_nonneg.2 a1)]
  have hy : |σ * 20 * l₂| = 20 * l₂ := by
    rw [abs_mul, abs_mul, hσ, abs_of_nonneg b0]; norm_num
  have hX' : |-σ * X| = |X| := by rw [abs_mul, abs_neg, hσ, one_mul]
  rw [e]
  refine ⟨inBox_of_bounds ?_ ?_ (abs_le.2 ⟨by linarith, by linarith⟩), ?_⟩
  · rw [hX']; split <;> linarith
  · rw [hy]; split <;> linarith
  by_cases h₁ : u ≤ 1
  · -- the circle grows
    have e2 : l₂ = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    have e3 : l₃ = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    rw [e3] at hWlo hWhi hXb
    rw [e2, mul_zero]
    refine ⟨sq_le_of_notMem_roundTop fun _ => ?_, notMem_roundTop_of_le (p := turnHalf _) ?_ ?_⟩
    · rw [hookGauge_middle (by linarith), radiusScale_of_le (by linarith)]
      show _ ≤ (-(5 / 3) * (-36 - W) - 60) ^ 2 + (-σ * X) ^ 2
      rw [show (-σ * X) ^ 2 = X ^ 2 by rw [mul_pow, neg_sq, ← sq_abs σ, hσ]; ring]
      have hcabs : 5 * |cos θ| ≤ |X| := by
        rw [hX, e3, show (15 : ℝ) + 45 * 0 = 15 by norm_num]
        obtain ⟨p1, p2⟩ := clampTwice_spec hcos
        exact mul_abs_le_abs_blend ⟨a0, a1⟩
          (fun h => by linarith [p1 h]) fun h => by linarith [p2 h]
      have hsabs : 3 * |sin θ| ≤ |W| := by
        rw [hW, e3, mul_zero, mul_zero, add_zero, ← mul_add, max_add_min, zero_add]
        obtain ⟨p1, p2⟩ := clampTwice_spec hsin
        exact mul_abs_le_abs_blend ⟨a0, a1⟩
          (fun h => by linarith [p1 h]) fun h => by linarith [p2 h]
      have h3 : (5 * cos θ) ^ 2 ≤ X ^ 2 := sq_le_sq.2 (by rwa [abs_mul, abs_of_nonneg (by norm_num)])
      have h4 : (3 * sin θ) ^ 2 ≤ W ^ 2 := sq_le_sq.2 (by rwa [abs_mul, abs_of_nonneg (by norm_num)])
      rw [mul_pow] at h3 h4
      rw [show (-(5 / 3) * (-36 - W) - 60) ^ 2 = 25 / 9 * W ^ 2 by ring]
      linarith [sin_sq_add_cos_sq θ]
    · rw [turnHalf_apply]; linarith
    · rw [turnHalf_apply]
      show |-σ * X| ≤ 40
      rw [hX']
      linarith
  · -- the rectangle moves, and grows at the plane `y = 20 σ`
    rw [not_le] at h₁
    have e1 : l₁ = 1 := by rw [hl₁, min_eq_left h₁.le, max_eq_right zero_le_one]
    refine ⟨?_, ?_⟩
    · rw [hX, hW, e1, sub_self, zero_mul, zero_mul, zero_add, zero_add, one_mul, one_mul]
      exact notMem_roundTop_rectangle hσ (by linarith) (by linarith) (by linarith)
        (hy.le.trans (by linarith))
    · by_cases h₂ : u ≤ 2
      · have e3 : l₃ = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
        rw [e3] at hXb hWlo
        refine notMem_roundTop_of_le (p := turnHalf _) ?_ ?_
        · rw [turnHalf_apply]; linarith
        · rw [turnHalf_apply]
          show |-σ * X| ≤ 40
          rw [hX']
          linarith
      · rw [not_le] at h₂
        have e2 : l₂ = 1 := by rw [hl₂, min_eq_left (by linarith), max_eq_right zero_le_one]
        refine notMem_roundTop_of_le_abs ?_
        rw [turnHalf_apply, hy, e2]
        linarith [(radiusScale_mem (-(-36 - W))).2]

end Clasp

end FiniteTypeFoundations

end
