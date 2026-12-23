/-
The placement of the picture of a sheet that is cut in the column of two fields.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.FieldWindows
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.FieldColumns
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.FieldsColumn.Realisation

/-!
# The placement of the picture

The windows with their first coordinates, the four columns and the rectangles of the coupons make
a placement with framings of the column of two fields.

Everything here is a helper for the factorisation of the correlators.

## Main definitions

* `DefectTQFT.FRS.Horseshoe.windowRect`: the rectangle of a coupon in a window.
* `DefectTQFT.FRS.Horseshoe.fieldRibbon`, `DefectTQFT.FRS.Horseshoe.fieldsFraming`,
  `DefectTQFT.FRS.Horseshoe.fieldBoxLevel`: the placement.

## Main results

* `DefectTQFT.FRS.Horseshoe.exists_boxSides`: the sides of the rectangles.
* `DefectTQFT.FRS.Horseshoe.isFramedPlacement_field`: it is a placement with framings.
-/

open Set Real Filter RibbonGraphB
open DefectTQFT.FRS.FieldsColumn
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.Horseshoe

/-- The sides and the bases of a coupon in a window. -/
def windowRect : CapCoupon → (ℝ × ℝ) × (ℝ × ℝ)
  | .pair => ((-1, 1), (1 / 2, 773 / 625))
  | .field => ((-(5 / 2), -(1 / 2)), (3, 4))
  | .fan => ((-(29 / 50), 29 / 50), (5 - 48 / 625, 5 + 48 / 625))
  | .edgeLeft => ((-√3 - 3 / 20, -√3 + 3 / 20), (edgeBottom, edgeBottom + 1 / 25))
  | .edgeRight => ((√3 - 3 / 20, √3 + 3 / 20), (edgeBottom, edgeBottom + 1 / 25))

/-- The place of a coupon in the column. -/
def boxPlace (c δ : ℝ) : Option FieldsCoupon → ℝ → ℝ
  | none => handleSide δ
  | some (b, k) => fun x =>
    windowSide c b ((windowRect k).1.1 + ((windowRect k).1.2 - (windowRect k).1.1) * x)

/-- The level of a coupon in the column. -/
def fieldBoxLevel (Ψ : Bool → ℝ → ℝ) (c : Option FieldsCoupon) (t : ℝ) : ℝ :=
  Ψ (boxClock c)
    ((rect centredFeet c).2.1 + ((rect centredFeet c).2.2 - (rect centredFeet c).2.1) * t)

/-- A ribbon of the placement: a column, or a curve in a window. -/
def fieldRibbon (c : ℝ) (Ψ : Bool → ℝ → ℝ) (X : CapRibbon → ℝ → ℝ)
    (P : FieldsRibbon → ℝ → ℝ × ℝ × ℝ) : FieldsRibbon → ℝ → ℝ × ℝ × ℝ
  | (b, .left) => P (b, .left)
  | (b, .right) => P (b, .right)
  | r => windowCurve c Ψ X r

/-- Its framing. -/
def fieldsFraming (ν : FieldsRibbon → ℝ → ℝ × ℝ × ℝ) : FieldsRibbon → ℝ → ℝ × ℝ × ℝ
  | (b, .left) => ν (b, .left)
  | (b, .right) => ν (b, .right)
  | _ => fun _ => (1, 0, 0)

theorem windowRect_bounds (k : CapCoupon) :
    -3 < (windowRect k).1.1 ∧ (windowRect k).1.1 < (windowRect k).1.2 ∧
      (windowRect k).1.2 < 3 := by
  have h1 : 17 / 10 < √3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h2 : √3 < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
  cases k <;> simp only [windowRect] <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

variable {c δ : ℝ}

theorem windowSide_eq (b : Bool) (x : ℝ) :
    windowSide c b x = columnAcross (capAngle b + c * x) :=
  rfl

/-- A point of a window is in the range of the places of the column. -/
theorem windowArg_mem (hc : 0 < c) (hc' : c ≤ 1 / 1000) (b : Bool) {x : ℝ}
    (hx : x ∈ Icc (-3 : ℝ) 3) : capAngle b + c * x ∈ Ioo (-(1 / 16)) (π + 1 / 16) := by
  have hπ := pi_pos
  obtain ⟨h1, h2⟩ := hx
  cases b <;> simp only [capAngle, Bool.false_eq_true, if_false, if_true] <;>
    constructor <;> nlinarith

theorem windowSide_lt (hc : 0 < c) (hc' : c ≤ 1 / 1000) (b : Bool) {x y : ℝ}
    (hx : x ∈ Icc (-3 : ℝ) 3) (hy : y ∈ Icc (-3 : ℝ) 3) (h : x < y) :
    windowSide c b x < windowSide c b y :=
  strictMonoOn_columnAcross
    (Ioo_subset_Ioo (by norm_num) (by linarith) (windowArg_mem hc hc' b hx))
    (Ioo_subset_Ioo (by norm_num) (by linarith) (windowArg_mem hc hc' b hy)) (by nlinarith)

theorem windowSide_zero (b : Bool) : windowSide c b 0 = middle b := by
  rw [windowSide_eq, mul_zero, add_zero]
  cases b
  exacts [columnAcross_zero, columnAcross_pi]

/-- The places of a window are in their half. -/
theorem windowSide_mem (hc : 0 < c) (hc' : c ≤ 1 / 1000) {x : ℝ} (hx : x ∈ Icc (-3 : ℝ) 3) :
    windowSide c false x ∈ Ioo (0 : ℝ) (1 / 2) ∧ windowSide c true x ∈ Ioo (1 / 2 : ℝ) 1 := by
  have hπ := pi_gt_three
  obtain ⟨h1, h2⟩ := hx
  have hin : ∀ b, capAngle b + c * x ∈ Icc (-(1 / 20)) (π + 1 / 20) := fun b => by
    cases b <;> simp [capAngle] <;> constructor <;> nlinarith
  have hm : π / 2 ∈ Ioo (-(1 / 8)) (π + 1 / 8) := ⟨by linarith, by linarith⟩
  refine ⟨⟨(columnAcross_mem (hin false)).1, ?_⟩, ?_, (columnAcross_mem (hin true)).2⟩ <;>
    rw [← columnAcross_half]
  · exact strictMonoOn_columnAcross (Icc_subset_Ioo (by norm_num) (by linarith) (hin false)) hm
      (by simp [capAngle]; nlinarith)
  · exact strictMonoOn_columnAcross hm (Icc_subset_Ioo (by norm_num) (by linarith) (hin true))
      (by simp [capAngle]; nlinarith)

/-- **The sides of the rectangles**, continued over the line. -/
theorem exists_boxSides (hc : 0 < c) (hc' : c ≤ 1 / 1000) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 1000) :
    ∃ Q : Option FieldsCoupon → ℝ → ℝ, ∀ k, ContDiff ℝ ∞ (Q k) ∧ (∀ x, 0 < deriv (Q k) x) ∧
      EqOn (Q k) (boxPlace c δ k) (Icc 0 1) := by
  have hπ := pi_gt_three
  have key : ∀ a₀ w : ℝ, 0 < w → -(1 / 16) ≤ a₀ → a₀ + w ≤ π + 1 / 16 → w ≤ 1 / 100 →
      ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ x, 0 < deriv h x) ∧
        EqOn h (fun x => columnAcross (a₀ + w * x)) (Icc 0 1) := by
    intro a₀ w hw ha hb hw'
    have hmem : ∀ x ∈ Ioo (-1 : ℝ) 2, a₀ + w * x ∈ Ioo (-(1 / 8)) (π + 1 / 8) := fun x hx => by
      obtain ⟨h1, h2⟩ := hx
      constructor <;> nlinarith
    obtain ⟨h, hh, hh', he⟩ := exists_increasing_extend (f := fun x => columnAcross (a₀ + w * x))
      (p := -1) (q := 2) (a := 0) (b := 1)
      (fun x hx => ((contDiffAt_columnAcross (hmem x hx)).comp x
        (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))).contDiffWithinAt)
      (fun x hx => by
        obtain ⟨d, hd, hD⟩ := exists_hasDerivAt_columnAcross (hmem x hx)
        have hD' : HasDerivAt (fun x => columnAcross (a₀ + w * x)) (d * (w * 1)) x :=
          HasDerivAt.comp (h₂ := columnAcross) x hD (((hasDerivAt_id' x).const_mul w).const_add a₀)
        rw [hD'.deriv, mul_one]
        exact mul_pos hd hw)
      (by norm_num) zero_le_one (by norm_num)
    exact ⟨h, hh, hh', he⟩
  refine ⟨fun k => Classical.epsilon fun h => ContDiff ℝ ∞ h ∧ (∀ x, 0 < deriv h x) ∧
    EqOn h (boxPlace c δ k) (Icc 0 1), fun k => Classical.epsilon_spec (p := fun h =>
      ContDiff ℝ ∞ h ∧ (∀ x, 0 < deriv h x) ∧ EqOn h (boxPlace c δ k) (Icc 0 1)) ?_⟩
  rcases k with _ | ⟨b, k⟩
  · obtain ⟨h, hh, hh', he⟩ := key (π / 2 - δ / 32) (δ / 16) (by positivity) (by linarith)
      (by linarith) (by linarith)
    refine ⟨h, hh, hh', fun x hx => (he hx).trans ?_⟩
    simp only [boxPlace, handleSide]
    congr 1
    ring
  · obtain ⟨r1, r2, r3⟩ := windowRect_bounds k
    set a := (windowRect k).1.1
    set a' := (windowRect k).1.2
    have m1 := windowArg_mem hc hc' b (x := a) ⟨r1.le, by linarith⟩
    have m2 := windowArg_mem hc hc' b (x := a') ⟨by linarith, r3.le⟩
    obtain ⟨h, hh, hh', he⟩ := key (capAngle b + c * a) (c * (a' - a))
      (mul_pos hc (sub_pos.2 r2)) m1.1.le (by linarith [m2.2]) (by nlinarith)
    refine ⟨h, hh, hh', fun x hx => (he hx).trans ?_⟩
    show columnAcross _ = windowSide c b (a + (a' - a) * x)
    rw [windowSide_eq]
    congr 1
    ring

variable {ε l s : ℝ} {Ψ : Bool → ℝ → ℝ} {X : CapRibbon → ℝ → ℝ}
  {P ν : FieldsRibbon → ℝ → ℝ × ℝ × ℝ} {Q : Option FieldsCoupon → ℝ → ℝ}

/-- The curve of a window ribbon. -/
theorem windowCurve_deriv (hc : 0 < c) (hc' : c ≤ 1 / 1000) (hΨ : IsFieldClock ε c s Ψ)
    (hX : IsWindowTrack X) (r : FieldsRibbon) (hr : r ≠ (true, .left)) :
    ContDiff ℝ ∞ (windowCurve c Ψ X r) ∧ ∀ t, (deriv (windowCurve c Ψ X r) t).1 = 0 ∧
      0 < (deriv (windowCurve c Ψ X r) t).2.2 := by
  have hside : ContDiff ℝ ∞ fun t => windowSide c r.1 (X r.2 t) :=
    contDiff_iff_contDiffAt.2 fun t => by
      have hm := windowArg_mem hc hc' r.1 (Ioo_subset_Icc_self (hX.bounds r.2 t))
      exact (contDiffAt_columnAcross ⟨by linarith [hm.1], by linarith [hm.2]⟩).comp t
        (contDiffAt_const.add (contDiffAt_const.mul (hX.smooth _).contDiffAt))
  have hlev : ContDiff ℝ ∞ fun t => Ψ (clock r.2) (height r t) :=
    (hΨ.smooth _).comp (contDiff_height r)
  refine ⟨contDiff_const.prodMk (hside.prodMk hlev), fun t => ?_⟩
  have hd : deriv (windowCurve c Ψ X r) t = (0, deriv (fun t => windowSide c r.1 (X r.2 t)) t,
      deriv (Ψ (clock r.2)) (height r t) * deriv (height r) t) :=
    ((hasDerivAt_const t (1 / 2 : ℝ)).prodMk ((hside.differentiable (by simp) t).hasDerivAt.prodMk
      (((hΨ.smooth _).differentiable (by simp) _).hasDerivAt.comp t
        ((contDiff_height r).differentiable (by simp) t).hasDerivAt))).deriv
  rw [hd]
  refine ⟨rfl, mul_pos (hΨ.rising _ _) ?_⟩
  rw [deriv_height, if_neg hr]
  exact sub_pos.2 (span_lt r)

/-- **The placement of the picture with its framings.** -/
theorem isFramedPlacement_field (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hc : 0 < c) (hcε : c ≤ ε)
    (hΨ : IsFieldClock ε c s Ψ) (hX : IsWindowTrack X) (hP : IsColumnTrack ε c δ Ψ P ν)
    (hδ : 0 < δ) (hδε : δ ≤ ε) (hQ : ∀ k, ContDiff ℝ ∞ (Q k) ∧ (∀ x, 0 < deriv (Q k) x) ∧
      EqOn (Q k) (boxPlace c δ k) (Icc 0 1)) :
    IsFramedPlacement (fieldRibbon c Ψ X P) (fieldsFraming ν) Q (fieldBoxLevel Ψ) Ψ := by
  have hc' : c ≤ 1 / 1000 := hcε.trans hε1
  have hπ := pi_gt_three
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hQ0 : ∀ k, Q k 0 = boxPlace c δ k 0 := fun k => (hQ k).2.2 h0
  have hQ1 : ∀ k, Q k 1 = boxPlace c δ k 1 := fun k => (hQ k).2.2 h1
  have hq0 : ∀ b k, Q (some (b, k)) 0 = windowSide c b (windowRect k).1.1 := fun b k => by
    simp [hQ0, boxPlace]
  have hq1 : ∀ b k, Q (some (b, k)) 1 = windowSide c b (windowRect k).1.2 := fun b k => by
    simp [hQ1, boxPlace]
  have hmid : handleSide δ 0 < 1 / 2 ∧ 1 / 2 < handleSide δ 1 := by
    constructor <;> rw [← columnAcross_half, handleSide] <;>
      exact strictMonoOn_columnAcross ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (by linarith)
  have hlt : ∀ b {x y : ℝ}, x ∈ Icc (-3 : ℝ) 3 → y ∈ Icc (-3 : ℝ) 3 → x < y →
      windowSide c b x < windowSide c b y := fun b _ _ hx hy h => windowSide_lt hc hc' b hx hy h
  have hIoo : ∀ {x : ℝ}, x ∈ Ioo (-3 : ℝ) 3 → x ∈ Icc (-3 : ℝ) 3 := fun h => Ioo_subset_Icc_self h
  have hz : (0 : ℝ) ∈ Icc (-3 : ℝ) 3 := by norm_num
  have hrect : ∀ k, (windowRect k).1.1 ∈ Icc (-3 : ℝ) 3 ∧ (windowRect k).1.2 ∈ Icc (-3 : ℝ) 3 :=
    fun k => by
      obtain ⟨a, b, c'⟩ := windowRect_bounds k
      exact ⟨⟨a.le, (b.trans c').le⟩, ⟨(a.trans b).le, c'.le⟩⟩
  have hcur := windowCurve_deriv hc hc' hΨ hX
  have hsqrt : 17 / 10 < √3 ∧ √3 < 2 :=
    ⟨(Real.lt_sqrt (by norm_num)).2 (by norm_num), (Real.sqrt_lt' two_pos).2 (by norm_num)⟩
  have hpos : ∀ r : FieldsRibbon, r ≠ (true, .left) → ∀ t,
      0 < (depthCoord (deriv (windowCurve c Ψ X r) t) (1, 0, 0)).re := fun r hr t => by
    obtain ⟨e1, e2⟩ := (hcur r hr).2 t
    rw [re_depthCoord, e1]
    simpa using add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos e2 2)
  refine
    { mono := fun b => strictMono_of_deriv_pos (hΨ.rising b)
      agree := hΨ.agree
      height_eq := fun r hr t ht => ?_
      rising := fun r hr t ht => ?_
      box_smooth := fun k => ⟨(hQ k).1, (hΨ.smooth _).comp (by fun_prop)⟩
      box_rising := fun k t _ => ⟨(hQ k).2.1 t, ?_⟩
      box_eq := fun _ _ _ => rfl
      planar := fun b col h h' t _ => by cases col <;> first | rfl | simp at h h'
      left_front := hP.left_front
      right_back := hP.right_back
      first_half := fun col hl t ht => ?_
      second_half := fun col hl t ht => ?_
      middle_lines := fun t ht => ⟨(hP.halves t ht).1, (hP.halves t ht).2.1⟩
      box_halves := fun k => ⟨?_, ?_⟩
      of_middle := fun b t ht => ?_
      box_middle := fun b => ?_
      out_fan := fun b t ht t' ht' h =>
        hlt b (hIoo (hX.bounds _ _)) (hIoo (hX.bounds _ _)) (hX.out_fan b t ht t' ht' h)
      fan_pair := fun b t ht t' ht' h =>
        hlt b (hIoo (hX.bounds _ _)) (hIoo (hX.bounds _ _)) (hX.fan_pair b t ht t' ht' h)
      out_box := fun b t ht h => ?_
      pair_box := fun b t ht h => ?_
      outer_box := fun t ht => ?_
      top_order := fun b => ?_
      turn_above := hP.turn_above
      turn_start := hP.turn_start
      turn_box := fun t ht h0t => ?_
      turn_order := hP.turn_order
      turn_velocity := hP.turn_velocity
      free_ends := ?_
      smooth := fun r => ?_
      omit_ray := fun r => ?_
      inside := fun r t ht => ?_
      box_inside := fun k => ?_
      turn_bottom := by
        show (P (true, .left) 0).2.2 = _
        rw [hP.handle.2]
      late_inside := ?_
      leg := fun k top p hp => ?_
      free := fun p hp => ?_ }
  · obtain ⟨b, col⟩ := r
    cases col <;> first
      | exact (hP.height_eq b true hr t ht).1
      | exact (hP.height_eq b false (by simp [columnRibbon]) t ht).1
      | rfl
  · obtain ⟨b, col⟩ := r
    cases col <;> first
      | exact (hP.height_eq b true hr t ht).2
      | exact (hP.height_eq b false (by simp [columnRibbon]) t ht).2
      | exact ((hcur _ (by simp)).2 t).2
  · obtain ⟨-, -, -, -, h', -⟩ := rect_bounds centredFeet k
    have hd : HasDerivAt (fieldBoxLevel Ψ k) _ t :=
      ((hΨ.smooth (boxClock k)).differentiable (by simp) _).hasDerivAt.comp t
        (((hasDerivAt_id' t).const_mul _).const_add _)
    rw [hd.deriv, mul_one]
    exact mul_pos (hΨ.rising _ _) (sub_pos.2 h')
  · cases col <;> first
      | exact absurd rfl hl
      | exact (hP.halves t ht).2.2.1
      | exact (windowSide_mem hc hc' (hIoo (hX.bounds _ _))).1.2
  · cases col <;> first
      | exact absurd rfl hl
      | exact (hP.halves t ht).2.2.2
      | exact (windowSide_mem hc hc' (hIoo (hX.bounds _ _))).2.1
  · rw [hq1]
    exact (windowSide_mem hc hc' (hrect k).2).1.2
  · rw [hq0]
    exact (windowSide_mem hc hc' (hrect k).1).2.1
  · obtain ⟨a1, a2, a3⟩ := hX.left t ht
    obtain ⟨a5, a6⟩ := hX.right t ht
    have hb := fun col => hIoo (hX.bounds col t)
    rw [← windowSide_zero (c := c) b]
    exact ⟨hlt b (hb _) hz a1, hlt b (hb _) hz a2, hlt b (hb _) hz a3,
      congrArg (windowSide c b) (hX.exit t), hlt b hz (hb _) a5, hlt b hz (hb _) a6⟩
  · rw [← windowSide_zero (c := c) b, hq1, hq1, hq0]
    exact ⟨hlt b (hrect _).2 hz (by norm_num [windowRect]),
      hlt b (hrect _).2 hz (by simp only [windowRect]; linarith [hsqrt.1]),
      hlt b hz (hrect _).1 (by simp only [windowRect]; linarith [hsqrt.1])⟩
  · rw [hq0]
    exact hlt b (hIoo (hX.bounds _ _)) (hrect _).1 (hX.out_box b t ht h)
  · rw [hq1]
    exact hlt b (hrect _).2 (hIoo (hX.bounds _ _)) (hX.pair_box b t ht h)
  · rw [hQ0, hQ1]
    exact hP.outer_box t ht
  · refine ⟨?_, ?_, fun t ht _ => ?_⟩
    · show (P (b, .left) 1).2.1 < windowSide c b (X .pairLeft 1)
      rw [show P (b, .left) 1 = _ from hP.field b true]
      exact hlt b (by norm_num) (hIoo (hX.bounds _ _)) hX.field.1.1
    · show windowSide c b (X .pairLeft 1) < (P (b, .right) 1).2.1
      rw [show P (b, .right) 1 = _ from hP.field b false]
      exact hlt b (hIoo (hX.bounds _ _)) (by norm_num) hX.field.1.2
    · show (P (b, .right) 1).2.1 < windowSide c b (X .pairRight t)
      rw [show P (b, .right) 1 = _ from hP.field b false]
      exact hlt b (by norm_num) (hIoo (hX.bounds _ _)) (by
        simp only [Bool.false_eq_true, if_false]; linarith [(hX.right t ht).2])
  · rw [hQ1]
    exact hP.turn_box t ht h0t
  · refine ⟨(hP.floor false).1, (hP.floor true).1, ?_, ?_⟩ <;>
      simp only [fieldRibbon, windowCurve, hX.exit, windowSide_zero, middle]
    all_goals
      norm_num [height, span, clock, hΨ.roof]
  · obtain ⟨b, col⟩ := r
    cases col <;> first
      | exact hP.smooth b true
      | exact hP.smooth b false
      | exact ⟨(hcur _ (by simp)).1, contDiff_const⟩
  · obtain ⟨b, col⟩ := r
    cases col <;> first
      | exact hP.omit_ray b true
      | exact hP.omit_ray b false
      | exact ⟨0, fun t _ _ => hpos _ (by simp) t⟩
  · obtain ⟨b, col⟩ := r
    cases col <;> first
      | exact hP.inside b true t ht
      | exact hP.inside b false t ht
      | (refine ⟨by norm_num [fieldRibbon, windowCurve], ?_⟩
         obtain ⟨w1, w2⟩ := windowSide_mem hc hc' (x := X _ t) (hIoo (hX.bounds _ t))
         cases b
         exacts [⟨w1.1, w1.2.trans (by norm_num)⟩, ⟨lt_trans (by norm_num) w2.1, w2.2⟩])
  · rcases k with _ | ⟨b, k⟩
    · rw [hQ0, hQ1]
      exact ⟨(columnAcross_mem ⟨by linarith, by linarith⟩).1,
        (columnAcross_mem ⟨by linarith, by linarith⟩).2⟩
    · rw [hq0, hq1]
      obtain ⟨l1, r1⟩ := windowSide_mem hc hc' (hrect k).1
      obtain ⟨l2, r2⟩ := windowSide_mem hc hc' (hrect k).2
      cases b
      exacts [⟨l1.1, l2.2.trans (by norm_num)⟩, ⟨lt_trans (by norm_num) r1.1, r2.2⟩]
  · rw [hΨ.rightEdge.2, windowLevel, columnLevel]
    obtain ⟨-, -, b2⟩ := valleyShift_bend hε hε1
    have : (c * (edgeBottom + 1 / 25) + valleyTop ε) / (50 * ε) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity), edgeBottom]
      nlinarith
    linarith
  · have hbase : ∀ b k (x : ℝ), x ∈ Ioo (windowRect k).1.1 (windowRect k).1.2 →
        windowSide c b x ∈ Ioo (Q (some (b, k)) 0) (Q (some (b, k)) 1) := fun b k x hx => by
      have hx' : x ∈ Icc (-3 : ℝ) 3 :=
        ⟨(hrect k).1.1.trans hx.1.le, hx.2.le.trans (hrect k).2.2⟩
      rw [hq0, hq1]
      exact ⟨hlt b (hrect k).1 hx' hx.1, hlt b hx' (hrect k).2 hx.2⟩
    have hwin : ∀ b col k (e : Bool), col ≠ .left → col ≠ .right →
        X col (level e) ∈ Ioo (windowRect k).1.1 (windowRect k).1.2 →
        (fieldRibbon c Ψ X P (b, col) (level e)).1 = 1 / 2 ∧
          (deriv (fieldRibbon c Ψ X P (b, col)) (level e)).1 = 0 ∧
          (fieldRibbon c Ψ X P (b, col) (level e)).2.1 ∈
            Ioo (Q (some (b, k)) 0) (Q (some (b, k)) 1) ∧
          0 < (fieldsFraming ν (b, col) (level e)).1 := fun b col k e n1 n2 hx => by
      cases col <;> first
        | exact absurd rfl n1
        | exact absurd rfl n2
        | exact ⟨rfl, ((hcur _ (by simp)).2 _).1, hbase b k _ hx, zero_lt_one⟩
    have hline : ∀ b above, (P (columnRibbon b above) 1).1 = 1 / 2 ∧
        (deriv (P (columnRibbon b above)) 1).1 = 0 ∧
        (P (columnRibbon b above) 1).2.1 ∈
          Ioo (Q (some (b, .field)) 0) (Q (some (b, .field)) 1) ∧
        0 < (ν (columnRibbon b above) 1).1 := fun b above => by
      obtain ⟨d0, d1⟩ := hP.leg b above true (Or.inr rfl)
      simp only [level, if_true] at d0 d1
      rw [hP.field]
      refine ⟨rfl, d0, hbase b .field _ ?_, d1⟩
      cases above <;> norm_num [windowRect]
    obtain ⟨z1, z2⟩ := hP.handle
    rcases k with _ | ⟨b, k⟩
    · have hm : (1 / 2 : ℝ) ∈ Ioo (Q none 0) (Q none 1) := by
        rw [hQ0, hQ1]
        exact ⟨hmid.1, hmid.2⟩
      cases top <;> simp only [FieldsColumn.legs, List.mem_singleton] at hp <;> subst hp <;>
        simp only [level, Bool.false_eq_true, if_false]
      · obtain ⟨d0, d1⟩ := hP.leg true true false (Or.inl rfl)
        simp only [level, Bool.false_eq_true, if_false] at d0 d1
        exact ⟨congrArg Prod.fst z2, d0, (congrArg (fun p => p.2.1) z2).symm ▸ hm, d1⟩
      · obtain ⟨d0, d1⟩ := hP.leg false true false (Or.inl rfl)
        simp only [level, Bool.false_eq_true, if_false] at d0 d1
        exact ⟨congrArg Prod.fst z1, d0, (congrArg (fun p => p.2.1) z1).symm ▸ hm, d1⟩
    · obtain ⟨t0, t1⟩ := hX.fan
      obtain ⟨b0, b1⟩ := hX.bottom
      obtain ⟨f0, f1⟩ := hX.field
      obtain ⟨u1, u2, u3⟩ := hX.leftEdge
      obtain ⟨v1, v2, v3⟩ := hX.rightEdge
      cases k <;> cases top <;>
        simp only [FieldsColumn.legs, CapCoupon.below, CapCoupon.above, List.map_cons, List.map_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hp <;>
        (try rcases hp with rfl | rfl | rfl) <;> first
          | exact hline b true
          | exact hline b false
          | (refine hwin b _ _ _ (by simp) (by simp) ?_
             simp only [level, Bool.false_eq_true, if_true, if_false, windowRect, mem_Ioo] at *
             constructor <;> linarith [hX.exit 0])
  · simp only [freeEnds, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (hP.floor false).2
    · exact (hP.floor true).2
    all_goals
      refine Eventually.of_forall fun t => ⟨rfl, ?_, rfl⟩
      show windowSide c _ (X .exit t) = _
      rw [hX.exit, windowSide_zero]

end DefectTQFT.FRS.Horseshoe

end
