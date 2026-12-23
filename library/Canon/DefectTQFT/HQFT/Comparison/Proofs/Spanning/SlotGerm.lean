/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.Faces

/-!
# The standard segment near an end of a slit

Near an end of a slit a triangle of the standard segment is an affine triangle of the row pushed
off the slit, so it has smooth points there at which it turns like its corners: left of a slit and
above it with the page, below it and right of it against the page.

## Main results

* `FieldTheoryResults.CutExterior.exists_stdFace_germ`: such a point on every triangle of a slot.
-/

open Set Filter Complex Topology FieldTheoryResults.SurgeryHQFT
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex position cross frame slitDir opened rise)
open FieldTheoryResults.PinchCollar (Segment)
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.CutExterior

variable {r : ℕ}

/-- The affine map of the triangle with corners `v`, in the last two barycentric coordinates. -/
def planeMap (v : Fin 3 → ℂ) (u : ℂ) : ℂ :=
  v 0 + u.re • (v 1 - v 0) + u.im • (v 2 - v 0)

/-- The linear part of the affine map of a triangle. -/
def planeLin (v : Fin 3 → ℂ) : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight (v 1 - v 0) + imCLM.smulRight (v 2 - v 0)

theorem hasFDerivAt_planeMap (v : Fin 3 → ℂ) (u : ℂ) :
    HasFDerivAt (planeMap v) (planeLin v) u := by
  have e : planeMap v = fun w => v 0 + planeLin v w :=
    funext fun w => by simp [planeMap, planeLin, add_assoc]
  rw [e]
  exact (planeLin v).hasFDerivAt.const_add _

theorem det_planeLin (v : Fin 3 → ℂ) : (planeLin v).det = cross (v 0) (v 1) (v 2) := by
  rw [Model.det_eq]
  simp [planeLin, cross]
  ring

theorem planeMap_eq_sum (v : Fin 3 → ℂ) (q : stdSimplex ℝ (Fin 3)) :
    planeMap v ⟨q 1, q 2⟩ = ∑ l, (q l : ℝ) • v l := by
  have h : (q 0 : ℝ) = 1 - q 1 - q 2 := by
    have := q.2.2
    rw [Fin.sum_univ_three] at this
    change q 0 + q 1 + q 2 = 1 at this
    linarith
  rw [Fin.sum_univ_three, h, planeMap]
  simp only [sub_smul, one_smul, smul_sub]
  abel

/-- **Near an end of a slit the push is smooth off its line, keeps the turn and goes close to that
end.** -/
theorem exists_pushed_germ (σ : Fin r → Bool) (k : Fin r) (β : Bool) (v : Fin 3 → ℂ)
    (hcross : cross (v 0) (v 1) (v 2) ≠ 0) {R : Set ℂ} (hR : IsOpen R) {u₁ : ℂ}
    (hu₁ : u₁ ∈ closure R) (hv : planeMap v u₁ = (k : ℕ) + endOffset β) :
    ∃ u ∈ R, ‖planeMap v u - (k : ℕ)‖ < 1 / 10 ∧
      DifferentiableAt ℝ (fun u => Model.push (slotCentres r) σ (planeMap v u)) u ∧
      0 < cross (v 0) (v 1) (v 2) *
        (fderiv ℝ (fun u => Model.push (slotCentres r) σ (planeMap v u)) u).det ∧
      1 / 20 < ‖Model.push (slotCentres r) σ (planeMap v u) - (k : ℕ)‖ ∧
      ‖Model.push (slotCentres r) σ (planeMap v u) - (k : ℕ)‖ < 1 / 20 + stripWidth / 2 ∧
      |(Model.push (slotCentres r) σ (planeMap v u) - (k : ℕ)).im| <
        |(Model.push (slotCentres r) σ (planeMap v u) - (k : ℕ)).re| := by
  set o : ℂ → ℂ := fun u => frame ((k : ℕ) : ℂ) (planeMap v u) with ho
  have hoc : Continuous o := Model.continuous_frame continuous_const
    (continuous_iff_continuousAt.2 fun u => (hasFDerivAt_planeMap v u).continuousAt)
  have ho₁ : o u₁ = ((if β then (1 / 20 : ℝ) else -(1 / 20) : ℝ) : ℂ) := by
    simp only [ho]
    rw [hv, frame, add_sub_cancel_left, endOffset, Complex.real_smul,
      mul_div_cancel_right₀ _ Model.slitDir_ne_zero]
  -- near the end
  have hup : ∀ s : ℝ, Continuous fun u => rise (o u).re (s * (o u).im) := fun s =>
    Model.continuous_rise (continuous_re.comp hoc) (continuous_const.mul (continuous_im.comp hoc))
  have hzero : ∀ s : ℝ, rise (o u₁).re (s * (o u₁).im) = 0 := fun s => by
    rw [ho₁, ofReal_im, mul_zero, Model.rise_zero, Model.chord, Real.sqrt_eq_zero', ofReal_re]
    cases β <;> norm_num
  set S : Set ℂ := R ∩ {u | |‖o u‖ - 1 / 20| < 1 / 1000} ∩
    {u | |(|(o u).re| - 1 / 20)| < 1 / 1000} ∩ {u | |rise (o u).re (1 * (o u).im)| < 1 / 1000} ∩
      {u | |rise (o u).re (-1 * (o u).im)| < 1 / 1000}
  have hS : IsOpen S := (((hR.inter
    (isOpen_lt (by fun_prop) continuous_const)).inter
      (isOpen_lt (by fun_prop) continuous_const)).inter
      (isOpen_lt (hup 1).abs continuous_const)).inter (isOpen_lt (hup (-1)).abs continuous_const)
  obtain ⟨u₂, hu₂⟩ : S.Nonempty := by
    refine (mem_closure_iff.1 hu₁ ({u | |‖o u‖ - 1 / 20| < 1 / 1000} ∩
      {u | |(|(o u).re| - 1 / 20)| < 1 / 1000} ∩ {u | |rise (o u).re (1 * (o u).im)| < 1 / 1000} ∩
        {u | |rise (o u).re (-1 * (o u).im)| < 1 / 1000}) ?_ ?_).mono ?_
    · exact (((isOpen_lt (by fun_prop) continuous_const).inter
        (isOpen_lt (by fun_prop) continuous_const)).inter
        (isOpen_lt (hup 1).abs continuous_const)).inter (isOpen_lt (hup (-1)).abs continuous_const)
    · simp only [mem_inter_iff, mem_ofPred_eq, hzero, abs_zero]
      rw [ho₁]
      cases β <;> norm_num
    · rintro u ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩
      exact ⟨⟨⟨⟨e, a⟩, b⟩, c⟩, d⟩
  -- off the line of the slit
  obtain ⟨u, huS, hne⟩ : ∃ u ∈ S, (o u).im ≠ 0 := by
    by_contra! h
    set f : ℂ → ℝ := fun u => (o u).im
    have hf : ∀ w, HasFDerivAt f
        (imCLM.comp ((slitDir⁻¹ • ContinuousLinearMap.id ℝ ℂ).comp (planeLin v))) w := fun w => by
      have hframe : HasFDerivAt (frame ((k : ℕ) : ℂ)) (slitDir⁻¹ • ContinuousLinearMap.id ℝ ℂ)
          (planeMap v w) := by
        show HasFDerivAt (fun z => (z - ((k : ℕ) : ℂ)) / slitDir) _ _
        simpa only [div_eq_mul_inv, id] using
          ((hasFDerivAt_id (𝕜 := ℝ) (planeMap v w)).sub_const ((k : ℕ) : ℂ)).mul_const slitDir⁻¹
      exact imCLM.hasFDerivAt.comp w (hframe.comp w (hasFDerivAt_planeMap v w))
    have hz : HasFDerivAt f (0 : ℂ →L[ℝ] ℝ) u₂ := (hasFDerivAt_const 0 u₂).congr_of_eventuallyEq
      (eventually_of_mem (hS.mem_nhds hu₂) fun w hw => h w hw)
    have h0 := (hf u₂).unique hz
    apply hcross
    rw [← det_planeLin, Model.det_eq]
    have k1 := DFunLike.congr_fun h0 1
    have k2 := DFunLike.congr_fun h0 I
    simp only [ContinuousLinearMap.comp_apply, imCLM_apply, smul_apply,
      ContinuousLinearMap.id_apply, zero_apply, smul_eq_mul, mul_im] at k1 k2
    simp [slitDir, Complex.inv_re, Complex.inv_im, Complex.normSq_apply] at k1 k2
    ring_nf at k1 k2 ⊢
    linear_combination (planeLin v 1).re * (10001 / 9999) * k2 -
      (planeLin v I).re * (10001 / 9999) * k1
  obtain ⟨⟨⟨⟨huR, hnorm⟩, hre⟩, hr₁⟩, hr₂⟩ := huS
  simp only [mem_ofPred_eq, abs_sub_lt_iff] at hnorm hre
  simp only [mem_ofPred_eq, one_mul, neg_one_mul] at hr₁ hr₂
  have hk : ‖planeMap v u - slotCentres r k‖ < 1 / 10 := by
    rw [← Model.norm_frame]
    exact lt_of_le_of_lt (show ‖o u‖ ≤ 1 / 20 + 1 / 1000 by linarith) (by norm_num)
  have hoff : ∀ j, (frame (slotCentres r j) (planeMap v u)).im = 0 →
      1 / 20 < |(frame (slotCentres r j) (planeMap v u)).re| := fun j hj => by
    rcases eq_or_ne j k with rfl | hjk
    · exact absurd hj hne
    · have h₁ := (isCentres_slotCentres (n := r)).apart j k hjk
      have h₂ := norm_sub_le_norm_sub_add_norm_sub (slotCentres r j) (planeMap v u)
        (slotCentres r k)
      rw [norm_sub_rev (slotCentres r j) (planeMap v u)] at h₂
      have h₃ := Complex.norm_le_abs_re_add_abs_im (frame (slotCentres r j) (planeMap v u))
      rw [hj, abs_zero, add_zero, Model.norm_frame] at h₃
      linarith
  obtain ⟨hpd, hdet⟩ := Model.contDiffAt_push isCentres_slotCentres σ hoff
  have hchain := (hpd.differentiableAt (by simp)).hasFDerivAt.comp u (hasFDerivAt_planeMap v u)
  set a : ℂ := ⟨(o u).re, opened (σ k) (o u)⟩
  have hpush : Model.push (slotCentres r) σ (planeMap v u) - (k : ℕ) = slitDir * a := by
    have h := Model.add_slitDir_mul_frame (slotCentres r k)
      (Model.push (slotCentres r) σ (planeMap v u))
    rw [Model.frame_push_self isCentres_slotCentres σ hk] at h
    rw [← h]
    exact add_sub_cancel_left _ _
  have hopen : |a.im| < 1 / 1000 := by
    show |opened (σ k) (o u)| < _
    rw [opened]
    split_ifs
    · exact hr₁
    · rwa [abs_neg]
  have hare : 49 / 1000 < |a.re| ∧ |a.re| < 51 / 1000 := by
    show _ < |(o u).re| ∧ |(o u).re| < _
    constructor <;> linarith
  refine ⟨u, huR, hk, hchain.differentiableAt, ?_, ?_, ?_, ?_⟩
  · rw [show (fun u => Model.push (slotCentres r) σ (planeMap v u)) =
      Model.push (slotCentres r) σ ∘ planeMap v from rfl, hchain.fderiv]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      at hdet ⊢
    have := det_planeLin v
    simp only [ContinuousLinearMap.det] at this
    rw [this]
    nlinarith [mul_self_pos.2 hcross, mul_pos hdet (mul_self_pos.2 hcross)]
  · exact (Model.norm_push_sub isCentres_slotCentres σ (planeMap v u) k).1.lt_of_ne' fun e =>
      hne ((Model.norm_push_sub isCentres_slotCentres σ (planeMap v u) k).2.1 e).1
  · rw [hpush, norm_mul, Model.norm_slitDir, one_mul]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im a) ?_
    norm_num [stripWidth]
    linarith [hare.2]
  · rw [hpush]
    simp only [mul_re, mul_im, slitDir]
    have e₁ := abs_add_le ((9999 / 10001 : ℝ) * a.im) (200 / 10001 * a.re)
    have e₂ := abs_sub_abs_le_abs_sub ((9999 / 10001 : ℝ) * a.re) (200 / 10001 * a.im)
    simp only [abs_mul, abs_of_pos (show (0 : ℝ) < 9999 / 10001 by norm_num),
      abs_of_pos (show (0 : ℝ) < 200 / 10001 by norm_num)] at e₁ e₂
    linarith [hare.1, hare.2, abs_nonneg a.im]

/-! ### The triangles of a slot -/

/-- A triangle of the first stage of the book in the plane. -/
theorem coe_tri_zero (i : Fin (4 * (r + 1))) (q : stdSimplex ℝ (Fin 3)) :
    ((bookSchedule ([] : List (Fin (r - 1) × Bool))).tri 0 i q : ℂ) =
      Model.straighten r (Model.push (slotCentres r) (Model.side (rowStage r) i)
        (∑ l, (q l : ℝ) • position (slotCentres r) (rowCorners r i l))) := by
  rw [tri_zero_eq]
  generalize bookSchedule ([] : List (Fin (r - 1) × Bool)) = hr
  rw [Model.stage_apply, Model.stagePoint, turnInv_of_nonpos _ hr.depth_zero.le, Model.lift]
  have hT : (fun i => anticlockwise (after (rowTable r) ((bookFlips ([] :
      List (Fin (r - 1) × Bool))).take 0) i)) = rowStage r :=
    funext fun i => by simp [after_nil, anticlockwise_rowTable]
  have hc : Model.centres (bookWord ([] : List (Fin (r - 1) × Bool))) (hr.depth 0) =
      slotCentres r :=
    funext fun k => by simp [Model.centres, slotCentres, hr.depth_zero, Braid.strand_zero]
  rw [hT, hc, Model.point, Model.sum_map_smul (turnover (rowTable r i).2) q
    fun l => position (slotCentres r) (rowStage r i l)]
  simp only [← anticlockwise_rowTable, anticlockwise_turnover]

/-- A point near a slot stays in the standard segment. -/
theorem stdFace_of_near {hr : 0 < r} (k : Fin r) (i : segmentTriangles r 0 r)
    (q : stdSimplex ℝ (Fin 3)) {z : ℂ} (hz : ‖z - (k : ℕ)‖ < 1 / 10)
    (h : ((turnedLayering ([] : List (Fin (r - 1) × Bool))).tri 0 (i : Fin (4 * (r + 1))) q : ℂ) =
      Model.straighten r z) : (stdFace hr i q : ℂ) = z := by
  set s := wholeSegment hr
  have hk : s.first ≤ (k : ℕ) ∧ (k : ℕ) < s.first + s.size :=
    ⟨Nat.zero_le _, by simp [s, wholeSegment]⟩
  have hcoord : s.coord ((turnedLayering ([] : List (Fin (r - 1) × Bool))).tri 0
      (i : Fin (4 * (r + 1))) q) = z - s.centre := by
    rw [Segment.coord, h, Model.flatten_straighten]
  show Model.straighten r ((s.centre : ℂ) +
    PinchCollar.radialPush s.core s.rect s.gauge 1 (s.coord _)) = z
  rw [hcoord, PinchCollar.radialPush_of_le s.core_mem.1 (s.rect_le_core hk.1 hk.2 hz.le),
    add_sub_cancel]
  exact Model.straighten_of_near isCentres_slotCentres (k := k) hz.le

/-- The corners of a triangle of the row turn like its order. -/
theorem cross_rowCorners (x : Index r) :
    0 < (if rowClockwise x then (-1 : ℝ) else 1) *
      cross (position (slotCentres r) (rowCorners r (number r x) 0))
        (position (slotCentres r) (rowCorners r (number r x) 1))
        (position (slotCentres r) (rowCorners r (number r x) 2)) := by
  have h := (bookSchedule ([] : List (Fin (r - 1) × Bool))).isStage_start (Nat.zero_le _)
  have hT : (fun i => anticlockwise (after (rowTable r) ((bookFlips ([] :
      List (Fin (r - 1) × Bool))).take 0) i)) = rowStage r :=
    funext fun i => by simp [after_nil, anticlockwise_rowTable]
  have hc : Model.centres (bookWord ([] : List (Fin (r - 1) × Bool)))
      ((bookSchedule ([] : List (Fin (r - 1) × Bool))).depth 0) = slotCentres r :=
    funext fun k => by
      simp [Model.centres, slotCentres, (bookSchedule _).depth_zero, Braid.strand_zero]
  rw [hT, hc] at h
  have ha := h.area_pos (number r x)
  have hrow : ∀ l, rowCorners r (number r x) l =
      rowStage r (number r x) (turnover (rowClockwise x) l) := fun l => by
    simp [rowCorners, rowTable]
  cases hcl : rowClockwise x <;>
    simp [hrow, hcl, turnover, Equiv.swap_apply_def, Model.area, cross] at ha ⊢ <;> linarith

/-- Half of a turned gap is the other half of the gap of the row, with the shift along it. -/
theorem tri_gap_eq_row (g : Fin (r + 1)) (b : Bool) (q q' : stdSimplex ℝ (Fin 3))
    (h₀ : (q' 0 : ℝ) = q 0 - q 2) (h₁ : (q' 1 : ℝ) = bif b then q 2 else q 1 + q 2)
    (h₂ : (q' 2 : ℝ) = bif b then q 1 + q 2 else q 2) :
    ((turnedLayering ([] : List (Fin (r - 1) × Bool))).tri 0 ((gapFlip g).pair b) q : ℂ) =
      Model.straighten r (Model.push (slotCentres r)
        (Model.side (rowStage r) ((gapFlip g).pair true))
        (∑ l, (q' l : ℝ) • position (slotCentres r)
          (rowCorners r ((gapFlip g).pair true) l))) := by
  rw [← coe_tri_zero, (turnedLayering_gap _ g b).1, (gapQuad_spec _ g).2.2.1 true q']
  refine congrArg (fun z => ((gapQuad _ g z : page r) : ℂ)) ?_
  have a : ∀ l, (stdSimplex.map (lowerFace turnOrder b).succAbove q : stdSimplex ℝ (Fin 4))
      ((lowerFace turnOrder b).succAbove l) = q l := fun l =>
    stdSimplex.map_succAbove_apply _ q l
  have a' : ∀ l, (stdSimplex.map (upperFace turnOrder true).succAbove q' : stdSimplex ℝ (Fin 4))
      ((upperFace turnOrder true).succAbove l) = q' l := fun l =>
    stdSimplex.map_succAbove_apply _ q' l
  have z := Model.map_succAbove_apply_self (lowerFace turnOrder b) q
  have z' := Model.map_succAbove_apply_self (upperFace turnOrder true) q'
  have := a 0; have := a 1; have := a 2; have := a' 0; have := a' 1; have := a' 2
  cases b <;>
    simp [lowerFace, upperFace, turnOrder, Fin.succAbove] at * <;>
    exact Subtype.ext (Prod.ext
      (congrArg (sided _ _) (by simp [scaled, evenRatios, *]; ring))
      (congrArg (sided _ _) (by simp [scaled, evenRatios, *]; ring)))

/-- Near a slot the standard segment is an affine triangle pushed, for a triangle of a slot with
corners `v` that turn with the page exactly left of and above the slit. -/
theorem exists_slotTriangle (hr : 0 < r) (k : Fin r) (m : Fin 4) :
    ∃ (σ : Fin r → Bool) (v : Fin 3 → ℂ) (β : Bool) (R : Set ℂ) (u₁ : ℂ), IsOpen R ∧
      u₁ ∈ closure R ∧ planeMap v u₁ = (k : ℕ) + endOffset β ∧
      0 < (if (m : ℕ) < 2 then (1 : ℝ) else -1) * cross (v 0) (v 1) (v 2) ∧
      (∀ u ∈ R, 0 < 1 - u.re - u.im ∧ 0 < u.re ∧ 0 < u.im) ∧
      ∀ q : stdSimplex ℝ (Fin 3), (⟨q 1, q 2⟩ : ℂ) ∈ R →
        ‖planeMap v ⟨q 1, q 2⟩ - (k : ℕ)‖ < 1 / 10 →
          ‖Model.push (slotCentres r) σ (planeMap v ⟨q 1, q 2⟩) - (k : ℕ)‖ < 1 / 10 →
          (stdFace hr (cellTriangle k m) q : ℂ) =
            Model.push (slotCentres r) σ (planeMap v ⟨q 1, q 2⟩) := by
  set O : Set ℂ := {u | 0 < 1 - u.re - u.im} ∩ {u | 0 < u.re} ∩ {u | 0 < u.im}
  set O' : Set ℂ := O ∩ {u | u.im < 1 - u.re - u.im}
  have hO : IsOpen O := ((isOpen_lt continuous_const (by fun_prop)).inter
    (isOpen_lt continuous_const continuous_re)).inter (isOpen_lt continuous_const continuous_im)
  have hO' : IsOpen O' := hO.inter (isOpen_lt continuous_im (by fun_prop))
  have hmem : ∀ u ∈ O, 0 < 1 - u.re - u.im ∧ 0 < u.re ∧ 0 < u.im := fun u hu =>
    ⟨hu.1.1, hu.1.2, hu.2⟩
  -- the approach to a corner
  have hcl : (0 : ℂ) ∈ closure O ∧ (1 : ℂ) ∈ closure O ∧ (1 : ℂ) ∈ closure O' := by
    have key : ∀ (p d : ℂ) (U : Set ℂ), (∀ t ∈ Ioo (0 : ℝ) (1 / 10), p + t • d ∈ U) →
        p ∈ closure U := fun p d U hU => by
      refine mem_closure_of_tendsto ((((continuous_const (y := p)).add
        (continuous_id.smul (continuous_const (y := d)))).tendsto' (0 : ℝ) p (by simp)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))) ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 10 by norm_num)] with t ht
      exact hU t ht
    refine ⟨key 0 ⟨1, 1⟩ _ fun t ht => ?_, key 1 ⟨-3, 1⟩ _ fun t ht => ?_,
      key 1 ⟨-3, 1⟩ _ fun t ht => ?_⟩ <;>
      simp [O, O', Complex.real_smul] <;> grind
  have hsum : ∀ (v : Fin 3 → ℂ) (q : stdSimplex ℝ (Fin 3)),
      ∑ l, (q l : ℝ) • v l = planeMap v ⟨q 1, q 2⟩ := fun v q => (planeMap_eq_sum v q).symm
  have hnot : ∀ (b : Bool) (g : Fin (r + 1)) (c : Bool),
      (gapFlip g).pair c ≠ number r (.inl (k, b)) := fun b g c e => by
    have := (number r).injective e
    cases c <;> simp at this
  have slot : ∀ (b : Bool), cellIndex k m = .inl (k, b) →
      ∀ (q : stdSimplex ℝ (Fin 3)),
      ((turnedLayering ([] : List (Fin (r - 1) × Bool))).tri 0
        (cellTriangle k m : Fin (4 * (r + 1))) q : ℂ) =
      Model.straighten r (Model.push (slotCentres r)
        (Model.side (rowStage r) (number r (.inl (k, b))))
        (planeMap (fun l => position (slotCentres r) (rowCorners r (number r (.inl (k, b))) l))
          ⟨q 1, q 2⟩)) := fun b e q => by
    rw [← hsum, ← coe_tri_zero]
    show ((turnedLayering _).tri 0 (number r (cellIndex k m)) q : ℂ) = _
    rw [e, (turnedLayering_of_notGap _ (hnot b)).1]
    rfl
  have gap : ∀ (g : Fin (r + 1)) (b : Bool), number r (cellIndex k m) = (gapFlip g).pair b →
      ∀ q : stdSimplex ℝ (Fin 3), (q 2 : ℝ) < q 0 →
      ((turnedLayering ([] : List (Fin (r - 1) × Bool))).tri 0
        (cellTriangle k m : Fin (4 * (r + 1))) q : ℂ) =
      Model.straighten r (Model.push (slotCentres r)
        (Model.side (rowStage r) ((gapFlip g).pair true))
        (planeMap (bif b then
            ![position (slotCentres r) .bottom, position (slotCentres r) (gapLeft g),
              position (slotCentres r) (gapRight g) + position (slotCentres r) (gapLeft g) -
                position (slotCentres r) .bottom]
          else ![position (slotCentres r) .bottom, position (slotCentres r) (gapRight g),
              position (slotCentres r) (gapRight g) + position (slotCentres r) (gapLeft g) -
                position (slotCentres r) .bottom]) ⟨q 1, q 2⟩)) := fun g b e q hq => by
    have hs : (q 0 : ℝ) + q 1 + q 2 = 1 := by
      have := q.2.2
      rwa [Fin.sum_univ_three] at this
    let q' : stdSimplex ℝ (Fin 3) := ⟨![q 0 - q 2, bif b then q 2 else q 1 + q 2,
        bif b then q 1 + q 2 else q 2],
      fun l => by
        have h₀ : (0 : ℝ) ≤ q 0 := q.2.1 0
        have h₁ : (0 : ℝ) ≤ q 1 := q.2.1 1
        have h₂ : (0 : ℝ) ≤ q 2 := q.2.1 2
        fin_cases l <;> cases b <;> simp <;> linarith,
      by rw [Fin.sum_univ_three]; cases b <;> simp <;> linarith⟩
    show ((turnedLayering _).tri 0 (number r (cellIndex k m)) q : ℂ) = _
    rw [e, tri_gap_eq_row g b q q' rfl rfl rfl, ← hsum]
    refine congrArg (Model.straighten r ∘ Model.push _ _) ?_
    have hc : ∀ l, rowCorners r ((gapFlip g).pair true) l =
        ![Vertex.bottom, gapRight g, gapLeft g] l := fun l => by
      show (rowTable r ((gapFlip g).pair true)).1 l = _
      rw [rowTable_gapFlip]
      cases b <;> fin_cases l <;> rfl
    have e₀ : (q' 0 : ℝ) = q 0 - q 2 := rfl
    have e₁ : (q' 1 : ℝ) = bif b then q 2 else q 1 + q 2 := rfl
    have e₂ : (q' 2 : ℝ) = bif b then q 1 + q 2 else q 2 := rfl
    simp only [hc, Fin.sum_univ_three, e₀, e₁, e₂]
    cases b <;>
      simp only [cond_true, cond_false, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;>
      module
  have hcross : ∀ g : Fin (r + 1), 0 < cross (position (slotCentres r) .bottom)
      (position (slotCentres r) (gapRight g)) (position (slotCentres r) (gapLeft g)) := fun g => by
    simpa [rowCorners, rowTable, rowStage, row, rowClockwise, turnover] using
      cross_rowCorners (r := r) (.inr (.inl (g, false)))
  have fin : ∀ (v : Fin 3 → ℂ) (σ : Fin r → Bool) (q : stdSimplex ℝ (Fin 3)),
      ((turnedLayering ([] : List (Fin (r - 1) × Bool))).tri 0
        (cellTriangle k m : Fin (4 * (r + 1))) q : ℂ) =
        Model.straighten r (Model.push (slotCentres r) σ (planeMap v ⟨q 1, q 2⟩)) →
      ‖Model.push (slotCentres r) σ (planeMap v ⟨q 1, q 2⟩) - (k : ℕ)‖ < 1 / 10 →
      (stdFace hr (cellTriangle k m) q : ℂ) =
        Model.push (slotCentres r) σ (planeMap v ⟨q 1, q 2⟩) :=
    fun v σ q h hn => stdFace_of_near k _ q hn h
  have hq₀ : ∀ q : stdSimplex ℝ (Fin 3), (⟨q 1, q 2⟩ : ℂ) ∈ O' → (q 2 : ℝ) < q 0 := fun q hq => by
    have hs : (q 0 : ℝ) + q 1 + q 2 = 1 := by
      have := q.2.2
      rwa [Fin.sum_univ_three] at this
    have h : (q 2 : ℝ) < 1 - q 1 - q 2 := hq.2
    linarith
  fin_cases m
  · refine ⟨_, _, false, O', 1, hO', hcl.2.2, ?_, ?_, fun u hu => hmem u hu.1, fun q hq _ hn =>
      fin _ _ q (gap k.castSucc false rfl q (hq₀ q hq)) hn⟩
    · rw [← position_end k false]
      simp [planeMap, gapRight]
    · have := hcross k.castSucc
      simp [cross] at this ⊢
      linarith
  · refine ⟨_, _, false, O, 0, hO, hcl.1, ?_, ?_, hmem, fun q _ _ hn =>
      fin _ _ q (slot true rfl q) hn⟩
    · rw [← position_end k false]
      simp [planeMap, (rowCorners_slot k).2]
    · simpa [rowClockwise] using cross_rowCorners (r := r) (.inl (k, true))
  · refine ⟨_, _, false, O, 1, hO, hcl.2.1, ?_, ?_, hmem, fun q _ _ hn =>
      fin _ _ q (slot false rfl q) hn⟩
    · rw [← position_end k false]
      simp [planeMap, (rowCorners_slot k).1]
    · simpa [rowClockwise] using cross_rowCorners (r := r) (.inl (k, false))
  · refine ⟨_, _, true, O', 1, hO', hcl.2.2, ?_, ?_, fun u hu => hmem u hu.1, fun q hq _ hn =>
      fin _ _ q (gap k.succ true rfl q (hq₀ q hq)) hn⟩
    · rw [← position_end k true]
      simp [planeMap, gapLeft]
    · have := hcross k.succ
      simp [cross] at this ⊢
      linarith

/-- **Every triangle of a slot has next to an end of the slit a smooth point at which it turns
with the page exactly left of and above the slit.** -/
theorem exists_stdFace_germ (hr : 0 < r) (k : Fin r) (m : Fin 4) :
    ∃ (q₀ : stdSimplex ℝ (Fin 3)) (F : ℂ → ℂ), (∀ i, (0 : ℝ) < q₀ i) ∧
      (∀ᶠ q in 𝓝 q₀, (stdFace hr (cellTriangle k m) q : ℂ) = (k : ℕ) + F ⟨q 1, q 2⟩) ∧
      DifferentiableAt ℝ F ⟨q₀ 1, q₀ 2⟩ ∧
      0 < (if (m : ℕ) < 2 then (1 : ℝ) else -1) * (fderiv ℝ F ⟨q₀ 1, q₀ 2⟩).det ∧
      1 / 20 < ‖F ⟨q₀ 1, q₀ 2⟩‖ ∧ ‖F ⟨q₀ 1, q₀ 2⟩‖ < 1 / 20 + stripWidth / 2 ∧
      |(F ⟨q₀ 1, q₀ 2⟩).im| < |(F ⟨q₀ 1, q₀ 2⟩).re| := by
  obtain ⟨σ, v, β, R, u₁, hR, hu₁, hv, hsign, hin, hform⟩ := exists_slotTriangle hr k m
  have hc : cross (v 0) (v 1) (v 2) ≠ 0 := fun e => by simp [e] at hsign
  obtain ⟨u, huR, hk, hd, hdet, h₁, h₂, h₃⟩ := exists_pushed_germ σ k β v hc hR hu₁ hv
  obtain ⟨p₀, p₁, p₂⟩ := hin u huR
  let q₀ : stdSimplex ℝ (Fin 3) := ⟨![1 - u.re - u.im, u.re, u.im], fun l => by
    fin_cases l <;> simp <;> linarith, by rw [Fin.sum_univ_three]; simp; ring⟩
  have hu : (⟨q₀ 1, q₀ 2⟩ : ℂ) = u := Complex.ext rfl rfl
  refine ⟨q₀, fun u => Model.push (slotCentres r) σ (planeMap v u) - (k : ℕ),
    fun i => by fin_cases i <;> simpa [q₀], ?_, ?_, ?_, ?_⟩
  · have hl : ∀ l, Continuous fun q : stdSimplex ℝ (Fin 3) => (q l : ℝ) := fun l =>
      (continuous_apply l).comp continuous_subtype_val
    have hw : Continuous fun q : stdSimplex ℝ (Fin 3) => (⟨q 1, q 2⟩ : ℂ) := by
      simp only [Complex.mk_eq_add_mul_I]
      exact (continuous_ofReal.comp (hl 1)).add
        ((continuous_ofReal.comp (hl 2)).mul continuous_const)
    have hcont : ContinuousAt (fun u => ‖planeMap v u - (k : ℕ)‖) u :=
      ((hasFDerivAt_planeMap v u).continuousAt.sub continuousAt_const).norm
    have hcont' : ContinuousAt
        (fun u => ‖Model.push (slotCentres r) σ (planeMap v u) - (k : ℕ)‖) u :=
      (hd.continuousAt.sub continuousAt_const).norm
    have hev : ∀ᶠ w in 𝓝 u, w ∈ R ∧ ‖planeMap v w - (k : ℕ)‖ < 1 / 10 ∧
        ‖Model.push (slotCentres r) σ (planeMap v w) - (k : ℕ)‖ < 1 / 10 :=
      (hR.eventually_mem huR).and ((hcont.eventually_lt continuousAt_const hk).and
        (hcont'.eventually_lt continuousAt_const (h₂.trans (by norm_num [stripWidth]))))
    refine ((hw.tendsto' q₀ u hu).eventually hev).mono fun q hq => ?_
    rw [hform q hq.1 hq.2.1 hq.2.2, add_sub_cancel]
  · rw [hu]
    exact hd.sub_const _
  · rw [hu, fderiv_sub_const]
    split_ifs at hsign ⊢ <;> nlinarith
  · rw [hu]
    exact ⟨h₁, h₂, h₃⟩

end FieldTheoryResults.CutExterior

end
