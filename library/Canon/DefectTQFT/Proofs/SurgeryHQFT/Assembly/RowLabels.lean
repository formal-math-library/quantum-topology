/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BindingClasses
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.Presentation.Gauge
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Monodromy.HoleArcs

/-!
# The gauge of the first row

The corners of the first row lie in the first page at the vertices of the straight model, and
their classes in the manifold are the six corners of the rim and two ends of slits for each
component.  A gauge at these points turns a degree with the labels of a presentation into one
that is, on the edges of a tree of the first row, the labels themselves or one: the edge from the
bottom to the left end of a slit has the label of the slot, the lower half of a slit has one and
the upper half the label of its component.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.rowDegree`: the degrees of the edges of the row.
* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.IsRowLabelled`: the normal form.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.exists_gauge_rowLabels`: the gauge.
-/

open Complex (I)
open Set Function
open scoped Manifold ContDiff

universe w' v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT

theorem PathDegree.gauge_gauge {G : Type w'} [Group G] {W : Type} [TopologicalSpace W]
    (ρ : PathDegree W G) (l m : W → G) :
    (ρ.gauge l).gauge m = ρ.gauge fun x => l x * m x := by
  simp only [PathDegree.gauge, PathDegree.mk.injEq]
  funext x y p
  group

namespace OpenBook

open TetraSystem Stages
open Model (Vertex position slitDir opened push straighten peak mid frame)

variable {n : ℕ}

/-- The centres of the slots. -/
def slotCentres (n : ℕ) : Fin n → ℂ :=
  fun k => k.val

theorem isCentres_slotCentres : Model.IsCentres (slotCentres n) := by
  have h : slotCentres n = fun k => Braid.strand [] k 0 :=
    funext fun k => (Braid.strand_zero _ k).symm
  rw [h]
  exact Model.isCentres_strand [] 0

/-- The place of a vertex in the first page. -/
def rowPoint (v : Vertex n) : ℂ :=
  straighten n (position (slotCentres n) v)

theorem rowPoint_injective : Injective (rowPoint (n := n)) :=
  (Model.straighten_injective n).comp isCentres_slotCentres.position_injective

theorem position_end (k : Fin n) (b : Bool) :
    position (slotCentres n) (bif b then .rightEnd k else .leftEnd k) =
      k.val + endOffset b := by
  cases b <;> simp [position, slotCentres, endOffset, sub_eq_add_neg]

theorem rowPoint_end (k : Fin n) (b : Bool) :
    rowPoint (bif b then .rightEnd k else .leftEnd k) = k.val + endOffset b := by
  rw [rowPoint, position_end]
  refine Model.straighten_of_near isCentres_slotCentres (k := k) ?_
  rw [slotCentres, add_sub_cancel_left, norm_endOffset]
  norm_num

theorem endOffset_injective : Injective endOffset := by
  intro b b' e
  have := congrArg Complex.re e
  cases b <;> cases b' <;> simp [endOffset, slitDir] at this <;> first | rfl | linarith

theorem norm_rowPoint_rimPair (j : Fin 6) :
    ‖rowPoint (Model.rimPair n j).1 + 9‖ = (n : ℝ) + 9 := by
  rw [rowPoint, (Model.norm_straighten_add_nine_le_iff n _).2]
  have hw := Model.halfWide_pos n
  have hp := Model.one_lt_peak n
  fin_cases j <;>
    simp [Model.rimPair, Model.rimEdges, position, Model.hexSize, abs_of_pos hw,
      abs_of_pos (by linarith : (0 : ℝ) < peak n), hw.ne', (by linarith : peak n ≠ 0)] <;>
    field_simp <;> ring_nf <;> norm_num

/-- The vertices lie in the first page. -/
theorem rowPoint_mem_page (v : Vertex n) : rowPoint v ∈ page n := by
  have hrim : ∀ j, rowPoint (Model.rimPair n j).1 ∈ page n := fun j => by
    have hn := norm_rowPoint_rimPair (n := n) j
    refine ⟨hn.le, fun k => ?_⟩
    by_contra hlt
    exact (norm_add_nine_lt_of_near (k := k) ((not_le.1 hlt).le.trans (by norm_num))).ne hn
  have hend : ∀ (k : Fin n) b, rowPoint (bif b then .rightEnd k else .leftEnd k) ∈ page n :=
    fun k b => by
    rw [rowPoint_end]
    exact slot_add_mem_page k (norm_endOffset b).ge (by rw [norm_endOffset]; norm_num)
  cases v with
  | top => exact hrim 0
  | leftUp => exact hrim 1
  | leftDown => exact hrim 2
  | bottom => exact hrim 3
  | rightDown => exact hrim 4
  | rightUp => exact hrim 5
  | leftEnd k => exact hend k false
  | rightEnd k => exact hend k true

/-- The straightening keeps the sides of the real line. -/
theorem exists_im_straighten (z : ℂ) : ∃ c : ℝ,
    (straighten n z).im = c * z.im ∧ (z.im ≠ 0 → 0 < c) := by
  refine ⟨Model.newSize n (z - mid n) / Model.discSize n (z - mid n), ?_, fun h => ?_⟩
  · simp [straighten, Model.radialMove]
  · have e : z - mid n ≠ 0 := fun e => h (by simpa using congrArg Complex.im e)
    exact div_pos (Model.newSize_pos n e) ((Model.isSize_discSize n).pos _ e)

variable (w : List (Fin (n - 1) × Bool))

/-- An affine combination along the edge between two vertices of a simplex. -/
theorem sum_edgeCurve {m : ℕ} (v : Fin m → ℂ) (a b : Fin m) (t : unitInterval) :
    ∑ l, (edgeCurve a b t l : ℝ) • v l = (1 - (t : ℝ)) • v a + (t : ℝ) • v b := by
  show ∑ l, (stdSimplex.map ![a, b] (stdSimplexHomeomorphUnitInterval.symm t) : Fin m → ℝ) l • v l = _
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_smul]
  have hfib := Finset.sum_fiberwise Finset.univ ![a, b]
    fun j => (stdSimplexHomeomorphUnitInterval.symm t j : ℝ) • v (![a, b] j)
  rw [Fin.sum_univ_two] at hfib
  refine Eq.trans ?_ hfib
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr (by simp) fun j hj => ?_
  rw [(Finset.mem_filter.1 hj).2]

/-- **The first row in the page**, along an edge. -/
theorem coe_tri_zero_edgeCurve (x : Index n) (a b : Fin 3) (t : unitInterval) :
    ((bookSchedule w).tri 0 (number n x) (edgeCurve a b t) : ℂ) =
      straighten n (push (slotCentres n) (Model.side (rowStage n) (number n x))
        ((1 - (t : ℝ)) • position (slotCentres n) (row x (turnover (rowClockwise x) a)) +
          (t : ℝ) • position (slotCentres n) (row x (turnover (rowClockwise x) b)))) := by
  generalize bookSchedule w = hr
  have h := hr.motion_tri (Nat.zero_le _) (number n x) (edgeCurve a b t)
  rw [hr.motion_zero] at h
  simp only at h
  rw [h, Model.stage_apply, Model.stagePoint, turnInv_of_nonpos _ hr.depth_zero.le, Model.lift]
  have hT : (fun i => anticlockwise (after (rowTable n) ((bookFlips w).take 0) i)) = rowStage n :=
    funext fun i => by simp [after_nil, anticlockwise_rowTable]
  have hc : Model.centres (bookWord w) (hr.depth 0) = slotCentres n :=
    funext fun k => by simp [Model.centres, slotCentres, hr.depth_zero, Braid.strand_zero]
  have hσ : (after (rowTable n) ((bookFlips w).take 0) (number n x)).2 = rowClockwise x := by
    simp [after_nil, rowTable]
  rw [hT, hc, hσ, map_edgeCurve, Model.point, sum_edgeCurve]
  simp [rowStage]

/-- The push moves no corner of a triangle. -/
theorem push_position (b : Fin n → Bool) (v : Vertex n) :
    push (slotCentres n) b (position (slotCentres n) v) = position (slotCentres n) v := by
  simp only [push, add_eq_left]
  refine Finset.sum_eq_zero fun k _ => ?_
  suffices h : opened (b k) (frame (slotCentres n k) (position (slotCentres n) v)) =
      (frame (slotCentres n k) (position (slotCentres n) v)).im by rw [h, sub_self, zero_smul]
  by_cases hfar : 1 / 10 ≤ ‖position (slotCentres n) v - slotCentres n k‖
  · exact Model.opened_of_far _ (by rwa [Model.norm_frame])
  obtain ⟨β, rfl⟩ : ∃ β, v = bif β then .rightEnd k else .leftEnd k := by
    have hn := (n.cast_nonneg : (0 : ℝ) ≤ n)
    have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    have hre := (abs_le.1 ((Complex.abs_re_le_norm _).trans (not_le.1 hfar).le))
    have him := (abs_le.1 ((Complex.abs_im_le_norm _).trans (not_le.1 hfar).le))
    have hp := Model.one_lt_peak n
    rcases v with _ | _ | _ | _ | _ | _ | l | l
    · exfalso; simp [position, slotCentres] at him; linarith
    · exfalso; simp [position, slotCentres] at him; linarith
    · exfalso; simp [position, slotCentres] at him; linarith
    · exfalso; simp [position, slotCentres] at him; linarith
    · exfalso; simp [position, slotCentres] at him; linarith
    · exfalso; simp [position, slotCentres] at him; linarith
    all_goals
      obtain rfl : l = k := by
        by_contra hne
        have h₁ := one_le_norm_natCast_sub fun e' : l.val = k.val => hne (Fin.ext e')
        have h₂ := (not_le.1 hfar).le
        first
          | (rw [show position (slotCentres n) (Vertex.leftEnd l) = _ from position_end l false,
               slotCentres] at h₂
             have := norm_sub_le ((l.val : ℂ) + endOffset false - k.val) (endOffset false)
             rw [norm_endOffset, show (l.val : ℂ) + endOffset false - k.val - endOffset false =
               (l.val : ℂ) - k.val by ring] at this
             linarith)
          | (rw [show position (slotCentres n) (Vertex.rightEnd l) = _ from position_end l true,
               slotCentres] at h₂
             have := norm_sub_le ((l.val : ℂ) + endOffset true - k.val) (endOffset true)
             rw [norm_endOffset, show (l.val : ℂ) + endOffset true - k.val - endOffset true =
               (l.val : ℂ) - k.val by ring] at this
             linarith)
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  have e : frame (slotCentres n k)
      (position (slotCentres n) (bif β then .rightEnd k else .leftEnd k)) =
      ((if β then (1 / 20 : ℝ) else -(1 / 20) : ℝ) : ℂ) := by
    rw [position_end, frame, slotCentres, add_sub_cancel_left, endOffset, Complex.real_smul,
      mul_div_cancel_right₀ _ Model.slitDir_ne_zero]
  have hch : ∀ y : ℝ, y = 1 / 20 ∨ y = -(1 / 20) → Model.chord y = 0 := fun y hy => by
    rw [Model.chord, Real.sqrt_eq_zero']
    rcases hy with rfl | rfl <;> norm_num
  rw [e]
  cases b k <;> cases β <;> simp [opened, Model.rise_zero, hch]

/-- The corners of the first row. -/
theorem coe_tri_zero_vertex (x : Index n) (a : Fin 3) :
    ((bookSchedule w).tri 0 (number n x) (stdSimplex.vertex a) : ℂ) =
      rowPoint (row x (turnover (rowClockwise x) a)) := by
  have h := coe_tri_zero_edgeCurve w x a a 0
  rw [(edgeCurve a a).source] at h
  rw [h]
  simp [rowPoint, push_position]

/-- An edge of the first row, in the plane without the slots. -/
def rowPath (x : Index n) (a b : Fin 3) :
    Path (⟨(bookSchedule w).tri 0 (number n x) (stdSimplex.vertex a),
        page_subset_punctured (Subtype.prop _)⟩ : punctured n)
      ⟨(bookSchedule w).tri 0 (number n x) (stdSimplex.vertex b),
        page_subset_punctured (Subtype.prop _)⟩ :=
  (edgeCurve a b).map (f := fun q => (⟨(bookSchedule w).tri 0 (number n x) q,
    page_subset_punctured (Subtype.prop _)⟩ : punctured n)) (by fun_prop)

/-- **The edge from the bottom to the left end of a slit runs below the slots.** -/
theorem im_rowPath_leg (k : Fin n) (t : unitInterval) :
    (rowPath w (.inl (k, false)) 0 1 t : ℂ).im < 0 := by
  show (((bookSchedule w).tri 0 _ (edgeCurve 0 1 t) : page n) : ℂ).im < 0
  rw [coe_tri_zero_edgeCurve]
  have e₀ : row (.inl (k, false)) (turnover (rowClockwise (.inl (k, false))) 0) =
      (Vertex.bottom : Vertex n) := by
    simp [row, rowClockwise, turnover, Equiv.swap_apply_def]
  have e₁ : row (.inl (k, false)) (turnover (rowClockwise (.inl (k, false))) 1) =
      Vertex.leftEnd k := by simp [row, rowClockwise, turnover]
  rw [e₀, e₁]
  set z := (1 - (t : ℝ)) • position (slotCentres n) .bottom +
    (t : ℝ) • position (slotCentres n) (.leftEnd k)
  have hp : (1000 : ℝ) * ((n : ℝ) + 1) = peak n := rfl
  have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  have hk₀ := (k.val.cast_nonneg : (0 : ℝ) ≤ (k.val : ℝ))
  have hre : z.re = (1 - (t : ℝ)) * mid n + (t : ℝ) * (k.val - 9999 / 200020) := by
    simp only [z, Complex.add_re, Complex.smul_re, smul_eq_mul, position, slotCentres,
      Complex.sub_re, Complex.natCast_re, slitDir]
    ring
  have him : z.im = (1 - (t : ℝ)) * -peak n + (t : ℝ) * (-(200 / 200020)) := by
    simp only [z, Complex.add_im, Complex.smul_im, smul_eq_mul, position, slotCentres,
      Complex.sub_im, Complex.natCast_im, slitDir]
    ring
  obtain ⟨ht₀, ht₁⟩ := t.2
  have hneg : z.im < 0 := by
    rw [him]
    nlinarith
  suffices h : (push (slotCentres n) (Model.side (rowStage n) (number n (.inl (k, false)))) z).im
      ≤ z.im by
    obtain ⟨c, e, hc⟩ := exists_im_straighten (n := n) (push (slotCentres n)
      (Model.side (rowStage n) (number n (.inl (k, false)))) z)
    rw [e]
    exact mul_neg_of_pos_of_neg (hc (by linarith)) (by linarith)
  have hdir : (I * slitDir).im = 9999 / 10001 := by simp [slitDir]
  simp only [push, Complex.add_im, Complex.im_sum, Complex.smul_im, hdir, smul_eq_mul]
  refine add_le_iff_nonpos_right _ |>.2 (Finset.sum_nonpos fun j _ => ?_)
  refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) (by norm_num)
  set o := frame (slotCentres n j) z
  rcases le_or_gt (1 / 10) ‖o‖ with hfar | hnear
  · exact (Model.opened_of_far _ hfar).le
  rw [Model.norm_frame] at hnear
  have hzre := abs_le.1 ((Complex.abs_re_le_norm _).trans hnear.le)
  have hzim := abs_le.1 ((Complex.abs_im_le_norm _).trans hnear.le)
  simp only [Complex.sub_re, Complex.sub_im, slotCentres, Complex.natCast_re,
    Complex.natCast_im, sub_zero] at hzre hzim
  have hsmall : (1 - (t : ℝ)) * ((n : ℝ) + 1) ≤ 1 / 9000 := by
    rw [him, ← hp] at hzim
    nlinarith
  have hmid : |mid n - k.val| ≤ (n : ℝ) := by
    rw [abs_le]; unfold mid; constructor <;> linarith
  obtain rfl : j = k := by
    by_contra hne
    have : (1 : ℝ) ≤ |(j.val : ℝ) - k.val| := by
      have := one_le_norm_natCast_sub fun e : j.val = k.val => hne (Fin.ext e)
      rwa [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs] at this
    rw [hre] at hzre
    have h₁ := abs_le.1 hmid
    rcases le_abs.1 this with h | h <;> nlinarith
  have hoim : o.im = (1 - (t : ℝ)) * (-peak n * 9999 - (mid n - j.val) * 200) / 10001 := by
    simp [o, frame, slotCentres, Complex.div_im, Complex.normSq_apply, slitDir, hre, him]
    ring
  rcases ht₁.eq_or_lt with h1 | h1
  · have e : o = ((-(1 / 20) : ℝ) : ℂ) := by
      simp only [o, z, h1, sub_self, zero_smul, one_smul, zero_add]
      simp [position, slotCentres, frame, Complex.real_smul, neg_div]
      exact mul_div_cancel_right₀ _ Model.slitDir_ne_zero
    have hch : Model.chord (-(1 / 20)) = 0 := by
      rw [Model.chord, Real.sqrt_eq_zero']; norm_num
    rw [e]
    cases Model.side (rowStage n) (number n (.inl (j, false))) j <;>
      simp [opened, Model.rise_zero] <;> linarith
  · have ho : o.im < 0 := by
      rw [hoim]
      refine div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) ?_) (by norm_num)
      have h₁ := abs_le.1 hmid
      rw [← hp]
      linarith
    rw [opened, if_neg (by rintro (h | ⟨h, -⟩) <;> linarith)]
    have hr := Model.chord_le_rise o.re (-o.im)
    have hc := Model.closed_rise o.re (-o.im)
    rw [max_eq_right (by linarith)] at hc
    have hle : Model.closed ⟨o.re, Model.rise o.re (-o.im)⟩ ≤ Model.rise o.re (-o.im) :=
      mul_le_of_le_one_left ((Model.chord_nonneg _).trans hr) (Real.smoothTransition.le_one _)
    linarith

/-- The halves of a slit, from its centre. -/
theorem coe_rowPath_arc (k : Fin n) (b : Bool) (t : unitInterval) :
    ∃ y, 0 ≤ y ∧ ‖slitDir * (⟨((t : ℝ) * 2 - 1) / 20, bif b then y else -y⟩ : ℂ)‖ = 1 / 20 ∧
      (rowPath w (.inl (k, b)) (bif b then 0 else 1) (bif b then 1 else 2) t : ℂ) =
        k.val + slitDir * ⟨((t : ℝ) * 2 - 1) / 20, bif b then y else -y⟩ := by
  set x := ((t : ℝ) * 2 - 1) / 20 with hx
  have hxa : |x| ≤ 1 / 20 := by
    rw [abs_le, hx]; constructor <;> linarith [t.2.1, t.2.2]
  refine ⟨Model.chord x, Model.chord_nonneg x, ?_, ?_⟩
  · rw [norm_mul, Model.norm_slitDir, one_mul]
    have := (Model.norm_opened b (x : ℂ)).2.2 ⟨Complex.ofReal_im x, by simpa using hxa⟩
    cases b <;> simpa [opened, Model.rise_zero] using this
  show (((bookSchedule w).tri 0 _ (edgeCurve _ _ t) : page n) : ℂ) = _
  rw [coe_tri_zero_edgeCurve]
  have hside : Model.side (rowStage n) (number n (.inl (k, b))) k = b := by
    cases b
    · refine Model.side_eq_false_of_back ?_ (l := 0) ?_ ?_
      · simp only [rowStage, Equiv.symm_apply_apply, row]
        intro i j e
        fin_cases i <;> fin_cases j <;> simp at e ⊢
      all_goals simp [rowStage, row]
    · exact decide_eq_true ⟨2, by simp [rowStage, row], by simp [rowStage, row]⟩
  have ez : (1 - (t : ℝ)) • position (slotCentres n)
        (row (.inl (k, b)) (turnover (rowClockwise (.inl (k, b))) (bif b then 0 else 1))) +
      (t : ℝ) • position (slotCentres n)
        (row (.inl (k, b)) (turnover (rowClockwise (.inl (k, b))) (bif b then 1 else 2))) =
      k.val + slitDir * (x : ℂ) := by
    cases b <;> simp [row, rowClockwise, turnover, position,
      slotCentres, hx, Complex.real_smul] <;> ring
  rw [ez]
  have hnear : ‖(k.val : ℂ) + slitDir * (x : ℂ) - slotCentres n k‖ < 1 / 10 := by
    rw [slotCentres, add_sub_cancel_left, norm_mul, Model.norm_slitDir, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hframe : frame (slotCentres n k) (k.val + slitDir * (x : ℂ)) = (x : ℂ) := by
    rw [frame, slotCentres, add_sub_cancel_left, mul_div_cancel_left₀ _ Model.slitDir_ne_zero]
  rw [Model.straighten_of_near isCentres_slotCentres (k := k)
      (Model.norm_push_sub_lt isCentres_slotCentres _ hnear).le,
    ← Model.add_slitDir_mul_frame (slotCentres n k) (push _ _ _),
    Model.frame_push_self isCentres_slotCentres _ hnear, hframe, hside]
  cases b <;> simp [slotCentres, opened, Model.rise_zero]

theorem upper_mem_rayless (k : Fin n) {x y : ℝ} (hy : 0 ≤ y)
    (h : ‖slitDir * (⟨x, y⟩ : ℂ)‖ = 1 / 20) :
    (k.val : ℂ) + slitDir * ⟨x, y⟩ ∈ rayless k (1 - I) := by
  refine mem_rayless_iff.2 ⟨by rw [h]; norm_num, fun r hr e => ?_⟩
  have e₁ := congrArg Complex.re e
  have e₂ := congrArg Complex.im e
  simp [slitDir] at e₁ e₂
  obtain rfl : r = 0 := by nlinarith
  simp [e] at h

theorem lower_mem_rayless (k : Fin n) {x y : ℝ} (hy : 0 ≤ y)
    (h : ‖slitDir * (⟨x, -y⟩ : ℂ)‖ = 1 / 20) :
    (k.val : ℂ) + slitDir * ⟨x, -y⟩ ∈ rayless k I := by
  refine mem_rayless_iff.2 ⟨by rw [h]; norm_num, fun r hr e => ?_⟩
  have e₁ := congrArg Complex.re e
  have e₂ := congrArg Complex.im e
  simp [slitDir] at e₁ e₂
  obtain rfl : r = 0 := by nlinarith
  simp [e] at h

/-- A point at a hole goes to the circle of the hole on the way back to the page. -/
theorem coe_toPage_of_near (k : Fin n) {o : ℂ} (ho₀ : o ≠ 0) (ho : ‖o‖ ≤ 1 / 20)
    {p : punctured n} (hp : (p : ℂ) = k.val + o) :
    (toPage n p : ℂ) = k.val + ((1 / 20 / ‖o‖ : ℝ) : ℂ) * o := by
  have hd : 0 < ‖o‖ := norm_pos_iff.2 ho₀
  have hpush : holePush n p = k.val + ((1 / 20 / ‖o‖ : ℝ) : ℂ) * o := by
    rw [holePush, Finset.sum_eq_single k (fun l _ hl => ?_) (by simp)]
    · rw [hp, add_sub_cancel_left, max_eq_right (by linarith), sub_div, div_self hd.ne']
      push_cast
      ring
    · have := norm_sub_slot_ge (p := (p : ℂ)) (k := k.val) (δ := 1 / 20)
        (by rwa [hp, add_sub_cancel_left]) (j := l.val) fun e => hl (Fin.ext e)
      rw [max_eq_left (by linarith)]
      simp
  show discClamp n (holePush n p) = _
  rw [hpush, discClamp_of_le (norm_add_nine_lt_of_near (k := k) ?_).le]
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ hd.ne']
  norm_num

namespace Presentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
  {o : Manifold.Orientation J M} {g : C(M, X)} (P : Presentation φ w t d o g)

/-- The degree of an edge of the first row. -/
def rowDegree (ρ : PathDegree M G) (x : Index n) (a b : Fin 3) : G :=
  ρ.deg ((edgeCurve a b).map (P.rowMap (number n x)).continuous)

theorem bindingDegree_eq_rowDegree (ρ : PathDegree M G) (y : Fin 6 ⊕ (Fin n × Bool)) :
    P.bindingDegree ρ y = P.rowDegree ρ (boundEdge n y).1
      ((boundEdge n y).2.succAbove 0) ((boundEdge n y).2.succAbove 1) :=
  rfl

/-- **The first row has the labels**: on a tree of its edges, each read from its lower end, the
labels of the slots and the components, or one. -/
structure IsRowLabelled (ρ : PathDegree M G) (t : Fin n → G)
    (d : ReshetikhinTuraev.Component w → G) : Prop where
  /-- The edge from the bottom to the left end of a slit has the label of the slot. -/
  leg : ∀ k, P.rowDegree ρ (.inl (k, false)) 0 1 = t k
  /-- The lower half of a slit has the degree one. -/
  lower : ∀ k, P.bindingDegree ρ (.inr (k, false)) = 1
  /-- The upper half of a slit has the label of its component. -/
  upper : ∀ k, P.bindingDegree ρ (.inr (k, true)) = d (ReshetikhinTuraev.Component.mk w k)
  /-- The sides of the rim but the last have the degree one. -/
  rim : ∀ j : Fin 6, j ≠ 5 → P.bindingDegree ρ (.inl j) = 1

theorem rowDegree_eq_comap (ρ : PathDegree M G) (x : Index n) (a b : Fin 3) :
    P.rowDegree ρ x a b = (ρ.comap P.pageStart).deg (rowPath w x a b) := by
  rw [rowDegree, PathDegree.comap_deg]
  exact ρ.deg_eq_of_apply_eq _ _ fun s =>
    (P.pageStart_of_mem (p := rowPath w x a b s)
      ((bookSchedule w).tri 0 (number n x) (edgeCurve a b s)).2).symm

/-- A vertex of the straight model in the manifold. -/
def vertexPoint (v : Vertex n) : M :=
  P.quot (⟨rowPoint v, rowPoint_mem_page v⟩, ⟨0, le_rfl, zero_le_one⟩)

theorem rowMap_vertex (x : Index n) (a : Fin 3) :
    P.rowMap (number n x) (stdSimplex.vertex a) =
      P.vertexPoint (row x (turnover (rowClockwise x) a)) :=
  congrArg (fun z => P.quot (z, _)) (Subtype.ext (coe_tri_zero_vertex w x a))

theorem rowDegree_gauge (ρ : PathDegree M G) (l : M → G) (x : Index n) (a b : Fin 3) :
    P.rowDegree (ρ.gauge l) x a b =
      (l (P.vertexPoint (row x (turnover (rowClockwise x) a))))⁻¹ * P.rowDegree ρ x a b *
        l (P.vertexPoint (row x (turnover (rowClockwise x) b))) := by
  rw [← P.rowMap_vertex, ← P.rowMap_vertex]
  rfl

/-- **Near the holes of a component the first page is one piece.** -/
theorem pageStart_slot_eq {a b : Fin n}
    (h : ReshetikhinTuraev.Component.mk w a = ReshetikhinTuraev.Component.mk w b) {v : ℂ}
    (hv₀ : v ≠ 0) (hv : ‖v‖ ≤ 1 / 20) {p q : punctured n} (hp : (p : ℂ) = a.val + v)
    (hq : (q : ℂ) = b.val + v) : P.pageStart p = P.pageStart q := by
  refine P.quot_slot_eq h (v := ((1 / 20 / ‖v‖ : ℝ) : ℂ) * v) ?_ (coe_toPage_of_near a hv₀ hv hp)
    (coe_toPage_of_near b hv₀ hv hq)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv₀)]

/-- The classes of the corners of the row: the corners of the rim and two ends for a component. -/
def classVertex : Fin 6 ⊕ (ReshetikhinTuraev.Component w × Bool) → Vertex n :=
  Sum.elim (fun j => (Model.rimPair n j).1) fun z =>
    bif z.2 then .rightEnd z.1.out else .leftEnd z.1.out

theorem vertexPoint_classVertex_injective :
    Injective fun z => P.vertexPoint (classVertex (w := w) z) := by
  have hpt : ∀ z : Fin 6 ⊕ (ReshetikhinTuraev.Component w × Bool),
      (⟨rowPoint (classVertex z), rowPoint_mem_page _⟩ : page n) ∉ innerPage n := by
    rintro (j | ⟨c, b⟩) hin
    · exact (show ‖_‖ < _ from hin.1).ne (norm_rowPoint_rimPair j)
    · have h : (1 / 20 : ℝ) < ‖rowPoint (classVertex (w := w) (.inr (c, b))) - c.out.val‖ :=
        hin.2 c.out
      rw [show rowPoint (classVertex (w := w) (.inr (c, b))) = _ from rowPoint_end c.out b,
        add_sub_cancel_left, norm_endOffset] at h
      exact lt_irrefl _ h
  intro z z' e
  have h := Model.eqvGen_boundary P.quot_eq_iff Model.isFixedIsotopy_snd (hpt z) _ _ _ e
  rcases z with j | ⟨c, b⟩
  · have hv := rowPoint_injective
      (congrArg Subtype.val (eq_of_eqvGen_rim w (norm_rowPoint_rimPair j) h))
    rcases z' with j' | ⟨c', b'⟩
    · fin_cases j <;> fin_cases j' <;> simp [classVertex, Model.rimPair, Model.rimEdges] at hv ⊢
    · fin_cases j <;> cases b' <;> simp [classVertex, Model.rimPair, Model.rimEdges] at hv
  · obtain ⟨a, ha, hq⟩ := exists_of_eqvGen_slit w (norm_endOffset b) (rowPoint_end c.out b) h
    change rowPoint (classVertex z') = _ at hq
    rcases z' with j' | ⟨c', b'⟩
    · exact absurd (norm_rowPoint_rimPair j')
        (show ‖rowPoint (classVertex (w := w) (.inl j')) + 9‖ ≠ _ by
          rw [hq]; exact norm_slot_add_ne a (norm_endOffset b))
    · rw [show rowPoint (classVertex (w := w) (.inr (c', b'))) = _ from rowPoint_end c'.out b']
        at hq
      obtain ⟨rfl, hb⟩ := slot_add_inj (norm_endOffset b') (norm_endOffset b) hq
      rw [endOffset_injective hb]
      refine congrArg (fun c => Sum.inr (c, b)) ?_
      exact (Quotient.out_eq c).symm.trans (ha.symm.trans (Quotient.out_eq c'))

theorem vertexPoint_end (k : Fin n) (b : Bool) :
    P.vertexPoint (bif b then .rightEnd k else .leftEnd k) =
      P.vertexPoint (classVertex (.inr (ReshetikhinTuraev.Component.mk w k, b))) := by
  show _ = P.vertexPoint (bif b then _ else _)
  exact P.quot_slot_eq (Quotient.out_eq _).symm (norm_endOffset b) (rowPoint_end k b)
    (rowPoint_end _ b)

/-- **A gauge of the first row.** -/
theorem exists_rowGauge (ρ : PathDegree M G) (ht : P.legLabel ρ = t) (hd : P.holeLabel ρ = d) :
    ∃ m : M → G, P.IsRowLabelled (ρ.gauge m) t d := by
  set η := ρ.comap P.pageStart
  let B : punctured n := ⟨_, page_subset_punctured (Subtype.prop
    ((bookSchedule w).tri 0 (number n (.inr (.inr false))) (stdSimplex.vertex 0)))⟩
  have hB : (B : ℂ) = rowPoint (Vertex.bottom : Vertex n) := by
    show ((bookSchedule w).tri 0 _ _ : ℂ) = _
    rw [coe_tri_zero_vertex]
    simp [row, rowClockwise, turnover, Equiv.swap_apply_def]
  have hBim : (B : ℂ).im < 0 := by
    obtain ⟨c, e, hc⟩ := exists_im_straighten (n := n) (position (slotCentres n) .bottom)
    rw [hB, rowPoint, e]
    have : (position (slotCentres n) (.bottom : Vertex n)).im < 0 := by
      simp [position]; linarith [Model.one_lt_peak n]
    exact mul_neg_of_pos_of_neg (hc this.ne) this
  set β := η.deg (straightBelow B (basePt n) hBim (by simp [basePt]))
  set A : Fin n → G := fun k => η.deg (quarterPath k)
  set L : Fin n → G := fun k => P.rowDegree ρ (.inl (k, false)) 1 2
  have hA : ∀ k k', ReshetikhinTuraev.Component.mk w k = ReshetikhinTuraev.Component.mk w k' →
      A k = A k' := fun k k' h => by
    simp only [A, η, PathDegree.comap_deg]
    refine ρ.deg_eq_of_apply_eq _ _ fun s => P.pageStart_slot_eq h
      (v := (1 - (s : ℝ) : ℂ) * ((-1 / 20 : ℝ) * I) + (s : ℂ) * endOffset false) ?_ ?_ ?_ ?_
    · intro e
      have := congrArg Complex.im e
      simp [endOffset, slitDir] at this
      nlinarith [s.2.1, s.2.2]
    · refine (norm_add_le _ _).trans ?_
      simp only [norm_mul]
      rw [norm_endOffset, Complex.norm_I, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg s.2.1, Real.norm_of_nonneg (by linarith [s.2.2]),
        show ‖(-1 / 20 : ℝ)‖ = 1 / 20 by norm_num]
      linarith
    all_goals
      refine (straight_apply _ _ _ s).trans ?_
      show (1 - (s : ℝ) : ℂ) * (_ + _) + (s : ℂ) * (_ + _) = _
      ring
  have hL : ∀ k k', ReshetikhinTuraev.Component.mk w k = ReshetikhinTuraev.Component.mk w k' →
      L k = L k' := fun k k' h => ρ.deg_eq_of_apply_eq _ _ fun s => by
    obtain ⟨y, hy₀, hy, e⟩ := coe_rowPath_arc w k false s
    obtain ⟨y', hy₀', hy', e'⟩ := coe_rowPath_arc w k' false s
    refine P.quot_slot_eq h hy e ?_
    refine e'.trans ?_
    simp only [cond_false]
    rw [norm_mul, Model.norm_slitDir, one_mul, Complex.norm_def] at hy hy'
    have hsq := congrArg (· ^ 2) (hy.trans hy'.symm)
    simp only [Real.sq_sqrt (Complex.normSq_nonneg _)] at hsq
    simp [Complex.normSq_apply] at hsq
    rw [show y' = y by nlinarith]
  set e : Fin 6 → G := fun j => P.bindingDegree ρ (.inl j)
  let mD : G := (e 2)⁻¹ * β
  let mR : G := (e 3)⁻¹ * β
  let val : Fin 6 ⊕ (ReshetikhinTuraev.Component w × Bool) → G :=
    Sum.elim ![(e 0)⁻¹ * ((e 1)⁻¹ * mD), (e 1)⁻¹ * mD, mD, β, mR, (e 4)⁻¹ * mR] fun z =>
      bif z.2 then (L z.1.out)⁻¹ * (A z.1.out)⁻¹ else (A z.1.out)⁻¹
  let m : M → G := extend (fun z => P.vertexPoint (classVertex (w := w) z)) val 1
  have hm : ∀ z, m (P.vertexPoint (classVertex (w := w) z)) = val z := fun z =>
    P.vertexPoint_classVertex_injective.extend_apply val 1 z
  have hmrim : ∀ j : Fin 6, m (P.vertexPoint (Model.rimPair n j).1) =
      ![(e 0)⁻¹ * ((e 1)⁻¹ * mD), (e 1)⁻¹ * mD, mD, β, mR, (e 4)⁻¹ * mR] j := fun j =>
    hm (.inl j)
  have hmB : m (P.vertexPoint .bottom) = β := hmrim 3
  have hmend : ∀ k b, m (P.vertexPoint (bif b then .rightEnd k else .leftEnd k)) =
      bif b then (L k)⁻¹ * (A k)⁻¹ else (A k)⁻¹ := fun k b => by
    rw [P.vertexPoint_end, hm]
    show (bif b then _ else _) = _
    rw [hA _ k (Quotient.out_eq _), hL _ k (Quotient.out_eq _)]
  have hmL : ∀ k, m (P.vertexPoint (.leftEnd k)) = (A k)⁻¹ := fun k => hmend k false
  have hmR : ∀ k, m (P.vertexPoint (.rightEnd k)) = (L k)⁻¹ * (A k)⁻¹ := fun k => hmend k true
  refine ⟨m, fun k => ?_, fun k => ?_, fun k => ?_, fun j hj => ?_⟩
  · rw [P.rowDegree_gauge]
    simp only [row, rowClockwise, turnover, Bool.not_false, cond_true, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (show (0 : Fin 3) ≠ 1 by decide) (show (0 : Fin 3) ≠ 2 by decide),
      Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [hmB, hmL]
    have key : P.rowDegree ρ (.inl (k, false)) 0 1 = β * t k * A k := by
      rw [P.rowDegree_eq_comap, ← congrFun ht k]
      show _ = η.deg _ * η.deg (leg k) * η.deg (quarterPath k)
      rw [← η.deg_trans, ← η.deg_trans]
      refine η.deg_eq_of_starConvex (s := {z | z.im < 0})
        ((convex_halfSpace_im_lt 0).starConvex (x := -I) (by simp))
        (fun z hz => mem_punctured_of_im_ne (ne_of_lt hz)) _ _ ?_ ?_
        (im_rowPath_leg w k) fun s => ?_
      · refine Subtype.ext ?_
        rw [hB]
        exact (coe_tri_zero_vertex w _ 0).trans
          (by simp [row, rowClockwise, turnover, Equiv.swap_apply_def])
      · refine Subtype.ext ?_
        refine (coe_tri_zero_vertex w _ 1).trans ?_
        rw [show (row (.inl (k, false)) (turnover (rowClockwise (.inl (k, false))) 1) : Vertex n)
          = bif false then .rightEnd k else .leftEnd k by simp [row, rowClockwise, turnover],
          rowPoint_end]
        rfl
      · have hq : ∀ {a b : punctured n} (ha : (a : ℂ).im < 0) (hb : (b : ℂ).im < 0) (u : unitInterval),
            (straightBelow a b ha hb u : ℂ).im < 0 := fun ha hb u => straight_mem_of_im_neg ha hb u
        rw [Path.trans_apply]
        split_ifs
        · rw [Path.trans_apply]
          split_ifs
          · exact hq _ _ _
          · exact hq _ _ _
        · exact hq _ _ _
    rw [key]
    group
  · rw [bindingDegree_eq_rowDegree, P.rowDegree_gauge]
    show (m (P.vertexPoint (.leftEnd k)))⁻¹ * L k * m (P.vertexPoint (.rightEnd k)) = 1
    rw [hmL, hmR]
    group
  · rw [bindingDegree_eq_rowDegree, P.rowDegree_gauge]
    show (m (P.vertexPoint (.leftEnd k)))⁻¹ * P.rowDegree ρ (.inl (k, true)) 0 1 *
      m (P.vertexPoint (.rightEnd k)) = _
    rw [hmL, hmR, ← congrFun hd (ReshetikhinTuraev.Component.mk w k), P.holeLabel_mk]
    have hu₀ := (coe_tri_zero_vertex w (.inl (k, true)) 0).trans
      (show _ = (k.val : ℂ) + endOffset false from rowPoint_end k false)
    have hu₁ := (coe_tri_zero_vertex w (.inl (k, true)) 1).trans
      (show _ = (k.val : ℂ) + endOffset true from rowPoint_end k true)
    have hl₀ := (coe_tri_zero_vertex w (.inl (k, false)) 1).trans
      (show _ = (k.val : ℂ) + endOffset false from rowPoint_end k false)
    have hl₁ := (coe_tri_zero_vertex w (.inl (k, false)) 2).trans
      (show _ = (k.val : ℂ) + endOffset true from rowPoint_end k true)
    let u : Path (endPt k false) (endPt k true) :=
      (rowPath w (.inl (k, true)) 0 1).cast (Subtype.ext hu₀.symm) (Subtype.ext hu₁.symm)
    let l : Path (endPt k false) (endPt k true) :=
      (rowPath w (.inl (k, false)) 1 2).cast (Subtype.ext hl₀.symm) (Subtype.ext hl₁.symm)
    have key := deg_halves η k u l (fun s => ?_) fun s => ?_
    · have eu : η.deg u = P.rowDegree ρ (.inl (k, true)) 0 1 := by
        rw [P.rowDegree_eq_comap]; exact η.deg_eq_of_apply_eq _ _ fun _ => rfl
      have el : η.deg l = L k := by
        show _ = P.rowDegree ρ (.inl (k, false)) 1 2
        rw [P.rowDegree_eq_comap]; exact η.deg_eq_of_apply_eq _ _ fun _ => rfl
      rw [eu, el] at key
      calc _ = A k * (P.rowDegree ρ (.inl (k, true)) 0 1 * (L k)⁻¹) * (A k)⁻¹ := by group
        _ = _ := by rw [key]; simp only [circleDeg, A, η]; group
    · obtain ⟨y, hy, hn, e⟩ := coe_rowPath_arc w k true s
      exact e.symm ▸ upper_mem_rayless k hy hn
    · obtain ⟨y, hy, hn, e⟩ := coe_rowPath_arc w k false s
      exact e.symm ▸ lower_mem_rayless k hy hn
  · rw [bindingDegree_eq_rowDegree, P.rowDegree_gauge, ← bindingDegree_eq_rowDegree]
    fin_cases j
    · show (m (P.vertexPoint .leftUp))⁻¹ * e 0 * m (P.vertexPoint .top) = 1
      rw [show m (P.vertexPoint .leftUp) = _ from hmrim 1,
        show m (P.vertexPoint .top) = _ from hmrim 0]
      simp
    · show (m (P.vertexPoint .leftDown))⁻¹ * e 1 * m (P.vertexPoint .leftUp) = 1
      rw [show m (P.vertexPoint .leftDown) = _ from hmrim 2,
        show m (P.vertexPoint .leftUp) = _ from hmrim 1]
      simp [mul_assoc]
    · show (m (P.vertexPoint .bottom))⁻¹ * e 2 * m (P.vertexPoint .leftDown) = 1
      rw [hmB, show m (P.vertexPoint .leftDown) = _ from hmrim 2]
      simp [mD, mul_assoc]
    · show (m (P.vertexPoint .bottom))⁻¹ * e 3 *
        m (P.vertexPoint (row (.inr (.inl (Fin.last n, false))) 1)) = 1
      rw [show row (.inr (.inl (Fin.last n, false))) 1 = (Vertex.rightDown : Vertex n) by
        simp [row, gapRight], hmB, show m (P.vertexPoint .rightDown) = _ from hmrim 4]
      simp [mR, mul_assoc]
    · show (m (P.vertexPoint .rightDown))⁻¹ * e 4 * m (P.vertexPoint .rightUp) = 1
      rw [show m (P.vertexPoint .rightDown) = _ from hmrim 4,
        show m (P.vertexPoint .rightUp) = _ from hmrim 5]
      simp [mul_assoc]
    · exact absurd rfl hj

/-- **A gauge gives the first row the labels of the presentation.** -/
theorem exists_gauge_rowLabels (ht : wordRow d w (slotRow w t) = slotRow w t)
    (γ : ∀ z, Path x z) (hγ : γ x = Path.refl x) :
    ∃ l : M → G, P.IsRowLabelled ((mapDegree φ γ P.toMap).gauge l) t d := by
  obtain ⟨l, h₁, h₂⟩ := P.exists_gauge ht γ hγ
  obtain ⟨m, hm⟩ := P.exists_rowGauge _ h₁ h₂
  rw [PathDegree.gauge_gauge] at hm
  exact ⟨_, hm⟩

end Presentation

end OpenBook

end DefectTQFT.SurgeryHQFT

end
