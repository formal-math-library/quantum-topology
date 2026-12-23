/-
The diagram of a placement of the column of two fields with framings.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.FieldsColumn.Presented
import Canon.Lemmas.DefectTQFT.FRS.Sketch.DepthFraming

/-!
# Placements with framings

A placement of the column of two fields with smooth framings, which stand off one ray across each
ribbon and fit at the ends, is a diagram from the lines of `V` and `V'` to the two exits, and its
value is that of the placement framed by the depth.

## Main definitions

* `DefectTQFT.FRS.FieldsColumn.IsFramedPlacement`: a placement with framings.

## Main results

* `DefectTQFT.FRS.exists_framedPlacementDiagram`: its diagram and the value.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open MonObj ComonObj
open DefectTQFT.FrobeniusNetwork.Standard (up)
open DefectTQFT.FrobeniusNetwork (bareField)
open RibbonDiagramB (boundary isCentred_boundary rowEval)
open scoped ContDiff Topology

universe w v u

noncomputable section

namespace DefectTQFT.FRS

namespace FieldsColumn

/-- A placement with the framings `ν`, fit for a diagram. -/
structure IsFramedPlacement (P ν : FieldsRibbon → ℝ → ℝ × ℝ × ℝ)
    (Q Z : Option FieldsCoupon → ℝ → ℝ) (Ψ : Bool → ℝ → ℝ) : Prop
    extends IsFieldsPlacement P Q Z Ψ where
  smooth : ∀ r, ContDiff ℝ ∞ (P r) ∧ ContDiff ℝ ∞ (ν r)
  omit_ray : ∀ r, ∃ k : ℝ, ∀ s ∈ Icc (0 : ℝ) 1,
    (depthCoord (deriv (P r) s) (ν r s)).im = k * (depthCoord (deriv (P r) s) (ν r s)).re →
      0 < (depthCoord (deriv (P r) s) (ν r s)).re
  inside : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
    (P r s).1 ∈ Ioo (0 : ℝ) 1 ∧ (P r s).2.1 ∈ Ioo (0 : ℝ) 1
  box_inside : ∀ c, 0 < Q c 0 ∧ Q c 1 < 1
  turn_bottom : (P (true, .left) 0).2.2 = Ψ false (-7)
  late_inside : Ψ true 6 < 1
  leg : ∀ c top, ∀ b ∈ legs c top, (P b.1 (level b.2)).1 = 1 / 2 ∧
    (deriv (P b.1) (level b.2)).1 = 0 ∧
      (P b.1 (level b.2)).2.1 ∈ Ioo (Q c 0) (Q c 1) ∧ 0 < (ν b.1 (level b.2)).1
  free : ∀ p ∈ freeEnds, ∀ᶠ s in 𝓝[Icc 0 1] (level p.2 : ℝ),
    (P p.1 s).1 = 1 / 2 ∧ (P p.1 s).2.1 = middle p.1.1 ∧ ν p.1 s = (1, 0, 0)

namespace IsFramedPlacement

variable {P ν : FieldsRibbon → ℝ → ℝ × ℝ × ℝ} {Q Z : Option FieldsCoupon → ℝ → ℝ}
  {Ψ : Bool → ℝ → ℝ} (hP : IsFramedPlacement P ν Q Z Ψ)
include hP

/-- A velocity is not along the depth. -/
theorem sq_pos (r : FieldsRibbon) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < (deriv (P r) s).2.1 ^ 2 + (deriv (P r) s).2.2 ^ 2 := by
  rcases (hP.steep r hs).1 with h | h
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_iff.2 h)
  · exact add_pos_of_pos_of_nonneg (sq_pos_iff.2 (left_ne_zero_of_mul h.ne')) (sq_nonneg _)

/-- A framing is not along the ribbon. -/
theorem independent (r : FieldsRibbon) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (P r) s, ν r s] := by
  have hne : depthCoord (deriv (P r) s) (ν r s) ≠ 0 := fun h0 => by
    obtain ⟨k, hk⟩ := hP.omit_ray r
    have := hk s hs (by simp [h0])
    simp [h0] at this
  refine LinearIndependent.pair_iff.2 fun a b e => ?_
  have hb : b = 0 := by
    by_contra hb
    refine hne ?_
    have hν : ν r s = (-a / b) • deriv (P r) s := by
      rw [eq_comm, ← sub_eq_zero]
      refine smul_right_injective _ hb ?_
      show b • (_ - _) = b • (0 : ℝ × ℝ × ℝ)
      rw [smul_zero, smul_sub, smul_smul, mul_div_cancel₀ _ hb, neg_smul, ← neg_add', e, neg_zero]
    refine Complex.ext ?_ ?_
    · simp only [re_depthCoord, hν, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.zero_re]
      ring
    · simp only [im_depthCoord, hν, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.zero_im]
      ring
  subst hb
  rw [zero_smul, add_zero] at e
  refine ⟨(smul_eq_zero.1 e).resolve_right fun h0 => ?_, rfl⟩
  simpa [h0] using hP.sq_pos r hs

/-- Framed by the depth it is a placement with framings too. -/
theorem depth : IsFramedPlacement P (fun _ _ => (1, 0, 0)) Q Z Ψ :=
  { hP with
    smooth := fun r => ⟨(hP.smooth r).1, contDiff_const⟩
    omit_ray := fun r => ⟨0, fun s hs _ => by
      simpa [re_depthCoord] using hP.sq_pos r hs⟩
    leg := fun c top b hb => ⟨(hP.leg c top b hb).1, (hP.leg c top b hb).2.1,
      (hP.leg c top b hb).2.2.1, zero_lt_one⟩
    free := fun p hp => (hP.free p hp).mono fun s h => ⟨h.1, h.2.1, rfl⟩ }

/-- The level at a base: that of the clock of its coupon. -/
theorem level_leg {c : Option FieldsCoupon} {top : Bool} {b : FieldsRibbon × Bool}
    (hb : b ∈ legs c top) : (P b.1 (level b.2)).2.2 = Z c (level top) := by
  obtain ⟨hy, -, -⟩ := legs_spec centredFeet c top b hb
  have hl : (level b.2 : ℝ) ∈ Icc (0 : ℝ) 1 := by cases b.2 <;> simp [level]
  have hbox : Z c (level top) = Ψ (boxClock c) (base centredFeet c top) := by
    rw [hP.box_eq c _ (by cases top <;> simp [level])]
    congr 1
    cases top <;> simp [base, level]
  by_cases hu : b.1 = (true, .left)
  · obtain ⟨r, e⟩ := b
    cases hu
    rcases c with _ | ⟨b', k⟩
    · cases top <;> simp [legs] at hb
      subst hb
      rw [hbox]
      exact hP.turn_bottom
    · cases k <;> cases top <;> simp [legs, CapCoupon.below, CapCoupon.above] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [hbox]
      show (P (true, .left) 1).2.2 = _
      rw [(hP.turn_above 1 ⟨zero_le_one, le_rfl⟩).2.2.2 rfl]
      rfl
  rw [hP.height_eq _ hu _ hl, hy, hbox]
  rcases c with _ | ⟨b', k⟩
  · exact hP.clock_eq _ (by cases top <;> norm_num [base, rect])
  · cases k
    case pair | field | fan =>
      exact hP.clock_eq _ (by cases top <;> norm_num [base, rect, CapCoupon.rect])
    all_goals
      cases top <;> simp [legs, CapCoupon.below, CapCoupon.above] at hb <;>
        (rcases hb with rfl | rfl <;> rfl)

/-- A leg leaves its base from the side of the coupon. -/
theorem velocity_leg {c : Option FieldsCoupon} {top : Bool} {b : FieldsRibbon × Bool}
    (hb : b ∈ legs c top) :
    0 < outward top * (-outward b.2 * (deriv (P b.1) (level b.2)).2.2) := by
  obtain ⟨-, -, hv⟩ := legs_spec centredFeet c top b hb
  have hl : (level b.2 : ℝ) ∈ Icc (0 : ℝ) 1 := by cases b.2 <;> simp [level]
  have hm : 0 < (deriv (P b.1) (level b.2)).2.2 * deriv (height b.1) (level b.2) := by
    rw [deriv_height]
    by_cases hu : b.1 = (true, .left)
    · rw [if_pos hu, hu]
      cases b.2
      · exact mul_pos_of_neg_of_neg ((hP.turn_velocity _ (by simp [level])).2.1 (by norm_num
          [level])) (by norm_num [level])
      · exact mul_pos ((hP.turn_velocity _ (by simp [level])).2.2 (by norm_num [level]))
          (by norm_num [level])
    · rw [if_neg hu]
      exact mul_pos (hP.rising _ hu _ hl) (sub_pos.2 (span_lt b.1))
  nlinarith [mul_pos hm hv, sq_nonneg (deriv (height b.1) (level b.2))]

/-- The legs of a base stand from left to right. -/
theorem place_sorted (c : Option FieldsCoupon) (top : Bool) :
    (legs c top).Pairwise fun b b' =>
      (P b.1 (level b.2)).2.1 < (P b'.1 (level b'.2)).2.1 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rcases c with _ | ⟨b, k⟩
  · cases top <;> simp [legs]
  obtain ⟨t1, t2, -⟩ := hP.top_order b
  cases k <;> cases top <;>
    simp only [legs, CapCoupon.below, CapCoupon.above, List.map_cons, List.map_nil,
      List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true, level, Bool.false_eq_true,
      if_true, if_false]
  · exact ((hP.of_middle b 0 h0).1).trans (hP.of_middle b 0 h0).2.2.2.2.2
  · exact ⟨⟨t1, t1.trans t2⟩, t2⟩
  · obtain ⟨-, -, a3, a4, a5, -⟩ := hP.of_middle b 0 h0
    exact ⟨⟨a3.trans_le a4.ge, a3.trans a5⟩, a4.trans_lt a5⟩
  · exact hP.out_fan b 1 h1 1 h1 (by cases b <;>
      norm_num [height, span, FieldsRibbon.levels, CapRibbon.levels])
  · exact hP.fan_pair b 1 h1 1 h1 (by cases b <;>
      norm_num [height, span, FieldsRibbon.levels, CapRibbon.levels])

/-- Above the bottom and below the top by either clock. -/
theorem clock_inside {a : Bool} {y : ℝ} (h0 : -11 < y) (h1 : y < 7) (ha : a = true → y ≤ 6) :
    Ψ a y ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨f1, -, f3, -⟩ := hP.free_ends
  have e0 : Ψ false (-11) = 0 := by
    have := hP.height_eq (false, .right) (by simp) 0 ⟨le_rfl, zero_le_one⟩
    rw [f1] at this
    simpa [height, span, clock] using this.symm
  have e1 : Ψ false 7 = 1 := by
    have := hP.height_eq (false, .exit) (by simp) 1 ⟨zero_le_one, le_rfl⟩
    rw [f3] at this
    norm_num [height, span, clock] at this
    exact this.symm
  refine ⟨e0 ▸ hP.clock_lt h0 (Or.inr (by norm_num)), ?_⟩
  cases a
  · exact e1 ▸ hP.mono false h1
  · exact ((hP.mono true).monotone (ha rfl)).trans_lt hP.late_inside

/-- Off the free bases a ribbon is inside the cube. -/
theorem mem_openCube (r : FieldsRibbon) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hf : ∀ e, (r, e) ∈ freeEnds → s ≠ level e) : P r s ∈ openCube := by
  refine ⟨hP.inside r s hs, ?_⟩
  by_cases hu : r = (true, .left)
  · subst hu
    obtain ⟨t1, t2, -⟩ := hP.turn_above s hs
    exact ⟨(hP.clock_inside (a := false) (y := -8) (by norm_num) (by norm_num)
      (by simp)).1.trans t1,
      t2.trans_lt (hP.clock_inside (a := false) (y := 3) (by norm_num) (by norm_num) (by simp)).2⟩
  rw [hP.height_eq r hu s hs]
  obtain ⟨h0, h1⟩ := height_mem r hs hf
  refine hP.clock_inside h0 h1 fun hc => (height_mem_span hu hs).2.trans ?_
  obtain ⟨b, c⟩ := r
  cases c <;> simp [clock] at hc <;> cases b <;>
    norm_num [span, FieldsRibbon.levels, CapRibbon.levels]

/-- A rectangle is inside the cube. -/
theorem box_mem_openCube (c : Option FieldsCoupon) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    placedSquare Q Z c q ∈ openCube := by
  obtain ⟨b0, b1⟩ := hP.box_inside c
  have hm := (hP.isUprightBox c).strictMonoOn.1.monotoneOn
  refine ⟨⟨⟨by norm_num [placedSquare], by norm_num [placedSquare]⟩,
    b0.trans_le (hm (left_mem_Icc.2 zero_le_one) hq.1 hq.1.1),
    (hm hq.1 (right_mem_Icc.2 zero_le_one) hq.1.2).trans_lt b1⟩, ?_⟩
  show Z c q.2 ∈ Ioo (0 : ℝ) 1
  rw [hP.box_eq c _ hq.2]
  obtain ⟨hy, hy'⟩ := IsFieldsPlacement.boxHeight_mem c hq.2
  obtain ⟨-, -, -, h4, -, h6⟩ := rect_bounds centredFeet c
  refine hP.clock_inside (h4.trans_le hy) (hy'.trans_lt h6) fun hc => hy'.trans ?_
  rcases c with _ | ⟨b, k⟩
  · simp [boxClock] at hc
  · cases k <;> simp [boxClock] at hc
    norm_num [rect, CapCoupon.rect]

end IsFramedPlacement

end FieldsColumn

open FieldsColumn

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (A : C)
  [FrobeniusObj A] {U V U' V' : C} (f : (U ⊗ A) ⊗ V ⟶ A) (g : (U' ⊗ A) ⊗ V' ⟶ A)

/-- A placement with framings is a diagram. -/
theorem exists_placedDiagram (h : (U'ᘁ : C) ⟶ U) {P ν : FieldsRibbon → ℝ → ℝ × ℝ × ℝ}
    {Q Z : Option FieldsCoupon → ℝ → ℝ} {Ψ : Bool → ℝ → ℝ}
    (hP : IsFramedPlacement P ν Q Z Ψ) :
    ∃ d : Diagram (boundary (up V ⊗ up V')) (boundary (up A ⊗ up A)),
      d.shape = ⟨fieldsColumnGraph, fieldsColumnColouring A h f g, fun r => P (ribbonAt r),
        fun r => ν (ribbonAt r), fun c => placedSquare Q Z (couponAt c)⟩ := by
  have hκ : ∀ c q, HasFDerivAt (placedSquare Q Z c)
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod ((deriv (Q c) q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (deriv (Z c) q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ))) q := fun c q =>
    (hasFDerivAt_const _ _).prodMk
      ((((hP.box_smooth c).1.differentiable (by simp) q.1).hasDerivAt.comp_hasFDerivAt q
          hasFDerivAt_fst).prodMk
        (((hP.box_smooth c).2.differentiable (by simp) q.2).hasDerivAt.comp_hasFDerivAt q
          hasFDerivAt_snd))
  have hκ' : ∀ c q v, fderiv ℝ (placedSquare Q Z c) q v =
      (0, deriv (Q c) q.1 * v.1, deriv (Z c) q.2 * v.2) := fun c q v => by
    rw [(hκ c q).fderiv]
    rfl
  have hpts : ∀ (X Y : C), (boundary (up X ⊗ up Y)).pts =
      {((1 / 2, middle false), (1, 0), X, true), ((1 / 2, middle true), (1, 0), Y, true)} :=
    fun X Y => IsLaned.boundary_pair X Y
  have hend : ∀ p ∈ freeEnds, ∀ T : ℝ, (P p.1 (level p.2)).2.2 = T →
      P p.1 (level p.2) = (1 / 2, middle p.1.1, T) := fun p hp T hT => by
    have := (hP.free p hp).self_of_nhdsWithin (by cases p.2 <;> simp [level])
    exact Prod.ext this.1 (Prod.ext this.2.1 hT)
  obtain ⟨f1, f2, f3, f4⟩ := hP.free_ends
  refine ⟨{
    graph := fieldsColumnGraph
    colouring := fieldsColumnColouring A h f g
    strand := fun r => P (ribbonAt r)
    framing := fun r => ν (ribbonAt r)
    plaque := fun c => placedSquare Q Z (couponAt c)
    boundary_covered := fun top a ha => ?_
    plaque_upward := fun c q hq => ?_
    strand_contDiff := fun r => (hP.smooth _).1
    framing_contDiff := fun r => (hP.smooth _).2
    plaque_contDiff := fun c => contDiff_const.prodMk
      (((hP.box_smooth _).1.comp contDiff_fst).prodMk ((hP.box_smooth _).2.comp contDiff_snd))
    framing_independent := fun r s hs => hP.independent _ hs
    plaque_immersion := fun c q hq => ?_
    annular_periodic := fun r hr => by simp [fieldsColumnGraph] at hr
    strand_injective := fun r r' s s' hs hs' e => ?_
    plaque_injective := fun c c' q q' hq hq' e => ?_
    strand_plaque := fun r c s q hs hq e => ?_
    legs_attached := fun c top => ?_
    strand_mem_openCube := fun r s hs hf => hP.mem_openCube _ hs fun e he =>
      hf e ((isFree_fieldsColumn (r, e)).2 (by simpa using he))
    plaque_mem_openCube := fun c q hq => hP.box_mem_openCube _ hq
    free_end := fun b hb => ?_ }, rfl⟩
  · cases top
    all_goals
      simp only [Bool.false_eq_true, if_false, if_true, hpts, mem_insert_iff,
        mem_singleton_iff] at ha
      rcases ha with rfl | rfl
    · exact ⟨((1 : Fin 16), false), (isFree_fieldsColumn _).2 (by decide), by
        simpa [ribbonAt, level, middle] using f1⟩
    · exact ⟨((9 : Fin 16), false), (isFree_fieldsColumn _).2 (by decide), by
        simpa [ribbonAt, level, middle] using f2⟩
    · exact ⟨((6 : Fin 16), true), (isFree_fieldsColumn _).2 (by decide), by
        simpa [ribbonAt, level, middle] using f3⟩
    · exact ⟨((14 : Fin 16), true), (isFree_fieldsColumn _).2 (by decide), by
        simpa [ribbonAt, level, middle] using f4⟩
  · erw [hκ']
    simpa using (hP.box_rising _ q.2 hq.2).2
  · intro v w e
    erw [hκ', hκ'] at e
    simp only [Prod.mk.injEq, true_and] at e
    exact Prod.ext (mul_left_cancel₀ (hP.box_rising _ q.1 hq.1).1.ne' e.1)
      (mul_left_cancel₀ (hP.box_rising _ q.2 hq.2).2.ne' e.2)
  · by_contra hn
    rw [not_and_or, not_or] at hn
    have hne : (ribbonAt r, s) ≠ (ribbonAt r', s') := fun e' => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj e'
      rcases hn with h1 | h1
      exacts [h1 (ribbonAt.injective e1), h1.1 e2]
    rcases (hP.apart_ribbons (hP.smooth _).1 _ _ hs hs' hne).1 with h1 | h1 | h1
    · exact h1.elim (fun h1 => h1.1.ne (by rw [show P _ s = _ from e]))
        fun h1 => h1.1.ne' (by rw [show P _ s = _ from e])
    · exact h1 (by rw [show P _ s = _ from e])
    · exact h1 (by rw [show P _ s = _ from e])
  · obtain rfl : c = c' := by
      by_contra hn
      rcases (hP.apart_boxes (fun e' => hn (couponAt.injective e')) hq hq').1 with h1 | h1 | h1
      · exact h1.elim (fun h1 => h1.1.ne (congrArg (fun p => p.2.1) e))
          fun h1 => h1.1.ne' (congrArg (fun p => p.2.1) e)
      · exact h1 rfl
      · exact h1 (congrArg (fun p => p.2.2) e)
    simp only [placedSquare, Prod.mk.injEq, true_and] at e
    obtain ⟨hQ, hZ⟩ := (hP.isUprightBox (couponAt c)).strictMonoOn
    exact ⟨rfl, Prod.ext (hQ.injOn hq.1 hq'.1 e.1) (hZ.injOn hq.2 hq'.2 e.2)⟩
  · rcases hP.apart_ribbon_box (ribbonAt r) (couponAt c) hs hq with
      ⟨e', top, hm, h1, h2⟩ | ⟨hd, -, -⟩
    · exact ⟨e', top, List.mem_map.2 ⟨(ribbonAt r, e'), hm,
        Prod.ext (ribbonAt.symm_apply_apply r) rfl⟩, h1, h2⟩
    exfalso
    rcases hd with h1 | h1 | h1
    · exact h1.elim (fun h1 => h1.1.ne (congrArg (fun p => p.2.1) e))
        fun h1 => h1.1.ne' (congrArg (fun p => p.2.1) e)
    · exact h1 (congrArg (fun p => p.1) e)
    · exact h1 (congrArg (fun p => p.2.2) e)
  · obtain ⟨hQ, -⟩ := (hP.isUprightBox (couponAt c)).strictMonoOn
    have hx : ∀ b ∈ legs (couponAt c) top,
        ∃ x ∈ Ioo (0 : ℝ) 1, Q (couponAt c) x = (P b.1 (level b.2)).2.1 := fun b hb =>
      intermediate_value_Ioo zero_le_one (hP.box_smooth _).1.continuous.continuousOn
        (hP.leg _ top b hb).2.2.1
    set x : FieldsRibbon × Bool → ℝ := fun b =>
      if hb : b ∈ legs (couponAt c) top then (hx b hb).choose else 0 with hxdef
    have hx' : ∀ b ∈ legs (couponAt c) top, x b ∈ Ioo (0 : ℝ) 1 ∧
        Q (couponAt c) (x b) = (P b.1 (level b.2)).2.1 := fun b hb => by
      simpa [hxdef, hb] using (hx b hb).choose_spec
    refine ⟨(legs (couponAt c) top).map x, List.Pairwise.sortedLT ?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      refine (hP.place_sorted _ top).imp_of_mem fun {b b'} hb hb' hlt => ?_
      exact (hQ.lt_iff_lt (Ioo_subset_Icc_self (hx' b hb).1)
        (Ioo_subset_Icc_self (hx' b' hb').1)).1 (by rwa [(hx' b hb).2, (hx' b' hb').2])
    · intro y hy
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
      exact (hx' b hb).1
    · show List.Forall₂ _ ((legs (couponAt c) top).map _) _
      refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
        (List.forall₂_same.2 fun b hb => ?_))
      obtain ⟨h1, h2, -, h4⟩ := hP.leg _ top b hb
      have hq := Ioo_subset_Icc_self (hx' b hb).1
      have hl : (level top : ℝ) ∈ Icc (0 : ℝ) 1 := by cases top <;> simp [level]
      have hQ' := (hP.box_rising (couponAt c) _ hq).1
      have hZ' := (hP.box_rising (couponAt c) _ hl).2
      simp only [Equiv.apply_symm_apply]
      refine ⟨Prod.ext h1 (Prod.ext (hx' b hb).2.symm (hP.level_leg hb)),
        ⟨-outward b.2 * (deriv (P b.1) (level b.2)).2.1 / deriv (Q (couponAt c)) (x b),
          outward top * (-outward b.2 * (deriv (P b.1) (level b.2)).2.2) /
            deriv (Z (couponAt c)) (level top), div_pos (hP.velocity_leg hb) hZ', ?_⟩, ?_⟩
      · have ho : (outward top : ℝ) * outward top = 1 := by cases top <;> simp [outward]
        rw [hκ', hκ']
        refine Prod.ext (by simp [h2]) (Prod.ext ?_ ?_)
        · simp only [Prod.smul_snd, Prod.smul_fst, Prod.snd_add, Prod.fst_add, smul_eq_mul,
            mul_zero, add_zero]
          field_simp [hQ'.ne']
        · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, mul_zero, zero_add]
          field_simp [hZ'.ne']
          linear_combination (outward b.2 * (deriv (P b.1) (level b.2)).2.2) * ho
      · rw [hκ', hκ']
        simp only [det3, mul_zero]
        nlinarith [mul_pos (mul_pos hQ' hZ') h4]
  · obtain ⟨r, e⟩ := b
    have hm := (isFree_fieldsColumn (r, e)).1 hb
    obtain ⟨k, rfl⟩ := ribbonAt.symm.surjective r
    rw [Equiv.apply_symm_apply] at hm
    have key : ∀ top (X : C),
        ((1 / 2, middle k.1), (1, 0), X, true) ∈
          (if top then boundary (up A ⊗ up A) else boundary (up V ⊗ up V')).pts →
        fieldsColour A U V U' V' k = X → (k, e) ∈ freeEnds →
        fieldsColumnGraph.upward (ribbonAt.symm k, e) top = true →
        (P k (level e)).2.2 = level top →
        ∃ top, ∃ a ∈ (if top then boundary (up A ⊗ up A) else boundary (up V ⊗ up V')).pts,
          (fieldsColumnColouring A h f g).ribbon (ribbonAt.symm k) = a.2.2.1 ∧
            a.2.2.2 = fieldsColumnGraph.upward (ribbonAt.symm k, e) top ∧
            IsVerticalEnd (P (ribbonAt (ribbonAt.symm k))) (ν (ribbonAt (ribbonAt.symm k))) e top
              a.1 a.2.1 := fun top X ha hX hk hu hl => by
      refine ⟨top, _, ha, by simp [fieldsColumnColouring, hX], hu.symm, ?_⟩
      rw [Equiv.apply_symm_apply]
      have h0 := (hP.free _ hk).self_of_nhdsWithin (by cases e <;> simp [level])
      exact ⟨hend (k, e) hk _ hl, h0.2.2,
        (hP.free _ hk).mono fun s hs => ⟨hs.1, hs.2.1, hs.2.2.trans h0.2.2.symm⟩⟩
    simp only [freeEnds, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact key false V (by simp [hpts]) rfl (by decide) rfl (by simp [level, f1])
    · exact key false V' (by simp [hpts]) rfl (by decide) rfl (by simp [level, f2])
    · exact key true A (by simp [hpts]) rfl (by decide) rfl (by simp [level, f3])
    · exact key true A (by simp [hpts]) rfl (by decide) rfl (by simp [level, f4])

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ) {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C]

/-- **The diagram of a placement with framings and its value.** -/
theorem exists_framedPlacementDiagram [ExactPairing U U'] {h : (U'ᘁ : C) ⟶ U} {s : k}
    (hη : (TensorCat.twistedPairing θ U').coevaluation' ≫ h ▷ U' = s • η_ U U')
    (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A)
    (hf : f ▷ A ≫ μ[A] = ((BimoduleStructure.self A).induce false true U V).actRight ≫ f)
    (hg : g ▷ A ≫ μ[A] = ((BimoduleStructure.self A).induce false true U' V').actRight ≫ g)
    {P ν : FieldsRibbon → ℝ → ℝ × ℝ × ℝ} {Q Z : Option FieldsCoupon → ℝ → ℝ}
    {Ψ : Bool → ℝ → ℝ} (hP : IsFramedPlacement P ν Q Z Ψ) :
    ∃ d : Diagram (boundary (up V ⊗ up V')) (boundary (up A ⊗ up A)),
      d.shape = ⟨fieldsColumnGraph, fieldsColumnColouring A h f g, fun r => P (ribbonAt r),
        fun r => ν (ribbonAt r), fun c => placedSquare Q Z (couponAt c)⟩ ∧
      d.presentedVal hθ (isCentred_boundary _) (isCentred_boundary _) =
        s • ((rowEval (up V ⊗ up V')).hom ≫ fieldArch A (bareField A f) (bareField A g) ≫
          (rowEval (up A ⊗ up A)).inv) := by
  obtain ⟨d, hd⟩ := exists_placedDiagram A f g h hP
  obtain ⟨d', hd'⟩ := exists_placedDiagram A f g h hP.depth
  refine ⟨d, hd, Eq.trans ?_ (presentedVal_fieldsPlacement A f g hθ hη hμΔ hf hg
    hP.toIsFieldsPlacement d' hd')⟩
  rw [← Diagram.ofShape_eq d _ hd]
  refine presentedVal_eq_of_depthFramed hθ _ _ hd' (fun _ => rfl) (fun c q hq v => ?_)
    fun r => hP.omit_ray _
  show (fderiv ℝ (placedSquare Q Z (couponAt c)) q v).1 = 0
  have h1 := (hasFDerivAt_const ((1 : ℝ) / 2) q).prodMk
    ((((hP.box_smooth (couponAt c)).1.comp contDiff_fst).prodMk
      ((hP.box_smooth (couponAt c)).2.comp contDiff_snd)).differentiable (by simp) q).hasFDerivAt
  erw [h1.fderiv]
  rfl

end DefectTQFT.FRS

end
