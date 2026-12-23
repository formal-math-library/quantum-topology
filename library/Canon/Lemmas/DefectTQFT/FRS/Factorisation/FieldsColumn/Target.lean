/-
The diagram of the column of two fields.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.FieldsColumn.Models
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingSketch.Cuts
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Standard.Expressions

/-!
# The diagram of two fields over their valley

The curves of the column of two fields are one diagram from two lines, at given feet, to the two
exits over the quarters, with a fixed graph of sixteen ribbons and eleven coupons.

## Main definitions

* `DefectTQFT.FRS.fieldsColumnGraph`, `DefectTQFT.FRS.fieldsColumnColouring`: the graph.
* `DefectTQFT.FRS.fieldsColumn`: the diagram.

## Main results

* `DefectTQFT.FRS.FieldsColumn.still`: at every end the ribbons stand vertically.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open DefectTQFT.FrobeniusNetwork.Standard (up)
open scoped ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

namespace FieldsColumn

/-- The ribbons by numbers. -/
def ribbonAt : Fin 16 ≃ FieldsRibbon where
  toFun := ![(false, .left), (false, .right), (false, .pairLeft), (false, .pairRight),
    (false, .out), (false, .fanLeft), (false, .exit), (false, .fanRight),
    (true, .left), (true, .right), (true, .pairLeft), (true, .pairRight),
    (true, .out), (true, .fanLeft), (true, .exit), (true, .fanRight)]
  invFun
    | (false, .left) => 0
    | (false, .right) => 1
    | (false, .pairLeft) => 2
    | (false, .pairRight) => 3
    | (false, .out) => 4
    | (false, .fanLeft) => 5
    | (false, .exit) => 6
    | (false, .fanRight) => 7
    | (true, .left) => 8
    | (true, .right) => 9
    | (true, .pairLeft) => 10
    | (true, .pairRight) => 11
    | (true, .out) => 12
    | (true, .fanLeft) => 13
    | (true, .exit) => 14
    | (true, .fanRight) => 15
  left_inv := by decide
  right_inv := by
    rintro ⟨b, r⟩
    cases b <;> cases r <;> rfl

/-- The coupons by numbers; the last one is that of the valley. -/
def couponAt : Fin 11 ≃ Option FieldsCoupon where
  toFun := ![some (false, .pair), some (false, .field), some (false, .fan),
    some (false, .edgeLeft), some (false, .edgeRight), some (true, .pair), some (true, .field),
    some (true, .fan), some (true, .edgeLeft), some (true, .edgeRight), none]
  invFun
    | some (false, .pair) => 0
    | some (false, .field) => 1
    | some (false, .fan) => 2
    | some (false, .edgeLeft) => 3
    | some (false, .edgeRight) => 4
    | some (true, .pair) => 5
    | some (true, .field) => 6
    | some (true, .fan) => 7
    | some (true, .edgeLeft) => 8
    | some (true, .edgeRight) => 9
    | none => 10
  left_inv := by decide
  right_inv := by
    rintro (_ | ⟨b, r⟩)
    · rfl
    · cases b <;> cases r <;> rfl

/-- The bases which are not attached. -/
def freeEnds : List (FieldsRibbon × Bool) :=
  [((false, .right), false), ((true, .right), false), ((false, .exit), true),
    ((true, .exit), true)]

end FieldsColumn

open FieldsColumn (ribbonAt couponAt)

/-- The legs of the column, by numbers. -/
def fieldsColumnLegs (c : Fin 11) (top : Bool) : List (Fin 16 × Bool) :=
  (FieldsColumn.legs (couponAt c) top).map fun p => (ribbonAt.symm p.1, p.2)

/-- The graph of the column of two fields. -/
def fieldsColumnGraph : RibbonGraphB where
  ribbons := 16
  coupons := 11
  dir _ := true
  annular _ := false
  legs := fieldsColumnLegs
  legs_nodup := by decide
  legs_disjoint c top c' top' h b hb hb' := by
    have key : ∀ c top c' top', (c, top) ≠ (c', top') →
        ∀ b ∈ fieldsColumnLegs c top, b ∉ fieldsColumnLegs c' top' := by decide
    exact key c top c' top' h b hb hb'
  annular_not_leg _ _ _ _ h := by simp at h

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (A : C)
  [FrobeniusObj A] {U V U' V' : C}

/-- The colours of the column of two fields. -/
def fieldsColumnColouring (h : (U'ᘁ : C) ⟶ U) (f : (U ⊗ A) ⊗ V ⟶ A) (g : (U' ⊗ A) ⊗ V' ⟶ A) :
    fieldsColumnGraph.Colouring C where
  ribbon r := fieldsColour A U V U' V' (ribbonAt r)
  coupon := fun ⟨c, hc⟩ => match c, hc with
    | 0, _ => FrobeniusNetwork.copairing A
    | 1, _ => (α_ U A V).inv ≫ f
    | 2, _ => FrobeniusNetwork.fan A 2
    | 3, _ => FrobeniusNetwork.pairing A
    | 4, _ => FrobeniusNetwork.pairing A
    | 5, _ => FrobeniusNetwork.copairing A
    | 6, _ => (α_ U' A V').inv ≫ g
    | 7, _ => FrobeniusNetwork.fan A 2
    | 8, _ => FrobeniusNetwork.pairing A
    | 9, _ => FrobeniusNetwork.pairing A
    | 10, _ => h

omit A [FrobeniusObj A] in
/-- The free bases of the column. -/
theorem isFree_fieldsColumn (b : Fin 16 × Bool) :
    fieldsColumnGraph.IsFree b ↔ (ribbonAt b.1, b.2) ∈ FieldsColumn.freeEnds := by
  have key : ∀ b : Fin 16 × Bool, (∀ c top, b ∉ fieldsColumnLegs c top) ↔
      (ribbonAt b.1, b.2) ∈ FieldsColumn.freeEnds := by decide
  exact (and_iff_right rfl).trans (key b)

namespace FieldsColumn

/-- Off the moves of a cap and of the crossing below it. -/
theorem height_end (r : FieldsRibbon) (e : Bool) :
    (height r (level e) < -2 ∨ -1 < height r (level e)) ∧
      (height r (level e) < 2 ∨ 5 / 2 < height r (level e)) := by
  obtain ⟨b, r⟩ := r
  cases b <;> cases r <;> cases e <;>
    norm_num [height, span, quadHeight, FieldsRibbon.levels, CapRibbon.levels, level]

/-- **At both ends every ribbon stands vertically in the plane of the centres.** -/
theorem still (F : Feet) (r : FieldsRibbon) (e : Bool) :
    ∀ᶠ s in 𝓝 (level e : ℝ),
      r.depth (height r s) = 1 / 2 ∧ pos F r s = pos F r (level e) := by
  obtain ⟨g1, g2⟩ := height_end r e
  set y := height r (level e) with hy
  have hc : Tendsto (height r) (𝓝 (level e)) (𝓝 y) :=
    (contDiff_height r).continuous.tendsto _
  have h1 := hc.eventually (r.2.eventually_still g2)
  have h2 := hc.eventually (eventually_smoothStep_eq (show (-2 : ℝ) < -1 by norm_num) g1)
  have h3 : ∀ᶠ s in 𝓝 (level e : ℝ), turn F r s = turn F r (level e) := by
    by_cases hr : r = (true, .left)
    · subst hr
      have hm : Tendsto (fun s : ℝ => 5 / 4 * s) (𝓝 (level e)) (𝓝 (5 / 4 * level e)) :=
        (continuous_const.mul continuous_id).tendsto _
      filter_upwards [hm.eventually (eventually_smoothStep_eq
        (show (1 / 12 : ℝ) < 7 / 12 by norm_num)
        (a := 5 / 4 * level e) (by cases e <;> norm_num [level]))] with s hs
      simp only [turn, hs.1]
    · exact Eventually.of_forall fun s => by rw [turn_of_ne F hr, turn_of_ne F hr]
  filter_upwards [h1, h2, h3] with s h1 h2 h3
  refine ⟨?_, ?_⟩
  · obtain ⟨b, r⟩ := r
    cases b <;> cases r <;> first
      | exact h1.2
      | simp [FieldsRibbon.depth, h2.2]
  · simp only [pos, FieldsRibbon.place, h3, h2.1, h1.1, hy]

/-- The velocity at an end. -/
theorem deriv_point_end (F : Feet) (r : FieldsRibbon) (e : Bool) :
    deriv (point F r) (level e) = (0, 0, deriv (height r) (level e) / 18) := by
  have h : point F r =ᶠ[𝓝 (level e)] fun s =>
      ((1 / 2 : ℝ), pos F r (level e), (height r s + 11) / 18) :=
    (still F r e).mono fun s hs => Prod.ext hs.1 (Prod.ext hs.2 rfl)
  rw [h.deriv_eq]
  exact ((hasDerivAt_const _ (1 / 2 : ℝ)).prodMk ((hasDerivAt_const _ _).prodMk
    ((((contDiff_height r).differentiable (by simp) _).hasDerivAt.add_const 11).div_const
      18))).deriv

/-- The point at an end. -/
theorem point_end (F : Feet) (r : FieldsRibbon) (e : Bool) :
    point F r (level e) = (1 / 2, pos F r (level e), (height r (level e) + 11) / 18) :=
  Prod.ext (still F r e).self_of_nhds.1 rfl

/-- The place of a leg in the base of its coupon. -/
def legPlace (F : Feet) (c : Option FieldsCoupon) (b : FieldsRibbon × Bool) : ℝ :=
  (pos F b.1 (level b.2) - (rect F c).1.1) / ((rect F c).1.2 - (rect F c).1.1)

/-- The legs end at their bases from their own sides. -/
theorem legs_spec (F : Feet) (c : Option FieldsCoupon) (top : Bool) (b : FieldsRibbon × Bool)
    (hb : b ∈ legs c top) :
    height b.1 (level b.2) = base F c top ∧
      pos F b.1 (level b.2) ∈ Ioo (rect F c).1.1 (rect F c).1.2 ∧
        0 < outward top * (-outward b.2 * deriv (height b.1) (level b.2)) := by
  rcases c with _ | ⟨s, c⟩
  · obtain ⟨p, -, -⟩ := valleyWidth_bounds F
    have e : ∀ k : Fin 4, height (track k) 0 ≤ -2 →
        40 * pos F (track k) 0 = valleyAcross F k 0 := fun k hk => by
      simpa using (pos_track F k hk).2
    have e1 : pos F (false, .left) 0 = F.u := by
      have h : 40 * pos F (false, .left) 0 = 40 * F.u :=
        e 1 (by norm_num [track, height, span])
      linarith
    have e2 : pos F (true, .left) 0 = F.u := by
      have h : 40 * pos F (true, .left) 0 = valleyAcross F 2 0 :=
        e 2 (show quadHeight (-7) (-15) 25 0 ≤ -2 by norm_num [quadHeight])
      simp only [valleyAcross, smoothStep_of_le (show (1 / 12 : ℝ) < 7 / 12 by norm_num)
        (show (0 : ℝ) ≤ 1 / 12 by norm_num), mul_zero, add_zero] at h
      linarith
    cases top <;> simp only [legs, List.mem_singleton] at hb <;> subst hb <;>
      refine ⟨?_, ?_, ?_⟩
    all_goals try rw [deriv_height]
    all_goals norm_num [height, span, quadHeight, base, rect, level, e1, e2, outward, p]
  · have hh : height b.1 (level b.2) = base F (some (s, c)) top ∧
        0 < outward top * (-outward b.2 * deriv (height b.1) (level b.2)) := by
      rw [deriv_height]
      cases s <;> cases c <;> cases top <;>
        simp [legs, CapCoupon.below, CapCoupon.above] at hb <;>
        (try rcases hb with rfl | rfl | rfl) <;>
        norm_num [height, span, quadHeight, base, rect, level, CapCoupon.rect,
          outward, FieldsRibbon.levels, CapRibbon.levels] <;>
        (rw [if_neg (by decide)]; norm_num)
    refine ⟨hh.1, ?_, hh.2⟩
    have hgt : -1 < base F (some (s, c)) top := by
      cases top
      exacts [(rect_bot_gt c).1, (rect_bot_gt c).2]
    have hs : (level b.2 : ℝ) ∈ Icc (0 : ℝ) 1 := by cases b.2 <;> simp [level]
    rw [(of_high F hs (by rw [hh.1]; linarith)).1, hh.1, (b.1.of_ge F hgt.le).1]
    cases top <;> simp only [legs, List.mem_map] at hb <;> obtain ⟨r, hr, rfl⟩ := hb
    · obtain ⟨-, -, -, h4⟩ := c.finish_below r hr
      exact ⟨capHalf_lt.2 h4.1, capHalf_lt.2 h4.2⟩
    · obtain ⟨-, -, -, h4⟩ := c.start_above r hr
      exact ⟨capHalf_lt.2 h4.1, capHalf_lt.2 h4.2⟩

/-- The legs stand from left to right. -/
theorem legs_sorted (F : Feet) (c : Option FieldsCoupon) (top : Bool) :
    ((legs c top).map (legPlace F c)).Pairwise (· < ·) := by
  obtain ⟨-, h2, -⟩ := rect_bounds F c
  suffices h : (legs c top).Pairwise fun b b' => pos F b.1 (level b.2) < pos F b'.1 (level b'.2) by
    rw [List.pairwise_map]
    exact h.imp fun h => div_lt_div_of_pos_right (sub_lt_sub_right h _) (sub_pos.2 h2)
  rcases c with _ | ⟨s, c⟩
  · cases top <;> simp [legs]
  have hgt : -1 < base F (some (s, c)) top := by
    cases top
    exacts [(rect_bot_gt c).1, (rect_bot_gt c).2]
  have e : ∀ b ∈ legs (some (s, c)) top,
      pos F b.1 (level b.2) = capHalf b.1.1 (b.1.2.place (base F (some (s, c)) top)) := by
    intro b hb
    obtain ⟨hh, -, -⟩ := legs_spec F (some (s, c)) top b hb
    rw [(of_high F (by cases b.2 <;> simp [level]) (by rw [hh]; linarith)).1, hh,
      (b.1.of_ge F hgt.le).1]
  suffices h : (legs (some (s, c)) top).Pairwise fun b b' =>
      capHalf b.1.1 (b.1.2.place (base F (some (s, c)) top)) <
        capHalf b'.1.1 (b'.1.2.place (base F (some (s, c)) top)) by
    exact h.imp_of_mem fun hb hb' h => by rwa [e _ hb, e _ hb']
  cases c <;> cases top <;> simp (discharger := norm_num) [legs, CapCoupon.below, CapCoupon.above,
    base, rect, CapCoupon.rect, capHalf_lt, CapRibbon.place_of_ge, CapRibbon.place_of_le,
    CapRibbon.ends] <;> norm_num

/-- The square of a coupon. -/
def square (F : Feet) (c : Option FieldsCoupon) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, (rect F c).1.1 + ((rect F c).1.2 - (rect F c).1.1) * q.1,
    ((rect F c).2.1 + ((rect F c).2.2 - (rect F c).2.1) * q.2 + 11) / 18)

theorem fderiv_square (F : Feet) (c : Option FieldsCoupon) (q v : ℝ × ℝ) :
    fderiv ℝ (square F c) q v = (0, ((rect F c).1.2 - (rect F c).1.1) * v.1,
      ((rect F c).2.2 - (rect F c).2.1) / 18 * v.2) := by
  have e : HasFDerivAt (square F c) ((0 : ℝ × ℝ →L[ℝ] ℝ).prod
      ((((rect F c).1.2 - (rect F c).1.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((((rect F c).2.2 - (rect F c).2.1) / 18) • ContinuousLinearMap.snd ℝ ℝ ℝ))) q := by
    refine (hasFDerivAt_const _ _).prodMk (((hasFDerivAt_fst.const_mul _).const_add _).prodMk ?_)
    exact ((((hasFDerivAt_snd (p := q)).const_mul ((rect F c).2.2 - (rect F c).2.1)).const_add
      (rect F c).2.1).add_const 11 |>.mul_const (18 : ℝ)⁻¹).congr_fderiv (by ext <;> simp; ring)
  rw [e.fderiv]
  rfl

theorem contDiff_square (F : Feet) (c : Option FieldsCoupon) : ContDiff ℝ ∞ (square F c) :=
  contDiff_const.prodMk ((contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
    (((contDiff_const.add (contDiff_const.mul contDiff_snd)).add contDiff_const).div_const _))

theorem square_bounds (F : Feet) (c : Option FieldsCoupon) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (rect F c).1.1 + ((rect F c).1.2 - (rect F c).1.1) * q.1 ∈
        Icc (rect F c).1.1 (rect F c).1.2 ∧
      (rect F c).2.1 + ((rect F c).2.2 - (rect F c).2.1) * q.2 ∈
        Icc (rect F c).2.1 (rect F c).2.2 := by
  obtain ⟨⟨q1, q2⟩, q3, q4⟩ := hq
  obtain ⟨-, h1, -, -, h2, -⟩ := rect_bounds F c
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

theorem square_injective (F : Feet) {c c' : Option FieldsCoupon} {q q' : ℝ × ℝ}
    (hq : q ∈ unitSquare) (hq' : q' ∈ unitSquare) (e : square F c q = square F c' q') :
    c = c' ∧ q = q' := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := square_bounds F c hq
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := square_bounds F c' hq'
  simp only [square, Prod.mk.injEq, true_and] at e
  obtain ⟨e1, e2⟩ := e
  obtain rfl : c = c' := by
    by_contra hne
    rcases rect_disjoint F hne with h | h | h | h <;> linarith
  obtain ⟨-, h1, -, -, h2, -⟩ := rect_bounds F c
  exact ⟨rfl, Prod.ext (mul_left_cancel₀ (sub_ne_zero.2 h1.ne') (add_left_cancel e1))
    (mul_left_cancel₀ (sub_ne_zero.2 h2.ne') (add_left_cancel (show _ = (rect F c).2.1 +
      ((rect F c).2.2 - (rect F c).2.1) * q'.2 by linarith)))⟩

theorem isLegAt (F : Feet) {c : Option FieldsCoupon} {top : Bool} {b : FieldsRibbon × Bool}
    (hb : b ∈ legs c top) :
    IsLegAt (point F b.1) (fun _ => (1, 0, 0)) (square F c) b.2 top (legPlace F c b) := by
  obtain ⟨hy, hx, hv⟩ := legs_spec F c top b hb
  obtain ⟨-, hw, -, -, hh, -⟩ := rect_bounds F c
  refine ⟨?_, ⟨0, outward top * (-outward b.2 * deriv (height b.1) (level b.2)) /
    ((rect F c).2.2 - (rect F c).2.1), div_pos hv (sub_pos.2 hh), ?_⟩, ?_⟩
  · rw [point_end]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only [square, legPlace]
      field_simp [(sub_pos.2 hw).ne']
      ring
    · simp only [square, hy]
      cases top <;> simp [base, level]
  · rw [deriv_point_end, fderiv_square, fderiv_square]
    have ho : outward top * outward top = 1 := by cases top <;> simp [outward]
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero, mul_one, add_zero,
      zero_add, Prod.mk.injEq, true_and]
    field_simp [(sub_pos.2 hh).ne']
    exact ⟨by ring, by linear_combination (outward b.2 * deriv (height b.1) (level b.2)) * ho⟩
  · rw [fderiv_square, fderiv_square]
    simp only [det3, mul_one, mul_zero]
    have := mul_pos (sub_pos.2 hw) (div_pos (sub_pos.2 hh) (show (0 : ℝ) < 18 by norm_num))
    linarith

/-- Away from the free bases the heights are inside the column. -/
theorem height_mem (r : FieldsRibbon) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : ∀ e, (r, e) ∈ freeEnds → s ≠ level e) : height r s ∈ Ioo (-11 : ℝ) 7 := by
  obtain ⟨a, b⟩ := hs
  have h0 : (r, false) ∈ freeEnds → 0 < s := fun hm =>
    lt_of_le_of_ne a fun e => h false hm (by simp [level, ← e])
  have h1 : (r, true) ∈ freeEnds → s < 1 := fun hm =>
    lt_of_le_of_ne b fun e => h true hm (by simp [level, e])
  by_cases hr : r = (true, .left)
  · subst hr
    simp only [height, quadHeight]
    constructor <;> nlinarith [sq_nonneg (10 * s - 3)]
  rw [height_of_ne hr]
  obtain ⟨b', r⟩ := r
  cases b' <;> cases r <;> first
    | exact absurd rfl hr
    | (have := h0 (by decide); norm_num [span, FieldsRibbon.levels, CapRibbon.levels]
       constructor <;> linarith)
    | (have := h1 (by decide); norm_num [span, FieldsRibbon.levels, CapRibbon.levels]
       constructor <;> linarith)
    | (norm_num [span, FieldsRibbon.levels, CapRibbon.levels]; constructor <;> linarith)

/-- The feet of the outer lines. -/
theorem pos_outer_start (F : Feet) :
    pos F (false, .right) 0 = F.v ∧ pos F (true, .right) 0 = F.v' := by
  have h : height (false, .right) 0 ≤ -2 ∧ height (true, .right) 0 ≤ -2 := by
    norm_num [height, span]
  have e0 : 40 * pos F (false, .right) 0 = 40 * F.v := (pos_track F 0 (s := 0) h.1).2
  have e3 : 40 * pos F (true, .right) 0 = 40 * F.v' := (pos_track F 3 (s := 0) h.2).2
  constructor <;> linarith

/-- The places of the exits at the top. -/
theorem pos_exit (F : Feet) (b : Bool) :
    pos F (b, .exit) (level true) = capHalfStart b + 1 / 4 := by
  have hy : height (b, .exit) (level true) = 7 := by
    cases b <;> norm_num [height, span, level]
  rw [(of_high F (by simp [level]) (by rw [hy]; norm_num)).1, hy,
    (FieldsRibbon.of_ge F _ (by norm_num)).1, CapRibbon.place_of_ge _ (by norm_num)]
  norm_num [capHalf, capPlace, CapRibbon.ends]

end FieldsColumn

open FieldsColumn

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [FrobeniusObj A] in
/-- The boundary of the exits. -/
theorem pts_exits : (RibbonDiagramB.boundary (up A ⊗ up A)).pts =
    {((1 / 2, 1 / 4), (1, 0), A, true), ((1 / 2, 3 / 4), (1, 0), A, true)} :=
  IsLaned.boundary_pair A A

/-- **The column of two fields over their valley.** -/
def fieldsColumn (F : Feet) (h : (U'ᘁ : C) ⟶ U) (f : (U ⊗ A) ⊗ V ⟶ A)
    (g : (U' ⊗ A) ⊗ V' ⟶ A) :
    Diagram (valleyBottom F V V') (RibbonDiagramB.boundary (up A ⊗ up A)) where
  graph := fieldsColumnGraph
  colouring := fieldsColumnColouring A h f g
  strand r := point F (ribbonAt r)
  framing _ _ := (1, 0, 0)
  plaque c := square F (couponAt c)
  boundary_covered top a ha := by
    cases top
    · obtain ⟨i, rfl⟩ := ha
      fin_cases i
      · refine ⟨((1 : Fin 16), false), (isFree_fieldsColumn _).2 (by decide), ?_⟩
        rw [show ribbonAt (1 : Fin 16) = (false, .right) from rfl, point_end]
        norm_num [level, height, span, Feet.outer, (pos_outer_start F).1]
      · refine ⟨((9 : Fin 16), false), (isFree_fieldsColumn _).2 (by decide), ?_⟩
        rw [show ribbonAt (9 : Fin 16) = (true, .right) from rfl, point_end]
        norm_num [level, height, span, Feet.outer, (pos_outer_start F).2]
    · change a ∈ (RibbonDiagramB.boundary (up A ⊗ up A)).pts at ha
      simp only [pts_exits, mem_insert_iff, mem_singleton_iff] at ha
      rcases ha with rfl | rfl
      · refine ⟨((6 : Fin 16), true), (isFree_fieldsColumn _).2 (by decide), ?_⟩
        rw [show ribbonAt (6 : Fin 16) = (false, .exit) from rfl, point_end,
          (pos_exit F false)]
        norm_num [level, height, span, capHalfStart]
      · refine ⟨((14 : Fin 16), true), (isFree_fieldsColumn _).2 (by decide), ?_⟩
        rw [show ribbonAt (14 : Fin 16) = (true, .exit) from rfl, point_end,
          (pos_exit F true)]
        norm_num [level, height, span, capHalfStart]
  plaque_upward c q _ := by
    obtain ⟨-, -, -, -, h2, -⟩ := rect_bounds F (couponAt c)
    erw [fderiv_square]
    simp only [mul_one]
    exact div_pos (by linarith) (by norm_num)
  strand_contDiff r := contDiff_point F _
  framing_contDiff _ := contDiff_const
  plaque_contDiff c := contDiff_square F _
  framing_independent r s hs := by
    rw [LinearIndependent.pair_iff]
    intro a b e
    have hd : deriv (point F (ribbonAt r)) s = (deriv ((ribbonAt r).depth ∘ height (ribbonAt r)) s,
        deriv (pos F (ribbonAt r)) s, deriv (height (ribbonAt r)) s / 18) :=
      (((((ribbonAt r).contDiff_depth.comp (contDiff_height _)).differentiable (by simp) s
        ).hasDerivAt).prodMk ((((contDiff_pos F _).differentiable (by simp) s).hasDerivAt).prodMk
          ((((contDiff_height _).differentiable (by simp) s).hasDerivAt.add_const 11).div_const
            18))).deriv
    rw [hd] at e
    simp only [Prod.smul_mk, smul_eq_mul, mul_zero, add_zero, Prod.mk_add_mk,
      Prod.mk_eq_zero] at e
    obtain ⟨e1, e2, e3⟩ := e
    have ha : a = 0 := by
      by_contra ha
      have hz : deriv (height (ribbonAt r)) s = 0 := by
        simpa [ha] using e3
      exact FieldsColumn.velocity F _ s hz (by simpa [ha] using e2)
    exact ⟨ha, by simpa [ha] using e1⟩
  plaque_immersion c q _ := by
    obtain ⟨-, h1, -, -, h2, -⟩ := rect_bounds F (couponAt c)
    intro v w e
    erw [fderiv_square, fderiv_square] at e
    simp only [Prod.mk.injEq, true_and] at e
    exact Prod.ext (mul_left_cancel₀ (sub_pos.2 h1).ne' e.1)
      (mul_left_cancel₀ (div_ne_zero (sub_pos.2 h2).ne' (by norm_num)) e.2)
  annular_periodic r hr := by simp [fieldsColumnGraph] at hr
  strand_injective r r' s s' hs hs' e := by
    obtain ⟨h1, h2⟩ := FieldsColumn.injective F hs hs' e
    exact ⟨ribbonAt.injective h1, Or.inl h2⟩
  plaque_injective c c' q q' hq hq' e := by
    obtain ⟨h1, h2⟩ := square_injective F hq hq' e
    exact ⟨couponAt.injective h1, h2⟩
  strand_plaque r c s q hs hq e := by
    obtain ⟨hx, hy⟩ := square_bounds F (couponAt c) hq
    simp only [point, square, Prod.mk.injEq] at e
    obtain ⟨ed, ep, eh⟩ := e
    have eh' : height (ribbonAt r) s = (rect F (couponAt c)).2.1 +
        ((rect F (couponAt c)).2.2 - (rect F (couponAt c)).2.1) * q.2 := by linarith
    obtain ⟨e, top, hm, h1, h2⟩ := avoid A F f g hs ed (ep ▸ hx) (eh' ▸ hy)
    refine ⟨e, top, List.mem_map.2 ⟨(ribbonAt r, e), hm,
      Prod.ext (ribbonAt.symm_apply_apply r) rfl⟩, h1, ?_⟩
    obtain ⟨-, -, -, -, h3, -⟩ := rect_bounds F (couponAt c)
    cases top <;> simp only [base, cond] at h2 <;> simp [level] <;> nlinarith
  legs_attached c top := by
    refine ⟨(legs (couponAt c) top).map (legPlace F (couponAt c)),
      List.Pairwise.sortedLT (legs_sorted F _ _), ?_, ?_⟩
    · intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      obtain ⟨-, ⟨p1, p2⟩, -⟩ := legs_spec F _ top b hb
      obtain ⟨-, h2, -⟩ := rect_bounds F (couponAt c)
      exact ⟨div_pos (sub_pos.2 p1) (sub_pos.2 h2),
        (div_lt_one (sub_pos.2 h2)).2 (sub_lt_sub_right p2 _)⟩
    · show List.Forall₂ _ ((FieldsColumn.legs (couponAt c) top).map _) _
      refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
        (List.forall₂_same.2 fun b hb => ?_))
      simpa using FieldsColumn.isLegAt F hb
  strand_mem_openCube r s hs hf := by
    have hh := height_mem (ribbonAt r) hs fun e he =>
      hf e ((isFree_fieldsColumn (r, e)).2 he)
    refine ⟨⟨(ribbonAt r).depth_mem _, pos_mem F _ hs⟩, ?_, ?_⟩
    · exact div_pos (by linarith [hh.1]) (by norm_num)
    · exact (div_lt_one (by norm_num)).2 (by linarith [hh.2])
  plaque_mem_openCube c q hq := by
    obtain ⟨hx, hy⟩ := square_bounds F (couponAt c) hq
    obtain ⟨a1, -, a3, a4, -, a6⟩ := rect_bounds F (couponAt c)
    refine ⟨⟨⟨by norm_num [square], by norm_num [square]⟩, ?_, ?_⟩, ?_, ?_⟩
    · exact lt_of_lt_of_le a1 hx.1
    · exact lt_of_le_of_lt hx.2 a3
    · exact div_pos (by linarith [hy.1]) (by norm_num)
    · exact (div_lt_one (by norm_num)).2 (by linarith [hy.2])
  free_end b hb := by
    obtain ⟨r, e⟩ := b
    have hm := (isFree_fieldsColumn (r, e)).1 hb
    have hev : ∀ᶠ s in 𝓝[Icc 0 1] (level e : ℝ), (point F (ribbonAt r) s).1 = 1 / 2 ∧
        (point F (ribbonAt r) s).2.1 = pos F (ribbonAt r) (level e) :=
      mem_nhdsWithin_of_mem_nhds (still F (ribbonAt r) e)
    have key : ∀ top Y (X : C),
        ((1 / 2, Y), (1, 0), X, true) ∈ (if top then RibbonDiagramB.boundary (up A ⊗ up A)
          else valleyBottom F V V').pts →
        fieldsColour A U V U' V' (ribbonAt r) = X → fieldsColumnGraph.upward (r, e) top = true →
        pos F (ribbonAt r) (level e) = Y →
        (height (ribbonAt r) (level e) + 11) / 18 = level top →
        ∃ top, ∃ a ∈ (if top then RibbonDiagramB.boundary (up A ⊗ up A)
            else valleyBottom F V V').pts,
          (fieldsColumnColouring A h f g).ribbon r = a.2.2.1 ∧
            a.2.2.2 = fieldsColumnGraph.upward (r, e) top ∧
            IsVerticalEnd (point F (ribbonAt r)) (fun _ => (1, 0, 0)) e top a.1 a.2.1 :=
      fun top Y X ha hX hu hY hl => ⟨top, _, ha, hX, hu.symm, by rw [point_end, hY, hl], rfl,
        hev.mono fun s hs => ⟨hs.1, hs.2.trans hY, rfl⟩⟩
    obtain ⟨k, hk⟩ : ∃ k, ribbonAt r = k := ⟨_, rfl⟩
    obtain rfl : r = ribbonAt.symm k := hk ▸ (ribbonAt.symm_apply_apply r).symm
    simp only [hk, freeEnds, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine key false F.v V ⟨0, rfl⟩ (by rw [hk]; rfl) rfl ?_ ?_
      · rw [hk]
        simpa [level] using (pos_outer_start F).1
      · norm_num [hk, height, span, level]
    · refine key false F.v' V' ⟨1, rfl⟩ (by rw [hk]; rfl) rfl ?_ ?_
      · rw [hk]
        simpa [level] using (pos_outer_start F).2
      · norm_num [hk, height, span, level]
    all_goals
      refine key true _ A ?_ (by rw [hk]; rfl) rfl rfl ?_
      · rw [if_pos rfl, pts_exits, hk, pos_exit]
        norm_num [capHalfStart]
      · norm_num [hk, height, span, level]

end DefectTQFT.FRS

end
