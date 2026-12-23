/-
Drawings in the column in units of a fortieth of its side.
-/
import Canon.Lemmas.RibbonGraph.MovingPoints
import Canon.Lemmas.RibbonGraph.PlanarDrawing

/-!
# Drawings on a grid

The pictures of the factorisation are drawn in the plane of the centres of the column, with
rectangles for the coupons and with curves whose two coordinates are given in units of a fortieth
of the side.

## Main definitions

* `RibbonGraphB.quadHeight`: a height of degree two along a curve.
* `RibbonGraphB.gridCurves`: curves and rectangles given in these units.

## Main results

* `RibbonGraphB.isGood_gridCurves`, `RibbonGraphB.isGood_gridCurves_of_apart`: they form a
  diagram, checked in these units.
* `RibbonGraphB.exists_quadHeight_eq`, `RibbonGraphB.eq_or_eq_of_quadHeight`: the values of a
  height of degree two.
* `RibbonGraphB.smoothStep_lt`: a step separates the two sides of a point of its interval.
-/

open CategoryTheory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- A smooth step separates the two sides of a point inside its interval. -/
theorem smoothStep_lt {a b c s t : ℝ} (hab : a < b) (hc : c ∈ Ioo a b) (hs : s < c) (ht : c ≤ t) :
    smoothStep a b s < smoothStep a b t := by
  have h : StrictMonoOn (smoothStep a b) (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) (contDiff_smoothStep a b).continuous.continuousOn
      fun x hx => by
        rw [interior_Icc] at hx
        exact deriv_smoothStep_pos hab hx
  calc smoothStep a b s ≤ smoothStep a b (max s a) := monotone_smoothStep hab (le_max_left _ _)
    _ < smoothStep a b c := h ⟨le_max_right _ _, max_le (hs.le.trans hc.2.le) hab.le⟩
        (Ioo_subset_Icc_self hc) (max_lt hs hc.1)
    _ ≤ smoothStep a b t := monotone_smoothStep hab ht

/-- A height along a curve of a drawing on the grid, a polynomial of degree two. -/
def quadHeight (a b c s : ℝ) : ℝ :=
  a + b * s + c * s ^ 2

theorem contDiff_quadHeight (a b c : ℝ) : ContDiff ℝ ∞ (quadHeight a b c) :=
  (contDiff_const.add (contDiff_const.mul contDiff_id)).add (contDiff_const.mul (contDiff_id.pow 2))

theorem deriv_quadHeight (a b c s : ℝ) : deriv (quadHeight a b c) s = b + 2 * c * s := by
  have h : HasDerivAt (quadHeight a b c) (b * 1 + c * ((2 : ℕ) * s ^ (2 - 1) * 1)) s :=
    (((hasDerivAt_id s).const_mul b).const_add a).add (((hasDerivAt_id s).pow 2).const_mul c)
  rw [h.deriv]
  ring

/-- A height of degree two takes a value at two points only. -/
theorem eq_or_eq_of_quadHeight {a b c v s₁ s₂ s : ℝ} (hc : c ≠ 0) (h : s₁ ≠ s₂)
    (h₁ : quadHeight a b c s₁ = v) (h₂ : quadHeight a b c s₂ = v) (hs : quadHeight a b c s = v) :
    s = s₁ ∨ s = s₂ := by
  simp only [quadHeight] at h₁ h₂ hs
  have e : b + c * (s₁ + s₂) = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 h)
    linear_combination h₁ - h₂
  rcases mul_eq_zero.1 (show (s - s₁) * (b + c * (s + s₁)) = 0 by linear_combination hs - h₁) with
    e' | e'
  · exact Or.inl (sub_eq_zero.1 e')
  · exact Or.inr ((mul_right_inj' hc).1 (by linear_combination e' - e))

/-- A height of degree two takes a value inside an interval over whose ends it has it between. -/
theorem exists_quadHeight_eq {a b c l r v : ℝ} (hlr : l ≤ r)
    (h : quadHeight a b c l < v ∧ v < quadHeight a b c r ∨
      quadHeight a b c r < v ∧ v < quadHeight a b c l) :
    ∃ s ∈ Ioo l r, quadHeight a b c s = v := by
  have hc := (contDiff_quadHeight a b c).continuous.continuousOn (s := Icc l r)
  rcases h with h | h
  · exact intermediate_value_Ioo hlr hc h
  · exact intermediate_value_Ioo' hlr hc h

/-- A rectangle in units of a fortieth: its left edge, its bottom, its width and its height. -/
structure GridBox where
  /-- The left edge. -/
  left : ℝ
  /-- The bottom. -/
  bottom : ℝ
  /-- The width. -/
  width : ℝ
  /-- The height. -/
  height : ℝ

/-- The level of a base of a rectangle. -/
def GridBox.base (b : GridBox) (top : Bool) : ℝ :=
  b.bottom + b.height * level top

/-- Curves and rectangles given in units of a fortieth of the side. -/
def gridCurves (G : RibbonGraphB) (u w : Fin G.ribbons → ℝ → ℝ) (box : Fin G.coupons → GridBox) :
    PlanarCurves G where
  curve r s := (u r s / 40, w r s / 40)
  across c q := ((box c).left + (box c).width * q.1) / 40
  low c := (box c).bottom / 40
  high c := (box c).height / 40

variable {G : RibbonGraphB} {u w : Fin G.ribbons → ℝ → ℝ} {box : Fin G.coupons → GridBox}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {col : G.Colouring C}
  {A B : Boundary C}

/-- A point of a rectangle of a drawing on the grid. -/
theorem square_gridCurves (c : Fin G.coupons) (q : ℝ × ℝ) :
    (gridCurves G u w box).square c q = (((box c).left + (box c).width * q.1) / 40,
      ((box c).bottom + (box c).height * q.2) / 40) := by
  refine Prod.ext rfl ?_
  simp only [PlanarCurves.square, gridCurves]
  ring

/-- The squares of the coupons move along their bases at a constant speed. -/
theorem fderiv_across_gridCurves (c : Fin G.coupons) (q v : ℝ × ℝ) :
    fderiv ℝ ((gridCurves G u w box).across c) q v = (box c).width * v.1 / 40 := by
  have h : HasFDerivAt ((gridCurves G u w box).across c)
      ((40 : ℝ)⁻¹ • (box c).width • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
    refine HasFDerivAt.congr_of_eventuallyEq
      ((((hasFDerivAt_fst (p := q)).const_mul (box c).width).const_add (box c).left).const_mul
        (40 : ℝ)⁻¹) (Filter.Eventually.of_forall fun p => ?_)
    exact div_eq_inv_mul _ _
  rw [h.fderiv]
  simp [div_eq_inv_mul]

/-- **A drawing on the grid is a diagram**, with the conditions in units of a fortieth; two
rectangles lie apart along one of the axes. -/
theorem isGood_gridCurves_of_apart (hann : ∀ r, G.annular r = false)
    (hu : ∀ r, ContDiff ℝ ∞ (u r)) (hw : ∀ r, ContDiff ℝ ∞ (w r))
    (hreg : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, deriv (w r) s = 0 → deriv (u r) s ≠ 0)
    (hinj : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      u r s = u r' s' → w r s = w r' s' → r = r' ∧ s = s')
    (hbox : ∀ c, 0 < (box c).left ∧ 0 < (box c).bottom ∧ 0 < (box c).width ∧ 0 < (box c).height ∧
      (box c).left + (box c).width < 40 ∧ (box c).bottom + (box c).height < 40)
    (hsep : ∀ c c', c ≠ c' → ((box c).bottom + (box c).height < (box c').bottom ∨
      (box c').bottom + (box c').height < (box c).bottom) ∨
      (box c).left + (box c).width < (box c').left ∨
      (box c').left + (box c').width < (box c).left)
    (havoid : ∀ r c, ∀ s ∈ Icc (0 : ℝ) 1,
      u r s ∈ Icc (box c).left ((box c).left + (box c).width) →
      w r s ∈ Icc (box c).bottom ((box c).bottom + (box c).height) →
      ∃ e top, (r, e) ∈ G.legs c top ∧ s = level e ∧ w r s = (box c).base top)
    (hatt : ∀ c top, ∃ xs : List ℝ, xs.SortedLT ∧
      (∀ x ∈ xs, x ∈ Ioo (box c).left ((box c).left + (box c).width)) ∧
      List.Forall₂ (fun b x => u b.1 (level b.2) = x ∧ w b.1 (level b.2) = (box c).base top ∧
        0 < outward top * (-outward b.2 * deriv (w b.1) (level b.2))) (G.legs c top) xs)
    (hmem : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, u r s ∈ Ioo (0 : ℝ) 40 ∧
      (w r s ∈ Ioo (0 : ℝ) 40 ∨ ∃ e, G.IsFree (r, e) ∧ s = level e))
    (hfree : ∀ b, G.IsFree b → ∃ top, ∃ a ∈ (if top then B else A).pts,
      col.ribbon b.1 = a.2.2.1 ∧ a.2.2.2 = G.upward b top ∧
        u b.1 (level b.2) = 40 * a.1.2 ∧ w b.1 (level b.2) = 40 * level top ∧
          ∀ᶠ s in 𝓝[Icc 0 1] (level b.2), u b.1 s = 40 * a.1.2)
    (hcov : ∀ top, ∀ a ∈ (if top then B else A).pts, ∃ b, G.IsFree b ∧
      u b.1 (level b.2) = 40 * a.1.2 ∧ w b.1 (level b.2) = 40 * level top) :
    (gridCurves G u w box).IsGood col A B := by
  have hd : ∀ r s, deriv ((gridCurves G u w box).curve r) s =
      (deriv (u r) s / 40, deriv (w r) s / 40) := fun r s =>
    ((((hu r).differentiable (by simp) s).hasDerivAt.div_const 40).prodMk
      (((hw r).differentiable (by simp) s).hasDerivAt.div_const 40)).deriv
  have h40 : ∀ {x y : ℝ}, x / 40 = y / 40 → x = y := fun h => (div_left_inj' (by norm_num)).1 h
  have hpt : ∀ c, ∀ q ∈ unitSquare,
      (box c).left + (box c).width * q.1 ∈ Icc (box c).left ((box c).left + (box c).width) ∧
      (box c).bottom + (box c).height * q.2 ∈
        Icc (box c).bottom ((box c).bottom + (box c).height) := fun c q hq =>
    ⟨⟨by nlinarith [(hbox c).2.2.1, hq.1.1], by nlinarith [(hbox c).2.2.1, hq.1.2]⟩,
      by nlinarith [(hbox c).2.2.2.1, hq.2.1], by nlinarith [(hbox c).2.2.2.1, hq.2.2]⟩
  refine
    { annular := hann
      contDiff := fun r => ((hu r).div_const _).prodMk ((hw r).div_const _)
      regular := fun r s hs h => ?_
      injective := fun r r' s hs s' hs' e => ?_
      contDiff_across := fun c =>
        (contDiff_const.add (contDiff_const.mul contDiff_fst)).div_const _
      across_increases := fun c q hq => ?_
      high_pos := fun c => div_pos (hbox c).2.2.2.1 (by norm_num)
      square_mem := fun c q hq => ?_
      square_injective := fun c c' q hq q' hq' e => ?_
      avoids := fun r c s hs q hq e => ?_
      attached := fun c top => ?_
      mem := fun r s hs hf => ?_
      free := fun b hb => ?_
      covered := fun top a ha => ?_ }
  · rw [hd] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    simp only [div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false] at h1 h2
    exact hreg r s hs h2 h1
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact hinj r r' s hs s' hs' (h40 e1) (h40 e2)
  · rw [fderiv_across_gridCurves]
    exact div_pos (by simpa using (hbox c).2.2.1) (by norm_num)
  · obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hpt c q hq
    obtain ⟨h1, h2, -, -, h5, h6⟩ := hbox c
    rw [square_gridCurves]
    exact ⟨⟨div_pos (h1.trans_le a1) (by norm_num), (div_lt_one (by norm_num)).2 (by linarith)⟩,
      div_pos (h2.trans_le b1) (by norm_num), (div_lt_one (by norm_num)).2 (by linarith)⟩
  · by_contra hne
    rw [square_gridCurves, square_gridCurves] at e
    have e1 := h40 (Prod.mk.inj e).1
    have e2 := h40 (Prod.mk.inj e).2
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hpt c q hq
    obtain ⟨⟨a1', a2'⟩, b1', b2'⟩ := hpt c' q' hq'
    rcases hsep c c' hne with (h | h) | h | h <;> linarith
  · rw [square_gridCurves] at e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have e1 := h40 e1
    have e2 := h40 e2
    obtain ⟨hx, hy⟩ := hpt c q hq
    obtain ⟨e', top, hl, hs', hwt⟩ := havoid r c s hs (e1 ▸ hx) (e2 ▸ hy)
    refine ⟨e', top, hl, hs', mul_left_cancel₀ (hbox c).2.2.2.1.ne' ?_⟩
    rw [GridBox.base] at hwt
    linarith
  · obtain ⟨xs, h1, h2, h3⟩ := hatt c top
    have hw0 := (hbox c).2.2.1
    refine ⟨xs.map fun x => (x - (box c).left) / (box c).width, ?_, ?_, ?_⟩
    · refine List.Pairwise.sortedLT (List.pairwise_map.2 (h1.pairwise.imp fun {x y} h => ?_))
      gcongr
    · simp only [List.mem_map, forall_exists_index, and_imp]
      rintro _ x hx rfl
      exact ⟨div_pos (sub_pos.2 (h2 x hx).1) hw0,
        (div_lt_one hw0).2 (by linarith [(h2 x hx).2])⟩
    · refine List.forall₂_map_right_iff.2 (h3.imp fun b x hb => ⟨?_, ?_⟩)
      · rw [square_gridCurves]
        refine Prod.ext ?_ ?_
        · show u b.1 (level b.2) / 40 = _
          rw [hb.1]
          field_simp
          ring
        · exact congrArg (· / 40) hb.2.1
      · rw [hd, mul_div_assoc', mul_div_assoc']
        exact div_pos hb.2.2 (by norm_num)
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hmem r s hs
    obtain ⟨h3, h4⟩ := h3.resolve_right fun ⟨e, he, hse⟩ => hf e he hse
    exact ⟨⟨div_pos h1 (by norm_num), (div_lt_one (by norm_num)).2 h2⟩,
      div_pos h3 (by norm_num), (div_lt_one (by norm_num)).2 h4⟩
  · obtain ⟨top, a, ha, hc, hd', h1, h2, h3⟩ := hfree b hb
    refine ⟨top, a, ha, hc, hd', Prod.ext ?_ ?_, ?_⟩
    · show u b.1 (level b.2) / 40 = _
      rw [h1, mul_div_cancel_left₀ _ (by norm_num)]
    · show w b.1 (level b.2) / 40 = _
      rw [h2, mul_div_cancel_left₀ _ (by norm_num)]
    · filter_upwards [h3] with s hs
      show u b.1 s / 40 = _
      rw [hs, mul_div_cancel_left₀ _ (by norm_num)]
  · obtain ⟨b, hb, h1, h2⟩ := hcov top a ha
    refine ⟨b, hb, Prod.ext ?_ ?_⟩
    · show u b.1 (level b.2) / 40 = _
      rw [h1, mul_div_cancel_left₀ _ (by norm_num)]
    · show w b.1 (level b.2) / 40 = _
      rw [h2, mul_div_cancel_left₀ _ (by norm_num)]

/-- **A drawing on the grid is a diagram**, with the conditions in units of a fortieth. -/
theorem isGood_gridCurves (hann : ∀ r, G.annular r = false)
    (hu : ∀ r, ContDiff ℝ ∞ (u r)) (hw : ∀ r, ContDiff ℝ ∞ (w r))
    (hreg : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, deriv (w r) s = 0 → deriv (u r) s ≠ 0)
    (hinj : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      u r s = u r' s' → w r s = w r' s' → r = r' ∧ s = s')
    (hbox : ∀ c, 0 < (box c).left ∧ 0 < (box c).bottom ∧ 0 < (box c).width ∧ 0 < (box c).height ∧
      (box c).left + (box c).width < 40 ∧ (box c).bottom + (box c).height < 40)
    (hsep : ∀ c c', c ≠ c' → (box c).bottom + (box c).height < (box c').bottom ∨
      (box c').bottom + (box c').height < (box c).bottom)
    (havoid : ∀ r c, ∀ s ∈ Icc (0 : ℝ) 1,
      u r s ∈ Icc (box c).left ((box c).left + (box c).width) →
      w r s ∈ Icc (box c).bottom ((box c).bottom + (box c).height) →
      ∃ e top, (r, e) ∈ G.legs c top ∧ s = level e ∧ w r s = (box c).base top)
    (hatt : ∀ c top, ∃ xs : List ℝ, xs.SortedLT ∧
      (∀ x ∈ xs, x ∈ Ioo (box c).left ((box c).left + (box c).width)) ∧
      List.Forall₂ (fun b x => u b.1 (level b.2) = x ∧ w b.1 (level b.2) = (box c).base top ∧
        0 < outward top * (-outward b.2 * deriv (w b.1) (level b.2))) (G.legs c top) xs)
    (hmem : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, u r s ∈ Ioo (0 : ℝ) 40 ∧
      (w r s ∈ Ioo (0 : ℝ) 40 ∨ ∃ e, G.IsFree (r, e) ∧ s = level e))
    (hfree : ∀ b, G.IsFree b → ∃ top, ∃ a ∈ (if top then B else A).pts,
      col.ribbon b.1 = a.2.2.1 ∧ a.2.2.2 = G.upward b top ∧
        u b.1 (level b.2) = 40 * a.1.2 ∧ w b.1 (level b.2) = 40 * level top ∧
          ∀ᶠ s in 𝓝[Icc 0 1] (level b.2), u b.1 s = 40 * a.1.2)
    (hcov : ∀ top, ∀ a ∈ (if top then B else A).pts, ∃ b, G.IsFree b ∧
      u b.1 (level b.2) = 40 * a.1.2 ∧ w b.1 (level b.2) = 40 * level top) :
    (gridCurves G u w box).IsGood col A B :=
  isGood_gridCurves_of_apart hann hu hw hreg hinj hbox (fun c c' h => Or.inl (hsep c c' h)) havoid
    hatt hmem hfree hcov

end RibbonGraphB

end
