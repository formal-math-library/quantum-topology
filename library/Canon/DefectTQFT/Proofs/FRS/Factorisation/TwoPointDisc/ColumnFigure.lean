/-
The figures of the two planar drawings in the column.
-/
import Canon.DefectTQFT.Proofs.FRS.DrawingFamily
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.ArcDiagram

/-!
# Drawings in the column over the disc

The two-point drawing and the straight arc, continued by straight lines to the slab of the column,
have as figures the lifts of the coloured directed points of curves of the disc, cut to
`|x| ≤ 1/2`, `|y| < 33/40`.

## Main definitions

* `DefectTQFT.TwoPointDisc.cubeLift`, `DefectTQFT.TwoPointDisc.inColumn`: the lift and the cut.
* `DefectTQFT.TwoPointDisc.discTrace`, `DefectTQFT.TwoPointDisc.arcTrace`: the two drawings.

## Main results

* `DefectTQFT.TwoPointDisc.drawingColumn_discDiagram`, `drawingColumn_arcDiagram`: the figures.
-/

open CategoryTheory MonoidalCategory Set Real RibbonGraphB DGGPR.Spanning
open DefectTQFT.RT (drawingColumn)

noncomputable section

universe v u

namespace DefectTQFT.TwoPointDisc

variable {C : Type u}

/-- Directed coloured points of the plane of the centres, as framed points of space. -/
def cubeLift (P : Set ((ℝ × ℝ) × (ℝ × ℝ) × C)) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ p w Y, (p, w, Y) ∈ P ∧ ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = (cubePt p, cubeLin w, (b, (0 : ℝ), (0 : ℝ)) + c • cubeLin w, Y)}

theorem cubeLift_union (P Q : Set ((ℝ × ℝ) × (ℝ × ℝ) × C)) :
    cubeLift (P ∪ Q) = cubeLift P ∪ cubeLift Q := by
  ext z
  constructor
  · rintro ⟨p, w, Y, h | h, rest⟩
    exacts [Or.inl ⟨p, w, Y, h, rest⟩, Or.inr ⟨p, w, Y, h, rest⟩]
  · rintro (⟨p, w, Y, h, rest⟩ | ⟨p, w, Y, h, rest⟩)
    exacts [⟨p, w, Y, Or.inl h, rest⟩, ⟨p, w, Y, Or.inr h, rest⟩]

/-- The part over the column. -/
def inColumn (P : Set ((ℝ × ℝ) × (ℝ × ℝ) × C)) : Set ((ℝ × ℝ) × (ℝ × ℝ) × C) :=
  {z ∈ P | |z.1.1| ≤ 1 / 2 ∧ |z.1.2| < 33 / 40}

theorem cubePt_mem_columnSlab_iff (p : ℝ × ℝ) :
    cubePt p ∈ columnSlab ↔ |p.1| ≤ 1 / 2 ∧ |p.2| < 33 / 40 := by
  simp only [columnSlab, cubePt, unitSquare, mem_ofPred_eq, mem_prod, mem_Icc, mem_Ioo, abs_le,
    abs_lt]
  constructor
  · rintro ⟨⟨-, h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨⟨by norm_num, by norm_num⟩, by linarith, by linarith⟩, by linarith, by linarith⟩

theorem cubeLift_inter_slab (P : Set ((ℝ × ℝ) × (ℝ × ℝ) × C)) :
    {z ∈ cubeLift P | z.1 ∈ columnSlab} = cubeLift (inColumn P) := by
  ext z
  constructor
  · rintro ⟨⟨p, w, Y, hP, rest⟩, hs⟩
    obtain ⟨b, hb, c, rfl⟩ := rest
    exact ⟨p, w, Y, ⟨hP, (cubePt_mem_columnSlab_iff p).1 hs⟩, b, hb, c, rfl⟩
  · rintro ⟨p, w, Y, ⟨hP, hs⟩, b, hb, c, rfl⟩
    exact ⟨⟨p, w, Y, hP, b, hb, c, rfl⟩, (cubePt_mem_columnSlab_iff p).2 hs⟩

/-- The outer lines, from the two ends of the vertical diameter to the column. -/
def outerTrace (X Y : C) : Set ((ℝ × ℝ) × (ℝ × ℝ) × C) :=
  tagged (vseg 1 (33 / 40)) X ∪ tagged (vseg (-1) (-(33 / 40))) Y

/-- The lines from the faces of the column to those of the cube. -/
def lineTrace (X Y : C) : Set ((ℝ × ℝ) × (ℝ × ℝ) × C) :=
  tagged (vseg (33 / 40) (11 / 40)) X ∪ tagged (vseg (-(33 / 40)) (-(11 / 40))) Y

/-- The two-point drawing with its lines. -/
def discTrace (o : Fin 4 → C) : Set ((ℝ × ℝ) × (ℝ × ℝ) × C) :=
  lineTrace (o 0) (o 1) ∪ ⋃ r, tagged (stroke capParam r) (o r)

/-- The straight arc with its lines. -/
def arcTrace (X Y : C) : Set ((ℝ × ℝ) × (ℝ × ℝ) × C) :=
  lineTrace X Y ∪ (tagged (vseg (11 / 40) (1 / 4)) X ∪ tagged (vseg (-(11 / 40)) (-(1 / 4))) Y)

theorem vseg_outer_or {a b : ℝ} (hab : a ≠ b) (h : ∀ y ∈ uIcc a b, |y| ≤ 33 / 40) {X : C}
    {z : (ℝ × ℝ) × (ℝ × ℝ) × C} (hz : z ∈ tagged (vseg a b) X) :
    z.1.1 = 0 ∧ |z.1.2| ≤ 33 / 40 := by
  obtain ⟨y, hy, c, -, rfl⟩ := (mem_tagged_vseg hab).1 hz
  exact ⟨rfl, h y hy⟩

/-- What the cut leaves out of the lines lies on the outer lines. -/
theorem lineTrace_subset (X Y : C) :
    lineTrace X Y ⊆ outerTrace X Y ∪ inColumn (lineTrace X Y) := by
  intro z hz
  rcases id hz with h | h
  · obtain ⟨y, hy, c, hc, rfl⟩ := (mem_tagged_vseg (by norm_num)).1 h
    rw [uIcc_of_ge (by norm_num)] at hy
    rcases hy.2.lt_or_eq with hlt | heq
    · refine Or.inr ⟨hz, by norm_num, abs_lt.2 ⟨?_, hlt⟩⟩
      linarith [hy.1]
    · refine Or.inl (Or.inl ((mem_tagged_vseg (by norm_num)).2 ⟨y, ?_, c, ?_, rfl⟩))
      · rw [uIcc_of_ge (by norm_num)]
        exact ⟨heq.ge, by linarith⟩
      · norm_num at hc ⊢
        linarith
  · obtain ⟨y, hy, c, hc, rfl⟩ := (mem_tagged_vseg (by norm_num)).1 h
    rw [uIcc_of_le (by norm_num)] at hy
    rcases hy.1.lt_or_eq with hlt | heq
    · refine Or.inr ⟨hz, by norm_num, abs_lt.2 ⟨hlt, ?_⟩⟩
      linarith [hy.2]
    · refine Or.inl (Or.inr ((mem_tagged_vseg (by norm_num)).2 ⟨y, ?_, c, ?_, rfl⟩))
      · rw [uIcc_of_le (by norm_num)]
        exact ⟨by linarith, heq.ge⟩
      · norm_num at hc ⊢
        linarith

theorem stroke_subset (r : Fin 4) (X : C) :
    tagged (stroke capParam r) X ⊆ inColumn (tagged (stroke capParam r) X) := by
  intro z hz
  obtain ⟨s, hs, a, -, rfl⟩ := id hz
  obtain ⟨h1, h2, h3⟩ := stroke_cap_bounds r hs
  refine ⟨hz, h1.le, ?_⟩
  by_cases h : (r = 0 ∨ r = 1) ∧ s = 0
  · obtain ⟨a0, a1, -, -⟩ := stroke_zero capParam_mem_Icc.1
    rcases h.1 with rfl | rfl <;> rw [h.2]
    · rw [a0, sqrt_radiusSq_capParam]
      norm_num
    · rw [a1, sqrt_radiusSq_capParam]
      norm_num
  · linarith [h3 h]

theorem inColumn_mono {P Q : Set ((ℝ × ℝ) × (ℝ × ℝ) × C)} (h : P ⊆ Q) :
    inColumn P ⊆ inColumn Q := fun _ hz => ⟨h hz.1, hz.2⟩

/-- What the cut leaves out of the two-point drawing lies on the outer lines. -/
theorem discTrace_subset (o : Fin 4 → C) :
    discTrace o ⊆ outerTrace (o 0) (o 1) ∪ inColumn (discTrace o) := by
  rintro z (h | h)
  · exact (lineTrace_subset _ _ h).imp_right fun h' => inColumn_mono subset_union_left h'
  · obtain ⟨r, hr⟩ := mem_iUnion.1 h
    exact Or.inr
      (inColumn_mono ((subset_iUnion _ r).trans subset_union_right) (stroke_subset r _ hr))

/-- What the cut leaves out of the arc lies on the outer lines. -/
theorem arcTrace_subset (X Y : C) :
    arcTrace X Y ⊆ outerTrace X Y ∪ inColumn (arcTrace X Y) := by
  rintro z (h | h | h)
  · exact (lineTrace_subset _ _ h).imp_right fun h' => inColumn_mono subset_union_left h'
  · obtain ⟨h1, -⟩ := vseg_outer_or (a := 11 / 40) (b := 1 / 4) (by norm_num) (fun y hy => by
      rw [uIcc_of_ge (by norm_num)] at hy
      rw [abs_le]
      constructor <;> linarith [hy.1, hy.2]) h
    obtain ⟨y, hy, c, -, rfl⟩ := (mem_tagged_vseg (by norm_num)).1 h
    rw [uIcc_of_ge (by norm_num)] at hy
    exact Or.inr ⟨Or.inr (Or.inl h), by norm_num,
      abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  · obtain ⟨y, hy, c, -, rfl⟩ := (mem_tagged_vseg (by norm_num)).1 h
    rw [uIcc_of_le (by norm_num)] at hy
    exact Or.inr ⟨Or.inr (Or.inr h), by norm_num,
      abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩

/-- A drawing in the plane of the centres has the lift of its directed points as figure. -/
theorem mem_cubeLift_of_velocity {p v : ℝ × ℝ} {σ : ℝ} (hσ : σ ≠ 0) {a b c : ℝ} (hb : 0 < b)
    {P : Set ((ℝ × ℝ) × (ℝ × ℝ) × C)} {Y : C} (hP : (p, (a * σ) • v, Y) ∈ P) (ha : a ≠ 0) :
    (cubePt p, (a * σ) • cubeLin v, b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • cubeLin v, Y) ∈
      cubeLift P := by
  refine ⟨p, _, Y, hP, b, hb, c / (a * σ), ?_⟩
  rw [map_smul, smul_smul, div_mul_cancel₀ _ (mul_ne_zero ha hσ)]
  simp

variable [Category.{v} C]

/-- The lines over a point boundary, shifted out of the cube. -/
theorem cylinder_point_shift (Y : C) (top : Bool) :
    ((RibbonDiagramB.point (Y, !top)).cylinder.map (shift (outward top))).1 =
      cubeLift (tagged (vseg (if top then -(33 / 40) else 33 / 40)
        (if top then -(11 / 40) else 11 / 40)) Y) := by
  have hd : ∀ p, fderiv ℝ (shift (outward top)) p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) :=
    fun p => (hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp p hasFDerivAt_snd).prodMk
      ((hasFDerivAt_snd.comp p hasFDerivAt_snd).add_const _)) |>.congr_fderiv
        (by ext <;> simp) : HasFDerivAt (shift (outward top))
          (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) p).fderiv
  have hne : (if top then -(33 / 40) else 33 / 40 : ℝ) ≠ if top then -(11 / 40) else 11 / 40 := by
    cases top <;> norm_num
  ext z
  constructor
  · rintro ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    obtain rfl : a = ((1 / 2, 1 / 2), (1, 0), Y, !top) := ha
    dsimp only
    rw [hd]
    refine ⟨(0, 11 / 20 * (1 / 2 - (t + outward top))),
      (0, -(11 / 20) * (x * outward (!top))), Y, (mem_tagged_vseg hne).2 ⟨_, ?_, _, ?_, rfl⟩,
      y, hy, w / (x * outward (!top)), ?_⟩
    · cases top <;> simp [outward] <;>
        [rw [uIcc_of_ge (by norm_num)]; rw [uIcc_of_le (by norm_num)]]
        <;> constructor <;> linarith [ht.1, ht.2]
    · cases top <;> simp [outward] <;> linarith
    · have hx' : x * outward (!top) ≠ 0 := mul_ne_zero hx.ne' (by cases top <;> simp [outward])
      have hxi := hx.ne'
      cases top <;> simp [shift, cubePt, cubeLin_apply, outward] <;>
        (refine ⟨?_, ?_, ?_⟩ <;> (field_simp; try ring))
  · rintro ⟨p, v, Y', hP, b, hb, c, rfl⟩
    obtain ⟨y, hy, a, ha, heq⟩ := (mem_tagged_vseg hne).1 hP
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    have ht : 1 / 2 - 20 / 11 * y - outward top ∈ Icc (0 : ℝ) 1 := by
      cases top <;> simp [outward] at hy ⊢ <;>
        [rw [uIcc_of_ge (by norm_num)] at hy; rw [uIcc_of_le (by norm_num)] at hy] <;>
        constructor <;> linarith [hy.1, hy.2]
    refine ⟨_, ⟨((1 / 2, 1 / 2), (1, 0), Y', !top), rfl, _, ht,
      -(20 / 11) * a * outward (!top), ?_, b, hb, c * (-(20 / 11) * a), rfl⟩, ?_⟩
    · cases top <;> simp [outward] at ha ⊢ <;> linarith
    · dsimp only
      rw [hd]
      cases top <;> simp [shift, cubePt, cubeLin_apply, outward]

variable [MonoidalCategory C] [RightRigidCategory C]

/-- **The column figure of the two-point drawing.** -/
theorem drawingColumn_discDiagram (o : Fin 4 → C) (f : o 3 ⊗ o 0 ⟶ o 2) (g : o 2 ⊗ o 1 ⟶ o 3) :
    (drawingColumn (RibbonDiagramB.point (o 0, true)) (RibbonDiagramB.point (o 1, false))
      (discDiagram o f g).figure).1 = cubeLift (inColumn (discTrace o)) := by
  have hmid : (discDiagram o f g).strandFigure =
      cubeLift (⋃ r, tagged (stroke capParam r) (o r)) := by
    have hd : ∀ r s, deriv (fun s => cubePt (stroke capParam r s)) s =
        cubeLin (deriv (stroke capParam r) s) := fun r s =>
      ((hasFDerivAt_cubePt _).comp_hasDerivAt s
        ((contDiff_stroke (by linarith [capParam_mem.1]) r).differentiable (by simp) s
          |>.hasDerivAt)).deriv
    ext z
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      change Fin 4 at r
      simp only [discDiagram, hd]
      exact mem_cubeLift_of_velocity one_ne_zero hb
        (mem_iUnion.2 ⟨r, s, hs, a, ha, by simp [discColouring]⟩) ha.ne'
    · rintro ⟨p, w, Y, hP, b, hb, c, rfl⟩
      obtain ⟨r, s, hs, a, ha, h⟩ := mem_iUnion.1 hP
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨r, s, hs, a, ha, b, hb, c * a, ?_⟩
      simp only [discDiagram, hd, outward, if_true, _root_.mul_one, map_smul, smul_smul]
      simp [Prod.ext_iff]
      rfl
  rw [discTrace, lineTrace, ← cubeLift_inter_slab, cubeLift_union, cubeLift_union, ← hmid]
  have hb := cylinder_point_shift (o 0) false
  have ht := cylinder_point_shift (o 1) true
  simp only [outward, Bool.false_eq_true, if_false, if_true, Bool.not_false, Bool.not_true] at hb ht
  rw [← hb, ← ht]
  ext z
  simp only [drawingColumn, Diagram.figure, mem_ofPred_eq, mem_union]
  tauto

/-- **The column figure of the arc.** -/
theorem drawingColumn_arcDiagram {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) {X Y : C} (f : X ⟶ Yᘁ) :
    (drawingColumn (RibbonDiagramB.point (X, true)) (RibbonDiagramB.point (Y, false))
      (arcDiagram hδ f).figure).1 = cubeLift (inColumn (arcTrace X Y)) := by
  have hmid : (arcDiagram hδ f).strandFigure =
      cubeLift (tagged (vseg (11 / 40) (1 / 4)) X ∪ tagged (vseg (-(11 / 40)) (-(1 / 4))) Y) := by
    have hd : ∀ r s, deriv (fun s => cubePt (columnLeg r s)) s =
        cubeLin (deriv (columnLeg r) s) := fun r s =>
      ((hasFDerivAt_cubePt _).comp_hasDerivAt s
        ((contDiff_columnLeg r).differentiable (by simp) s).hasDerivAt).deriv
    ext z
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      change Fin 2 at r
      simp only [arcDiagram, hd]
      refine mem_cubeLift_of_velocity ?_ hb ?_ ha.ne'
      · fin_cases r <;> norm_num [outward]
      obtain ⟨s1, s2⟩ := hs
      fin_cases r
      · refine Or.inl ((mem_tagged_vseg (by norm_num)).2 ⟨11 / 40 - s / 40, ?_, -(a / 40), ?_, ?_⟩)
        · rw [uIcc_of_ge (by norm_num)]
          constructor <;> linarith
        · linarith
        · simp [columnLeg, deriv_vseg, vseg, outward]
          exact ⟨by ring, by ring⟩
      · refine Or.inr ((mem_tagged_vseg (by norm_num)).2 ⟨-(1 / 4) - s / 40, ?_, a / 40, ?_, ?_⟩)
        · rw [uIcc_of_le (by norm_num)]
          constructor <;> linarith
        · linarith
        · simp [columnLeg, deriv_vseg, vseg, outward]
          exact ⟨by ring, by ring⟩
    · rintro ⟨p, w, Y', hP | hP, b, hb, c, rfl⟩ <;>
        obtain ⟨y, hy, a, ha, heq⟩ := (mem_tagged_vseg (by norm_num)).1 hP <;>
        simp only [Prod.mk.injEq] at heq <;>
        obtain ⟨rfl, rfl, rfl⟩ := heq
      · rw [uIcc_of_ge (by norm_num)] at hy
        refine ⟨(0 : Fin 2), 40 * (11 / 40 - y), ⟨by linarith [hy.2], by linarith [hy.1]⟩,
          -(40 * a), by linarith, b, hb, c * (-(40 * a)), ?_⟩
        simp only [arcDiagram, hd]
        simp [columnLeg, deriv_vseg, vseg, outward, cubePt, cubeLin_apply]
        exact ⟨by ring, by ring, by ring⟩
      · rw [uIcc_of_le (by norm_num)] at hy
        refine ⟨(1 : Fin 2), 40 * (-(1 / 4) - y), ⟨by linarith [hy.2], by linarith [hy.1]⟩,
          40 * a, by linarith, b, hb, -(c * (40 * a)), ?_⟩
        simp only [arcDiagram, hd]
        simp [columnLeg, deriv_vseg, vseg, outward, cubePt, cubeLin_apply]
        exact ⟨by ring, by ring, by ring⟩
  rw [arcTrace, lineTrace, ← cubeLift_inter_slab, cubeLift_union, cubeLift_union, ← hmid]
  have hb := cylinder_point_shift X false
  have ht := cylinder_point_shift Y true
  simp only [outward, Bool.false_eq_true, if_false, if_true, Bool.not_false, Bool.not_true] at hb ht
  rw [← hb, ← ht]
  ext z
  simp only [drawingColumn, Diagram.figure, mem_ofPred_eq, mem_union]
  tauto

end DefectTQFT.TwoPointDisc

end
