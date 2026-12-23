/-
Two coupons on the core read from the column and from the chart about the rest of the core.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Span.ChartImage
import Canon.DefectTQFT.Proofs.RT.Handlebody.Span.SlideAngle
import Canon.DGGPR.Proofs.ClosedInvariant.TradeModel

/-!
# Sliding two coupons round the core

In the column the core of colour `G` carries `π : G ⟶ a` in the lowest sixteenth of the cube and
`ι : a ⟶ G` in the highest.  The same figure shows, in the chart about the rest of the core, the
core of colour `a` carrying `ι` in the lowest quarter and `π` in the highest.

## Main definitions

* `DGGPR.Spanning.columnPair`, `DGGPR.Spanning.slidePair`.
* `DGGPR.Spanning.BandSurgery.slideRest`, `DGGPR.Spanning.BandSurgery.slideChart`.

## Main results

* `DGGPR.Spanning.BandSurgery.slideFigure_eq`: the two figures agree.
* `DGGPR.Spanning.BandSurgery.verticals_sup_core_eq_slide`.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set Function BordismB Filter

noncomputable section

universe v u

namespace DGGPR.Spanning

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- `π` in the lowest sixteenth and `ι` in the highest. -/
def columnPair {G a : C} (π : G ⟶ a) (ι : a ⟶ G) :
    RibbonDiagramB C (.of (G, true)) (.of (G, true)) :=
  ((((RibbonDiagramB.coupon (.of (G, true)) (.of (a, true)) π).comp (.id _)).comp (.id _)).comp
      (.id _)).comp
    ((RibbonDiagramB.id _).comp ((RibbonDiagramB.id _).comp ((RibbonDiagramB.id _).comp
      (RibbonDiagramB.coupon (.of (a, true)) (.of (G, true)) ι))))

/-- `ι` in the lowest quarter and `π` in the highest. -/
def slidePair {G a : C} (π : G ⟶ a) (ι : a ⟶ G) :
    RibbonDiagramB C (.of (a, true)) (.of (a, true)) :=
  ((RibbonDiagramB.coupon (.of (a, true)) (.of (G, true)) ι).comp (.id _)).comp
    ((RibbonDiagramB.id _).comp (RibbonDiagramB.coupon (.of (G, true)) (.of (a, true)) π))

namespace BandSurgery

variable {S : DecoratedSurface C} (B : BandSurgery S)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Charts with the same angles and scales agree. -/
theorem stripMap_congr {φ φ' ρ ρ' : ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hφ : (φ p.2.2 : Real.Angle) = φ' p.2.2) (hρ : ρ p.2.2 = ρ' p.2.2) :
    B.stripMap φ ρ p = B.stripMap φ' ρ' p := by
  refine B.coreMap_eq_iff.2 ⟨(B.coreMap_eq_iff.1 (B.coreMap_axis_eq_iff.2 hφ)).1, ?_⟩
  simp [radialMap, halfShear, hρ]

/-- The chart along the core read on an interval of heights. -/
def stripPart (φ ρ : ℝ → ℝ) (l w : ℝ) : ℝ × ℝ × ℝ → B.manifold.carrier :=
  B.stripMap (fun t => φ (l + w * t)) fun t => ρ (l + w * t)

section

variable {φ ρ : ℝ → ℝ}
  (h : ∀ t ∈ Icc (0 : ℝ) 1,
    (∃ d > (0 : ℝ), HasDerivAt φ d t) ∧ DifferentiableAt ℝ ρ t ∧ 0 < ρ t)

include h

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem stripPart_hyp {l w : ℝ} (hl : 0 ≤ l) (hw : 0 < w) (hlw : l + w ≤ 1) :
    ∀ t ∈ Icc (0 : ℝ) 1, (∃ d > (0 : ℝ), HasDerivAt (fun t => φ (l + w * t)) d t) ∧
      DifferentiableAt ℝ (fun t => ρ (l + w * t)) t ∧ 0 < ρ (l + w * t) := fun t ht => by
  obtain ⟨⟨d, hd, hφ⟩, hρ, hρ0⟩ := h (l + w * t) ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hlin : HasDerivAt (fun t => l + w * t) w t := by
    simpa using ((hasDerivAt_id t).const_mul w).const_add l
  exact ⟨⟨d * w, mul_pos hd hw, hφ.comp t hlin⟩, hρ.comp t hlin.differentiableAt, hρ0⟩

/-- A composite on an interval, half by half. -/
theorem image_stripPart_comp {Y₁ Y₂ Y₃ : FreeMonoidalCategory (C × Bool)} {l w m v : ℝ}
    (f : RibbonDiagramB C Y₁ Y₂) (g : RibbonDiagramB C Y₂ Y₃)
    (hl : 0 ≤ l) (hw : 0 < w) (hlw : l + w ≤ 1) (hm : l + w / 2 = m) (hv : w / 2 = v) :
    Figure.image (𝓡∂ (2 + 1)) (B.stripPart φ ρ l w) (f.comp g).figure =
      Figure.image (𝓡∂ (2 + 1)) (B.stripPart φ ρ l v) f.figure ⊔
        Figure.image (𝓡∂ (2 + 1)) (B.stripPart φ ρ m v) g.figure := by
  subst hm hv
  rw [stripPart, B.image_stripMap_comp f g
    (fun t ht => (stripPart_hyp h hl hw hlw t ht).1.elim fun _ hd => hd.2.differentiableAt)
    fun t ht => (stripPart_hyp h hl hw hlw t ht).2.1]
  simp only [stripPart]
  congr 4 <;> funext t <;> ring_nf

/-- A straight segment on an interval. -/
theorem image_stripPart_id {l w r : ℝ} (a : C) (hl : 0 ≤ l) (hw : 0 < w) (hlw : l + w ≤ 1)
    (hr : l + w = r) :
    Figure.image (𝓡∂ (2 + 1)) (B.stripPart φ ρ l w)
        (RibbonDiagramB.id (FreeMonoidalCategory.of (a, true))).figure =
      (B.coreArc a (φ '' Icc l r), ∅) := by
  subst hr
  rw [stripPart, B.image_stripMap_id a (fun t ht => (stripPart_hyp h hl hw hlw t ht).1)
    (fun t ht => (stripPart_hyp h hl hw hlw t ht).2.1)
    fun t ht => (stripPart_hyp h hl hw hlw t ht).2.2,
    show (fun t => φ (l + w * t)) = φ ∘ fun t => l + w * t from rfl, image_comp]
  congr 3
  rw [show (fun t : ℝ => l + w * t) = (fun t => l + t) ∘ fun t => w * t from rfl, image_comp,
    image_mul_left_Icc hw.le zero_le_one, image_const_add_Icc]
  simp

/-- The pair of the column on the heights of the chart. -/
theorem image_columnPair {G a : C} (π : G ⟶ a) (ι : a ⟶ G) :
    Figure.image (𝓡∂ (2 + 1)) (B.stripMap φ ρ) (columnPair π ι).figure =
      Figure.image (𝓡∂ (2 + 1)) (B.stripPart φ ρ 0 (1 / 16))
          (RibbonDiagramB.coupon (.of (G, true)) (.of (a, true)) π).figure ⊔
        Figure.image (𝓡∂ (2 + 1)) (B.stripPart φ ρ (15 / 16) (1 / 16))
          (RibbonDiagramB.coupon (.of (a, true)) (.of (G, true)) ι).figure ⊔
        (B.coreArc a (φ '' Icc (1 / 16) (15 / 16)), ∅) := by
  rw [show B.stripMap φ ρ = B.stripPart φ ρ 0 1 by simp [stripPart], columnPair,
    B.image_stripPart_comp h (m := 1 / 2) (v := 1 / 2) (hl := le_rfl) (hw := one_pos)
      (hlw := by norm_num) (hm := by norm_num) (hv := by norm_num),
    B.image_stripPart_comp h (l := 0) (m := 1 / 4) (v := 1 / 4) (hl := le_rfl) (hw := by norm_num)
      (hlw := by norm_num) (hm := by norm_num) (hv := by norm_num),
    B.image_stripPart_comp h (l := 0) (m := 1 / 8) (v := 1 / 8) (hl := le_rfl) (hw := by norm_num)
      (hlw := by norm_num) (hm := by norm_num) (hv := by norm_num),
    B.image_stripPart_comp h (l := 0) (m := 1 / 16) (v := 1 / 16) (hl := le_rfl)
      (hw := by norm_num) (hlw := by norm_num) (hm := by norm_num) (hv := by norm_num),
    B.image_stripPart_comp h (l := 1 / 2) (m := 3 / 4) (v := 1 / 4) (hl := by norm_num)
      (hw := by norm_num) (hlw := by norm_num) (hm := by norm_num) (hv := by norm_num),
    B.image_stripPart_comp h (l := 3 / 4) (m := 7 / 8) (v := 1 / 8) (hl := by norm_num)
      (hw := by norm_num) (hlw := by norm_num) (hm := by norm_num) (hv := by norm_num),
    B.image_stripPart_comp h (l := 7 / 8) (m := 15 / 16) (v := 1 / 16) (hl := by norm_num)
      (hw := by norm_num) (hlw := by norm_num) (hm := by norm_num) (hv := by norm_num),
    B.image_stripPart_id h (l := 1 / 16) (r := 1 / 8) a (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    B.image_stripPart_id h (l := 1 / 8) (r := 1 / 4) a (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    B.image_stripPart_id h (l := 1 / 4) (r := 1 / 2) a (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    B.image_stripPart_id h (l := 1 / 2) (r := 3 / 4) a (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    B.image_stripPart_id h (l := 3 / 4) (r := 7 / 8) a (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    B.image_stripPart_id h (l := 7 / 8) (r := 15 / 16) a (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]
  have e : φ '' Icc (1 / 16) (15 / 16) = φ '' Icc (1 / 16) (1 / 8) ∪ φ '' Icc (1 / 8) (1 / 4) ∪
      φ '' Icc (1 / 4) (1 / 2) ∪ φ '' Icc (1 / 2) (3 / 4) ∪ φ '' Icc (3 / 4) (7 / 8) ∪
      φ '' Icc (7 / 8) (15 / 16) := by
    simp only [← image_union]
    norm_num [Icc_union_Icc_eq_Icc]
  rw [e]
  simp only [B.coreArc_union, Prod.ext_iff, Prod.fst_sup, Prod.snd_sup, Set.sup_eq_union]
  constructor <;> ext z <;> simp only [mem_union, mem_empty_iff_false] <;> tauto

/-- The pair of the chart about the rest of the core, on its heights. -/
theorem image_slidePair {G a : C} (π : G ⟶ a) (ι : a ⟶ G) :
    Figure.image (𝓡∂ (2 + 1)) (B.stripMap φ ρ) (slidePair π ι).figure =
      Figure.image (𝓡∂ (2 + 1)) (B.stripPart φ ρ 0 (1 / 4))
          (RibbonDiagramB.coupon (.of (a, true)) (.of (G, true)) ι).figure ⊔
        Figure.image (𝓡∂ (2 + 1)) (B.stripPart φ ρ (3 / 4) (1 / 4))
          (RibbonDiagramB.coupon (.of (G, true)) (.of (a, true)) π).figure ⊔
        (B.coreArc G (φ '' Icc (1 / 4) (3 / 4)), ∅) := by
  rw [show B.stripMap φ ρ = B.stripPart φ ρ 0 1 by simp [stripPart], slidePair,
    B.image_stripPart_comp h (m := 1 / 2) (v := 1 / 2) (hl := le_rfl) (hw := one_pos)
      (hlw := by norm_num) (hm := by norm_num) (hv := by norm_num),
    B.image_stripPart_comp h (l := 0) (m := 1 / 4) (v := 1 / 4) (hl := le_rfl) (hw := by norm_num)
      (hlw := by norm_num) (hm := by norm_num) (hv := by norm_num),
    B.image_stripPart_comp h (l := 1 / 2) (m := 3 / 4) (v := 1 / 4) (hl := by norm_num)
      (hw := by norm_num) (hlw := by norm_num) (hm := by norm_num) (hv := by norm_num),
    B.image_stripPart_id h (l := 1 / 4) (r := 1 / 2) G (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    B.image_stripPart_id h (l := 1 / 2) (r := 3 / 4) G (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]
  have e : φ '' Icc (1 / 4) (3 / 4) = φ '' Icc (1 / 4) (1 / 2) ∪ φ '' Icc (1 / 2) (3 / 4) := by
    rw [← image_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  rw [e]
  simp only [B.coreArc_union, Prod.ext_iff, Prod.fst_sup, Prod.snd_sup, Set.sup_eq_union]
  constructor <;> ext z <;> simp only [mem_union, mem_empty_iff_false] <;> tauto

end

/-- The secant of the angle of the column. -/
def columnScale (t : ℝ) : ℝ :=
  (Real.cos (columnAngle t))⁻¹

theorem columnScale_hyp {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 3) :
    (∃ d > (0 : ℝ), HasDerivAt columnAngle d t) ∧ DifferentiableAt ℝ columnScale t ∧
      0 < columnScale t :=
  ⟨⟨_, by positivity, hasDerivAt_columnAngle t⟩,
    ((hasDerivAt_columnAngle t).cos.inv (cos_columnAngle_pos ht).ne').differentiableAt,
    inv_pos.2 (cos_columnAngle_pos ht)⟩

theorem slideScale_hyp {t : ℝ} (ht : t ∈ slideDomain) :
    (∃ d > (0 : ℝ), HasDerivAt slideAngle d t) ∧ DifferentiableAt ℝ slideScale t ∧
      0 < slideScale t :=
  ⟨hasDerivAt_slideAngle t, (contDiffOn_slideScale.contDiffAt
    (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp), slideScale_pos ht⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The column retracted into its left half is a chart along the core. -/
theorem columnChart_comp_lHalf :
    B.columnChart ∘ Block.tube (fun _ => Block.lHalf) = B.stripMap columnAngle columnScale :=
  funext fun p => congrArg B.coreMap (by
    simp [columnMap, radialMap, halfShear, columnScale, Block.tube, Block.lHalf, Block.app_rect,
      div_eq_mul_inv, mul_comm])

/-- The chart about the rest of the core. -/
def slideChart : ℝ × ℝ × ℝ → B.manifold.carrier :=
  B.stripMap slideAngle slideScale

/-- The figure outside that chart, of colour `a` on the core. -/
def slideRest (a : C) : BordismFigure C B.manifold.carrier :=
  (B.verticals.1 ∪ B.coreArc a (columnAngle '' Icc (5 / 16) (11 / 16)), ∅)

/-- The start graph outside the column together with the right strand is the verticals and the
core outside the column. -/
theorem restFigure_union_high (G : C) :
    (B.restFigure G).1 ∪
        pushPoint B.columnChart '' strandPoints (3 / 4) B.mark.positive B.mark.colour =
      B.verticals.1 ∪
        {z ∈ B.coreRibbon G | z.1 ∉ B.coreSet (columnAngle '' Ioo (-1 : ℝ) 2)} := by
  have hmain := congrArg Prod.fst (B.verticals_sup_core_eq G)
  rw [startRow, columnFigure_id_pair, B.coreFigure_upTube] at hmain
  simp only [Prod.fst_sup, Set.sup_eq_union, Figure.image] at hmain
  change B.verticals.1 ∪ B.coreRibbon G = (B.restFigure G).1 ∪
    pushPoint B.columnChart '' (strandPoints (1 / 4) true G ∪
      strandPoints (3 / 4) B.mark.positive B.mark.colour) at hmain
  rw [image_union] at hmain
  have hlow : ∀ z ∈ pushPoint B.columnChart '' strandPoints (1 / 4) true G,
      z.1 ∈ B.coreSet (columnAngle '' Ioo (-1 : ℝ) 2) := by
    rintro _ ⟨_, ⟨t, ht, a, -, b, -, w, rfl⟩, rfl⟩
    exact ⟨columnAngle t, mem_image_of_mem _ ht, (B.columnChart_low t).symm⟩
  have hvert : ∀ z ∈ B.verticals.1, z.1 ∉ B.coreSet (columnAngle '' Ioo (-1 : ℝ) 2) := by
    intro z hz ⟨θ, _, e⟩
    refine B.fst_mem_verticals hz ⟨Circle.exp θ, ?_⟩
    rw [← e]
    exact B.upTube_exp θ 0
  have hribbon : ∀ z ∈ B.coreRibbon G, z.1 ∈ Canon.coreCircle B.upTube := by
    rintro _ ⟨θ, a, -, b, -, w, rfl⟩
    exact ⟨Circle.exp θ, B.upTube_exp θ 0⟩
  ext z
  constructor
  · rintro (hz | hz)
    · rcases hz.1 with h | h
      · exact Or.inl h
      · rw [B.coreFigure_upTube] at h
        refine Or.inr ⟨h, fun hk => hz.2 ?_⟩
        obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := hk
        exact ⟨(1 / 2, 1 / 4, t), ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, ht⟩,
          (B.columnChart_low t).trans e⟩
    · rcases hmain.ge (Or.inr (Or.inr hz)) with h | h
      · exact Or.inl h
      · obtain ⟨_, ⟨t, ht, a, -, b, -, w, rfl⟩, rfl⟩ := hz
        exact absurd (hribbon _ h) (B.columnLines_core ht).2
  · rintro (hz | ⟨hz, hz'⟩)
    · rcases hmain.le (Or.inl hz) with h | h | h
      exacts [Or.inl h, absurd (hlow _ h) (hvert _ hz), Or.inr h]
    · rcases hmain.le (Or.inr hz) with h | h | h
      exacts [Or.inl h, absurd (hlow _ h) hz', Or.inr h]

/-- **The two figures agree.** -/
theorem slideFigure_eq {G a : C} (π : G ⟶ a) (ι : a ⟶ G) :
    B.restFigure G ⊔ Figure.image (𝓡∂ (2 + 1)) B.columnChart (columnFigure
        ((columnPair π ι).tensor (RibbonDiagramB.id
          (FreeMonoidalCategory.of (B.mark.colour, B.mark.positive))))) =
      B.slideRest a ⊔ Figure.image (𝓡∂ (2 + 1)) B.slideChart (columnFigure (slidePair π ι)) := by
  have hI : ∀ {t : ℝ}, t ∈ Ioo (-1 : ℝ) 2 → t ∈ Ioo (-2 : ℝ) 3 ∧ t ∈ slideDomain := fun ht =>
    ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by linarith [ht.1], by linarith [ht.2]⟩
  have h01 : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → t ∈ Ioo (-1 : ℝ) 2 := fun ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hd : ∀ {F : Figure C}, (∀ z ∈ F.1, z.1 ∈ columnSlab) → ∀ L : Block, ∀ z ∈ F.1,
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.columnChart
        (Block.tube (fun _ => L) z.1) := fun hF L z hz =>
    (B.contMDiffOn_columnChart.contMDiffAt (isOpen_columnRegion.mem_nhds
      (show Block.tube (fun _ => L) z.1 ∈ columnRegion from (hI (hF z hz).2).1))).mdifferentiableAt
        (by simp)
  have hdiff : ∀ L : Block, Differentiable ℝ (Block.tube fun _ => L) := fun L =>
    (Block.contDiff_tube contDiff_const).differentiable (by simp)
  -- the column
  rw [columnFigure_tensor_id, image_sup,
    figureImage_map (hd (F := columnFigure (columnPair π ι)) (fun _ hz => hz.2) _) (hdiff _),
    B.columnChart_comp_lHalf, columnFigure_id_point, map_rHalf_axisPoints]
  rw [B.image_stripMap_columnFigure G _ (fun t ht => (columnScale_hyp (hI ht).1).1)
      (fun t ht => (columnScale_hyp (hI ht).1).2.1) (fun t ht => (columnScale_hyp (hI ht).1).2.2),
    B.image_columnPair (fun t ht => columnScale_hyp (hI (h01 ht)).1)]
  -- the chart about the rest
  rw [slideChart, B.image_stripMap_columnFigure a _ (fun t ht => (slideScale_hyp (hI ht).2).1)
      (fun t ht => (slideScale_hyp (hI ht).2).2.1) (fun t ht => (slideScale_hyp (hI ht).2).2.2),
    B.image_slidePair (fun t ht => slideScale_hyp (hI (h01 ht)).2)]
  have hι : Figure.image (𝓡∂ (2 + 1)) (B.stripPart slideAngle slideScale 0 (1 / 4))
      (RibbonDiagramB.coupon (.of (a, true)) (.of (G, true)) ι).figure =
      Figure.image (𝓡∂ (2 + 1)) (B.stripPart columnAngle columnScale (15 / 16) (1 / 16))
        (RibbonDiagramB.coupon (.of (a, true)) (.of (G, true)) ι).figure := by
    have key : ∀ p : ℝ × ℝ × ℝ, p.2.2 < 3 / 2 →
        B.stripPart slideAngle slideScale 0 (1 / 4) p =
          B.stripPart columnAngle columnScale (15 / 16) (1 / 16) p := fun p hp => by
      have h : 0 + 1 / 4 * p.2.2 ≤ 3 / 8 := by linarith
      refine B.stripMap_congr (congrArg _ ((slideAngle_low h).trans ?_)) ?_
      · ring_nf
      · simp only [slideScale, slideBlend_eq_zero h, columnScale]
        simp only [sub_zero, one_div, zero_div, add_zero]
        ring_nf
    refine figureImage_congr (fun z hz => Filter.eventually_of_mem
      ((isOpen_Iio.preimage (continuous_snd.comp continuous_snd)).mem_nhds
        (show z.1.2.2 < 3 / 2 by linarith [(fst_mem_closedCube _ hz).2.2])) key) fun w hw q =>
      key _ (by linarith [(snd_mem_closedCube _ hw q).2.2])
  have hπ : Figure.image (𝓡∂ (2 + 1)) (B.stripPart slideAngle slideScale (3 / 4) (1 / 4))
      (RibbonDiagramB.coupon (.of (G, true)) (.of (a, true)) π).figure =
      Figure.image (𝓡∂ (2 + 1)) (B.stripPart columnAngle columnScale 0 (1 / 16))
        (RibbonDiagramB.coupon (.of (G, true)) (.of (a, true)) π).figure := by
    have key : ∀ p : ℝ × ℝ × ℝ, -1 / 2 < p.2.2 →
        B.stripPart slideAngle slideScale (3 / 4) (1 / 4) p =
          B.stripPart columnAngle columnScale 0 (1 / 16) p := fun p hp => by
      have h : 5 / 8 ≤ 3 / 4 + 1 / 4 * p.2.2 := by linarith
      refine B.stripMap_congr ?_ ?_
      · rw [slideAngle_high h, Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
        ring_nf
      · simp only [slideScale, slideBlend_eq_one h, columnScale]
        simp only [sub_self, zero_div, zero_add, one_div]
        ring_nf
    refine figureImage_congr (fun z hz => Filter.eventually_of_mem
      ((isOpen_Ioi.preimage (continuous_snd.comp continuous_snd)).mem_nhds
        (show -1 / 2 < z.1.2.2 by linarith [(fst_mem_closedCube _ hz).2.1])) key) fun w hw q =>
      key _ (by linarith [(snd_mem_closedCube _ hw q).2.1])
  rw [hι, hπ]
  -- the ribbons outside the two coupons
  have hG : {z ∈ B.coreRibbon G | z.1 ∉ B.coreSet (columnAngle '' Ioo (-1 : ℝ) 2)} ∪
      B.coreArc G (columnAngle '' Ioc (-1) 0 ∪ columnAngle '' Ico 1 2) =
      B.coreArc G (slideAngle '' Icc (1 / 4) (3 / 4)) := by
    ext z
    simp only [coreArc, ← B.coreSet_slide_G, mem_union, mem_ofPred_eq, Set.mem_sdiff]
    constructor
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      exacts [⟨h, Or.inl ⟨((B.coreArc_univ G).ge h).2, h'⟩⟩, ⟨h, Or.inr h'⟩]
    · rintro ⟨h, ⟨-, h'⟩ | h'⟩
      exacts [Or.inl ⟨h, h'⟩, Or.inr ⟨h, h'⟩]
  have hA : B.coreArc a (columnAngle '' Icc (1 / 16) (15 / 16)) =
      B.coreArc a (columnAngle '' Icc (5 / 16) (11 / 16)) ∪
        B.coreArc a (slideAngle '' Ioc (-1) 0 ∪ slideAngle '' Ico 1 2) := by
    rw [← B.coreArc_union]
    exact B.coreArc_congr a (by rw [B.coreSet_slide_a, ← B.coreSet_union])
  have hcomb := B.restFigure_union_high G
  generalize Figure.image (𝓡∂ (2 + 1)) (B.stripPart columnAngle columnScale 0 (1 / 16))
    (RibbonDiagramB.coupon (.of (G, true)) (.of (a, true)) π).figure = P
  generalize Figure.image (𝓡∂ (2 + 1)) (B.stripPart columnAngle columnScale (15 / 16) (1 / 16))
    (RibbonDiagramB.coupon (.of (a, true)) (.of (G, true)) ι).figure = Q
  have himage : Figure.image (𝓡∂ (2 + 1)) B.columnChart
      (strandPoints (3 / 4) B.mark.positive B.mark.colour, ∅) =
      (pushPoint B.columnChart '' strandPoints (3 / 4) B.mark.positive B.mark.colour, ∅) :=
    Prod.ext rfl (eq_empty_of_forall_notMem fun w hw => hw.elim fun w₀ h => h.1)
  rw [himage]
  generalize pushPoint B.columnChart '' strandPoints (3 / 4) B.mark.positive B.mark.colour = H
    at hcomb ⊢
  have hrest : (B.restFigure G).2 = ∅ := rfl
  refine Prod.ext ?_ ?_
  · simp only [slideRest, Prod.fst_sup, Set.sup_eq_union, hA, ← hG]
    ext z
    simp only [Set.ext_iff, mem_union] at hcomb ⊢
    have := hcomb z
    tauto
  · simp only [slideRest, hrest, Prod.snd_sup, Set.sup_eq_union, empty_union, union_empty]
    exact union_comm _ _

/-- **The core of colour `a` shows a straight strand** in the chart about the rest of it. -/
theorem verticals_sup_core_eq_slide (a : C) :
    B.verticals ⊔ Spanning.coreFigure B.upTube a =
      B.slideRest a ⊔ Figure.image (𝓡∂ (2 + 1)) B.slideChart
        (columnFigure (RibbonDiagramB.id (FreeMonoidalCategory.of (a, true)))) := by
  have hd : ∀ {t : ℝ}, t ∈ Ioo (-1 : ℝ) 2 → t ∈ slideDomain := fun ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [columnFigure_id_point, B.coreFigure_upTube]
  refine Prod.ext ?_ ?_
  · show B.verticals.1 ∪ B.coreRibbon a =
      B.verticals.1 ∪ B.coreArc a _ ∪ pushPoint B.slideChart '' _
    rw [slideChart, B.image_stripMap_axisPoints a (fun t ht => (slideScale_hyp (hd ht)).1)
        (fun t ht => (slideScale_hyp (hd ht)).2.1) (fun t ht => (slideScale_hyp (hd ht)).2.2),
      union_assoc, ← B.coreArc_union, ← B.coreArc_univ a]
    exact congrArg _ (B.coreArc_congr a (by rw [B.coreSet_union, B.coreSet_slide_univ]))
  · show ∅ ∪ ∅ = ∅ ∪ _
    rw [empty_union, empty_union]
    refine (eq_empty_of_forall_notMem fun w hw => ?_).symm
    obtain ⟨w₀, hw₀, -⟩ := hw
    exact hw₀

end BandSurgery

end DGGPR.Spanning

end
