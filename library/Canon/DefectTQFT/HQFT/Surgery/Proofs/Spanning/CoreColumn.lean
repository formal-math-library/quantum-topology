/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DGGPR.Proofs.Local.RowExistence
import Canon.DGGPR.Proofs.Local.VariationExistence
import Canon.Homfly.GraphBasis.Proofs.Manifold.SurgeryStep

/-!
# A thin column about the core of a tube

The left half of the column of a trade is a column about the core alone.  A coupon in it and the
strand beside it together are the coupon on the first of two strands in the column of the trade.

## Main definitions

* `ShortProofs.SurgeryHQFT.leftHalf`: the retraction of space onto the left half of a column.
* `ShortProofs.SurgeryHQFT.coreColumn`: the column about the core.

## Main results

* `ShortProofs.SurgeryHQFT.mem_coreColumn_iff`: it shows one strand, the core.
* `ShortProofs.SurgeryHQFT.columnFigure_tensor_id`: an expression beside a strand.
-/

open scoped Manifold ContDiff Topology Real
open BordismB CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set Function
open SkeinStructure.GraphBasis
open DGGPR.Spanning (strandPoints axisPoints columnFigure columnSlab column)

noncomputable section

universe v u

namespace ShortProofs.SurgeryHQFT

/-- The retraction of space onto the left half of a column. -/
def leftHalf : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

/-- The retraction in coordinates. -/
theorem leftHalf_apply (p : ℝ × ℝ × ℝ) : leftHalf p = (p.1, p.2.1 / 2, p.2.2) := by
  simp [leftHalf, div_eq_inv_mul]

/-- The retraction keeps the slab. -/
theorem leftHalf_mem_columnSlab {p : ℝ × ℝ × ℝ} (hp : p ∈ columnSlab) :
    leftHalf p ∈ columnSlab := by
  obtain ⟨⟨hx, hy, hy'⟩, ht⟩ := hp
  rw [leftHalf_apply]
  exact ⟨⟨hx, div_nonneg hy zero_le_two, by linarith⟩, ht⟩

/-- The retraction keeps the domain of the chart of a trade. -/
theorem leftHalf_mem_tradeDomain {p : ℝ × ℝ × ℝ} (hp : p ∈ tradeDomain) :
    leftHalf p ∈ tradeDomain := by
  obtain ⟨hx, ⟨hy, hy'⟩, ht⟩ := hp
  rw [leftHalf_apply]
  exact ⟨hx, ⟨by linarith, by linarith⟩, ht⟩

section Figures

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **An expression beside a strand** in the column is the expression in the left half and the
strand on the right line. -/
theorem columnFigure_tensor_id {a b : C × Bool}
    (E : RibbonDiagramB C (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of a))
    (F : Diagram (RibbonDiagramB.point a) (RibbonDiagramB.point a)) (hF : F.figure = E.figure) :
    columnFigure (E.tensor (RibbonDiagramB.id (FreeMonoidalCategory.of b))) =
      (columnFigure E).map leftHalf ⊔ (strandPoints (3 / 4) b.2 b.1, ∅) := by
  have hd : ∀ (r : ℝ) (p : ℝ × ℝ × ℝ),
      fderiv ℝ (DGGPR.Spanning.shift r) p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := fun r p => by
    have e : DGGPR.Spanning.shift r = fun q => q + (0, 0, r) :=
      funext fun q => by simp [DGGPR.Spanning.shift, Prod.ext_iff]
    rw [e, fderiv_add_const, fderiv_fun_id]
  have htube : Block.tube (fun _ => Block.lHalf) = ⇑leftHalf := funext fun p => by
    simp [Block.tube, Block.lHalf, Block.app_rect, leftHalf_apply, div_eq_inv_mul]
  have hcyl : ∀ z, z ∈ (RibbonDiagramB.boundary (FreeMonoidalCategory.tensor
      (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of b))).cylinder.1 ↔
      ∃ t ∈ Icc (0 : ℝ) 1, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
        z = (((1 / 2 : ℝ), (1 / 4 : ℝ), t), (0, 0, x * outward a.2), (y, 0, w), a.1) ∨
        z = (((1 / 2 : ℝ), (3 / 4 : ℝ), t), (0, 0, x * outward b.2), (y, 0, w), b.1) :=
    fun z => by
      constructor
      · rintro ⟨p, hp, t, ht, x, hx, y, hy, w, rfl⟩
        refine ⟨t, ht, x, hx, y, hy, w, ?_⟩
        rcases hp with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
        · left
          norm_num [Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect, Prod.ext_iff]
        · right
          norm_num [Boundary.movePt, Block.rHalf, Block.app_rect, Block.lin_rect, Prod.ext_iff]
      · rintro ⟨t, ht, x, hx, y, hy, w, rfl | rfl⟩
        · exact ⟨_, Or.inl ⟨_, rfl, rfl⟩, t, ht, x, hx, y, hy, w,
            by norm_num [Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect,
                Prod.ext_iff]⟩
        · exact ⟨_, Or.inr ⟨_, rfl, rfl⟩, t, ht, x, hx, y, hy, w,
            by norm_num [Boundary.movePt, Block.rHalf, Block.app_rect, Block.lin_rect,
                Prod.ext_iff]⟩
  have hright : ∀ z, z ∈ ((RibbonDiagramB.id (FreeMonoidalCategory.of b) :
      RibbonDiagramB C _ _).figure.map (Block.tube fun _ => Block.rHalf)).1 ↔
      ∃ t ∈ Icc (0 : ℝ) 1, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
        z = (((1 / 2 : ℝ), (3 / 4 : ℝ), t), (0, 0, x * outward b.2), (y, 0, w), b.1) := by
    have hR : Block.tube (fun _ => Block.rHalf) =
        fun p => leftHalf p + ((0 : ℝ), (1 / 2 : ℝ), (0 : ℝ)) := funext fun p => by
      simp [Block.tube, Block.rHalf, Block.app_rect, leftHalf_apply, Prod.ext_iff]
      ring
    intro z
    simp only [Figure.map, RibbonDiagramB.figure, hR, fderiv_add_const, leftHalf.fderiv]
    constructor
    · rintro ⟨_, hw, rfl⟩
      obtain ⟨p, rfl : p = _, t, ht, x, hx, y, hy, w, rfl⟩ := hw
      exact ⟨t, ht, x, hx, y, hy, w, by norm_num [leftHalf_apply]⟩
    · rintro ⟨t, ht, x, hx, y, hy, w, rfl⟩
      exact ⟨_, ⟨_, rfl, t, ht, x, hx, y, hy, w, rfl⟩, by norm_num [leftHalf_apply]⟩
  rw [DGGPR.Spanning.columnFigure_point E F hF]
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · have hslab : ∀ y t : ℝ, y ∈ Icc (0 : ℝ) 1 → t ∈ Ioo (-1 : ℝ) 2 →
        ((1 / 2 : ℝ), y, t) ∈ columnSlab := fun y t hy ht =>
      ⟨⟨⟨by norm_num, by norm_num⟩, hy⟩, ht⟩
    have hmap : ∀ (S : Figure C) w, w ∈ (S.map (Block.tube fun _ => Block.lHalf)).1 ↔
        ∃ v ∈ S.1, (leftHalf v.1, leftHalf v.2.1, leftHalf v.2.2.1, v.2.2.2) = w := fun S w => by
      rw [htube]
      simp only [Figure.map, leftHalf.fderiv, mem_image]
    have hshift : ∀ (r : ℝ) w, w ∈ ((RibbonDiagramB.boundary (FreeMonoidalCategory.tensor
        (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of b))).cylinder.map
          (DGGPR.Spanning.shift r)).1 ↔ ∃ t ∈ Icc (0 : ℝ) 1, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ),
        ∃ u : ℝ,
          w = (((1 / 2 : ℝ), (1 / 4 : ℝ), t + r), (0, 0, x * outward a.2), (y, 0, u), a.1) ∨
          w = (((1 / 2 : ℝ), (3 / 4 : ℝ), t + r), (0, 0, x * outward b.2), (y, 0, u), b.1) := by
      intro r w
      simp only [Figure.map, hd, ContinuousLinearMap.id_apply, mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨t, ht, x, hx, y, hy, u, rfl | rfl⟩ := (hcyl v).1 hv
        · exact ⟨t, ht, x, hx, y, hy, u, Or.inl rfl⟩
        · exact ⟨t, ht, x, hx, y, hy, u, Or.inr rfl⟩
      · rintro ⟨t, ht, x, hx, y, hy, u, rfl | rfl⟩
        · exact ⟨_, (hcyl _).2 ⟨t, ht, x, hx, y, hy, u, Or.inl rfl⟩, rfl⟩
        · exact ⟨_, (hcyl _).2 ⟨t, ht, x, hx, y, hy, u, Or.inr rfl⟩, rfl⟩
    constructor
    · rintro ⟨(h | h | h) | h, hz⟩
      · obtain ⟨t, ht, x, hx, y, hy, w, rfl | rfl⟩ := (hshift _ _).1 h
        · exact Or.inl ⟨_, Or.inl ⟨t + -1, Or.inl ⟨hz.2.1, by linarith [ht.2]⟩, x, hx, y, hy, w,
            rfl⟩, by norm_num [leftHalf_apply]⟩
        · exact Or.inr ⟨_, hz.2, x, hx, y, hy, w, rfl⟩
      · obtain ⟨v, hv, rfl⟩ := (hmap _ z).1 h
        exact Or.inl ⟨v, Or.inr (hF ▸ hv), by simp only [leftHalf.fderiv]⟩
      · obtain ⟨t, ht, x, hx, y, hy, w, rfl⟩ := (hright z).1 h
        exact Or.inr ⟨_, hz.2, x, hx, y, hy, w, rfl⟩
      · obtain ⟨t, ht, x, hx, y, hy, w, rfl | rfl⟩ := (hshift _ _).1 h
        · exact Or.inl ⟨_, Or.inl ⟨t + 1, Or.inr ⟨by linarith [ht.1], hz.2.2⟩, x, hx, y, hy, w,
            rfl⟩, by norm_num [leftHalf_apply]⟩
        · exact Or.inr ⟨_, hz.2, x, hx, y, hy, w, rfl⟩
    · rintro (⟨v, hv, rfl⟩ | ⟨t, ht, x, hx, y, hy, w, rfl⟩)
      · simp only [leftHalf.fderiv]
        rcases hv with ⟨t, ht | ht, x, hx, y, hy, w, rfl⟩ | hv
        · refine ⟨Or.inl (Or.inl ((hshift _ _).2 ⟨t + 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
            x, hx, y, hy, w, Or.inl (by norm_num [leftHalf_apply])⟩)), leftHalf_mem_columnSlab ?_⟩
          exact hslab _ _ ⟨by norm_num, by norm_num⟩ ⟨ht.1, by linarith [ht.2]⟩
        · refine ⟨Or.inr ((hshift _ _).2 ⟨t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
            x, hx, y, hy, w, Or.inl (by norm_num [leftHalf_apply])⟩), leftHalf_mem_columnSlab ?_⟩
          exact hslab _ _ ⟨by norm_num, by norm_num⟩ ⟨by linarith [ht.1], ht.2⟩
        · refine ⟨Or.inl (Or.inr (Or.inl ((hmap _ _).2 ⟨v, hF ▸ hv, rfl⟩))),
            leftHalf_mem_columnSlab ?_⟩
          obtain ⟨r, s, hs, -, -, -, -, -, rfl⟩ := hv
          exact DGGPR.Spanning.closedCube_subset_columnSlab
            (DGGPR.Spanning.mem_closedCube_of_mem_figure F (F.strand_mem_support r hs)).1
      · refine ⟨?_, hslab _ _ ⟨by norm_num, by norm_num⟩ ht⟩
        obtain ⟨h₁, h₂⟩ := ht
        rcases le_or_gt t 0 with h | h
        · exact Or.inl (Or.inl ((hshift _ _).2 ⟨t + 1, ⟨by linarith, by linarith⟩, x, hx, y, hy,
            w, Or.inr (by simp)⟩))
        · rcases le_or_gt t 1 with h' | h'
          · exact Or.inl (Or.inr (Or.inr ((hright _).2 ⟨t, ⟨h.le, h'⟩, x, hx, y, hy, w, rfl⟩)))
          · exact Or.inr ((hshift _ _).2 ⟨t - 1, ⟨by linarith, by linarith⟩, x, hx, y, hy,
              w, Or.inr (by simp)⟩)
  · show (E.figure.map (Block.tube fun _ => Block.lHalf)).2 ∪
        (fun w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C =>
          (Block.tube (fun _ => Block.rHalf) ∘ w.1, w.2)) '' ∅ =
      (fun w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C => (leftHalf ∘ w.1, w.2)) '' F.figure.2 ∪ ∅
    rw [htube, hF, image_empty]
    rfl

end Figures

section Chart

variable {M N : ClosedOrientedManifold 2} {V : BordismB M N} {τ : Circle × ℂ → V.toOther.carrier}
  {r : ℝ}

/-- The chart of the column about the core. -/
def coreColumn (τ : Circle × ℂ → V.toOther.carrier) (r : ℝ) : ℝ × ℝ × ℝ → V.carrier :=
  tradeColumn τ r ∘ leftHalf

variable (hτ : Canon.IsOrientedTube V.toOther.orientation (Canon.coreCircle τ) τ)
include hτ

/-- The chart is smooth. -/
theorem contMDiff_coreColumn : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (coreColumn τ r) :=
  (contMDiff_tradeColumn hτ).comp leftHalf.contDiff.contMDiff

/-- The chart preserves the orientations. -/
theorem preservesAt_coreColumn (hr : r ≠ 0) (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      V.orientation (coreColumn τ r) p := by
  refine (preservesAt_tradeColumn hτ hr _).comp (preservesAt_space_of_det3_pos ?_)
    ((contMDiff_tradeColumn hτ).mdifferentiableAt (by simp))
    leftHalf.differentiableAt.mdifferentiableAt
  rw [leftHalf.fderiv]
  simp [leftHalf_apply, det3]

/-- The chart is injective. -/
theorem injOn_coreColumn (hr : r ≠ 0) : InjOn (coreColumn τ r) tradeDomain := fun p hp q hq e => by
  have h := injOn_tradeColumn hτ hr (leftHalf_mem_tradeDomain hp) (leftHalf_mem_tradeDomain hq) e
  simp only [leftHalf_apply, Prod.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext (by linarith [h.2.1]) h.2.2)

/-- The left line of the column of a trade is on the core, the right one is off it. -/
theorem tradeColumn_mem_coreSet_iff (hr : r ≠ 0) (y t : ℝ) :
    tradeColumn τ r (1 / 2, y, t) ∈ coreSet τ ↔ y = 1 / 4 := by
  rw [tradeColumn, loopMap, tubeCoord_mem_coreSet_iff hτ, Prod.ext_iff]
  simp only [Prod.fst_zero, Prod.snd_zero, div_eq_zero_iff, mul_eq_zero, hr,
    false_or, OfNat.ofNat_ne_zero, or_false]
  constructor
  · rintro ⟨-, h⟩
    linarith
  · rintro rfl
    norm_num

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A figure in the column about the core is one in the left half of the column of a trade. -/
theorem image_map_leftHalf (F : Figure C) :
    Figure.image (𝓡∂ (2 + 1)) (tradeColumn τ r) (F.map leftHalf) =
      Figure.image (𝓡∂ (2 + 1)) (coreColumn τ r) F :=
  DGGPR.Spanning.figureImage_map
    (fun _ _ => (contMDiff_tradeColumn hτ).mdifferentiableAt (by simp)) leftHalf.differentiable

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The axis of the column about the core is the left line of the column of a trade. -/
theorem image_axisPoints (G : C) :
    pushPoint (coreColumn τ r) '' axisPoints (G, true) (Ioo (-1) 2) =
      pushPoint (tradeColumn τ r) '' strandPoints (1 / 4) true G := by
  have e : strandPoints (1 / 4) true G =
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
        (leftHalf z.1, leftHalf z.2.1, leftHalf z.2.2.1, z.2.2.2)) ''
          axisPoints (G, true) (Ioo (-1) 2) := by
    ext z
    constructor
    · rintro ⟨t, ht, a, ha, b, hb, w, rfl⟩
      exact ⟨_, ⟨t, ht, a, ha, b, hb, w, rfl⟩, by norm_num [leftHalf_apply]⟩
    · rintro ⟨_, ⟨t, ht, a, ha, b, hb, w, rfl⟩, rfl⟩
      exact ⟨t, ht, a, ha, b, hb, w, by norm_num [leftHalf_apply]⟩
  rw [e, image_image]
  refine image_congr fun z _ => ?_
  rw [coreColumn, DGGPR.pushPoint_comp z
    ((contMDiff_tradeColumn hτ).mdifferentiableAt (by simp)) leftHalf.differentiableAt,
    leftHalf.fderiv]

/-- **The column about the core shows the core.** -/
theorem mem_coreColumn_iff (hr : 0 < r) (G : C)
    (z : Σ x : V.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :
    (z ∈ (DGGPR.Spanning.coreFigure (fun q => V.toOtherPoint.symm (τ q)) G).1 ∧
      z.1 ∈ coreColumn τ r '' columnSlab) ↔
      z ∈ (Figure.image (𝓡∂ (2 + 1)) (coreColumn τ r)
        (columnFigure (RibbonDiagramB.id (FreeMonoidalCategory.of (G, true))))).1 := by
  have hR : (Figure.image (𝓡∂ (2 + 1)) (coreColumn τ r)
      (columnFigure (RibbonDiagramB.id (FreeMonoidalCategory.of (G, true))))).1 =
      pushPoint (tradeColumn τ r) '' strandPoints (1 / 4) true G := by
    rw [DGGPR.Spanning.columnFigure_id_point, ← image_axisPoints hτ]
    rfl
  have hiff := mem_tradeColumn_iff hτ hr G G z
  rw [DGGPR.Spanning.columnFigure_id_pair] at hiff
  rw [hR]
  constructor
  · rintro ⟨hz, p, hp, e⟩
    have hp' := leftHalf_mem_columnSlab hp
    obtain ⟨w, hw | hw, rfl⟩ := hiff.1 ⟨Or.inl hz, leftHalf p, hp', e⟩
    · exact ⟨w, hw, rfl⟩
    · obtain ⟨t, ht, a, -, b, -, c, rfl⟩ := hw
      have hdom : ∀ {q : ℝ × ℝ × ℝ}, q ∈ columnSlab → q ∈ tradeDomain := fun h =>
        column_subset_tradeDomain (DGGPR.Spanning.columnSlab_subset_column h)
      have h := injOn_tradeColumn hτ hr.ne' (hdom hp') (hdom (⟨⟨⟨by norm_num, by norm_num⟩,
        by norm_num, by norm_num⟩, ht⟩ : ((1 / 2 : ℝ), (3 / 4 : ℝ), t) ∈ columnSlab)) e
      simp only [leftHalf_apply, Prod.mk.injEq] at h
      linarith [h.2.1, hp.1.2.2]
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨h1 | h1, -⟩ := hiff.2 ⟨w, Or.inl hw, rfl⟩
    · obtain ⟨t, ht, a, -, b, -, c, rfl⟩ := hw
      refine ⟨h1, ((1 / 2 : ℝ), (1 / 2 : ℝ), t),
        ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, ht⟩, ?_⟩
      show tradeColumn τ r (leftHalf _) = _
      rw [leftHalf_apply]
      norm_num
      rfl
    · obtain ⟨w', hw', e⟩ := h1
      obtain ⟨t, ht, a, -, b, -, c, rfl⟩ := hw
      have hwB := loopExpr_mem_openCube G hw'
      have e' : loopMap τ r w'.1 = tradeColumn τ r (1 / 2, 1 / 4, t) := congrArg Sigma.fst e
      have hm := (tradeColumn_mem_coreSet_iff hτ hr.ne' (1 / 4) t).2 rfl
      rw [← e', loopMap, tubeCoord_mem_coreSet_iff hτ] at hm
      have h0 := congrArg Prod.snd hm
      simp only [Prod.snd_zero] at h0
      nlinarith [hwB.1.2.1]

end Chart

end ShortProofs.SurgeryHQFT

end
