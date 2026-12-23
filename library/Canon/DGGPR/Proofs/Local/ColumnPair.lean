/-
Two parallel strands in a column.
-/
import Canon.DGGPR.Proofs.Local.CubeFamily
import Canon.Lemmas.DGGPR.Operations.Basic

/-!
# Two parallel strands in a column

The straight continuation of a row of two points in the slab of a column is the two segments over
`(1/2, 1/4)` and `(1/2, 3/4)`; a chart carries such a segment onto the ribbon along the image of
the segment when its differential sends the vertical direction forwards along a given direction
and the first coordinate direction to the side of a given framing.

## Main definitions

* `DGGPR.Spanning.strandPoints`.

## Main results

* `DGGPR.Spanning.columnFigure_id_pair`, `DGGPR.Spanning.image_strandPoints`.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe v u

namespace DGGPR.Spanning

variable {C : Type u}

/-- The vertical strand over the point `(1/2, y)` in the slab of the column, of direction `σ` and
colour `c`, framed by the first coordinate direction. -/
def strandPoints (y : ℝ) (σ : Bool) (c : C) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ t ∈ Ioo (-1 : ℝ) 2, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ w : ℝ,
    z = ((1 / 2, y, t), (0, 0, a * outward σ), (b, 0, w), c)}

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The straight continuation of a row of two points is the two strands. -/
theorem columnFigure_id_pair (a a' : C × Bool) :
    columnFigure (RibbonDiagramB.id
        (FreeMonoidalCategory.tensor (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of a'))) =
      (strandPoints (1 / 4) a.2 a.1 ∪ strandPoints (3 / 4) a'.2 a'.1, ∅) := by
  have hd : ∀ (r : ℝ) (p : ℝ × ℝ × ℝ),
      fderiv ℝ (shift r) p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := fun r p => by
    have e : shift r = fun q => q + (0, 0, r) := funext fun q => by simp [shift, Prod.ext_iff]
    rw [e, fderiv_add_const, fderiv_fun_id]
  have hcyl : ∀ z, z ∈ (RibbonDiagramB.boundary (FreeMonoidalCategory.tensor
      (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of a'))).cylinder.1 ↔
      ∃ t ∈ Icc (0 : ℝ) 1, ∃ x > (0 : ℝ), ∃ b > (0 : ℝ), ∃ w : ℝ,
        z = (((1 / 2 : ℝ), (1 / 4 : ℝ), t), (0, 0, x * outward a.2), (b, 0, w), a.1) ∨
        z = (((1 / 2 : ℝ), (3 / 4 : ℝ), t), (0, 0, x * outward a'.2), (b, 0, w), a'.1) :=
    fun z => by
      constructor
      · rintro ⟨p, hp, t, ht, x, hx, b, hb, w, rfl⟩
        refine ⟨t, ht, x, hx, b, hb, w, ?_⟩
        rcases hp with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
        · left
          norm_num [Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect, Prod.ext_iff]
        · right
          norm_num [Boundary.movePt, Block.rHalf, Block.app_rect, Block.lin_rect, Prod.ext_iff]
      · rintro ⟨t, ht, x, hx, b, hb, w, rfl | rfl⟩
        · exact ⟨_, Or.inl ⟨_, rfl, rfl⟩, t, ht, x, hx, b, hb, w,
            by norm_num [Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect,
                Prod.ext_iff]⟩
        · exact ⟨_, Or.inr ⟨_, rfl, rfl⟩, t, ht, x, hx, b, hb, w,
            by norm_num [Boundary.movePt, Block.rHalf, Block.app_rect, Block.lin_rect,
                Prod.ext_iff]⟩
  have hslab : ∀ y t : ℝ, y ∈ Icc (0 : ℝ) 1 →
      ((((1 / 2 : ℝ), y, t) : ℝ × ℝ × ℝ) ∈ columnSlab ↔ t ∈ Ioo (-1 : ℝ) 2) := fun y t hy =>
    ⟨fun h => h.2, fun h => ⟨⟨⟨by norm_num, by norm_num⟩, hy⟩, h⟩⟩
  refine Prod.ext (Set.ext fun z => ?_) rfl
  simp only [columnFigure, RibbonDiagramB.figure, mem_ofPred_eq, mem_union, Figure.map, mem_image,
    hcyl, hd, ContinuousLinearMap.id_apply, strandPoints]
  constructor
  · rintro ⟨(⟨_, ⟨t, -, x, hx, b, hb, w, rfl | rfl⟩, rfl⟩ |
      ⟨t, -, x, hx, b, hb, w, rfl | rfl⟩) | ⟨_, ⟨t, -, x, hx, b, hb, w, rfl | rfl⟩, rfl⟩, hz⟩
    all_goals first
      | exact .inl ⟨_, hz.2, x, hx, b, hb, w, rfl⟩
      | exact .inr ⟨_, hz.2, x, hx, b, hb, w, rfl⟩
  · have glue : ∀ (y t x b w : ℝ) (d : C × Bool), y = 1 / 4 ∧ d = a ∨ y = 3 / 4 ∧ d = a' →
        0 < x → 0 < b → t ∈ Ioo (-1 : ℝ) 2 →
        ((((1 / 2 : ℝ), y, t), (0, 0, x * outward d.2), (b, 0, w), d.1) :
          (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) ∈
          (columnFigure (RibbonDiagramB.id (FreeMonoidalCategory.tensor
            (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of a')))).1 := by
      intro y t x b w d hyd hx hb ht
      have hin : ∀ r ∈ Icc (0 : ℝ) 1, ((((1 / 2 : ℝ), y, r), (0, 0, x * outward d.2), (b, 0, w),
          d.1) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) ∈
          (RibbonDiagramB.boundary (FreeMonoidalCategory.tensor
            (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of a'))).cylinder.1 := fun r hr =>
        (hcyl _).2 ⟨r, hr, x, hx, b, hb, w, by
          rcases hyd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [.inl rfl, .inr rfl]⟩
      refine ⟨?_, (hslab y t (by rcases hyd with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num)).2 ht⟩
      obtain ⟨h₁, h₂⟩ := ht
      rcases le_or_gt t 0 with h | h
      · exact .inl (.inl ⟨_, hin (t + 1) ⟨by linarith, by linarith⟩, by simp [hd, shift]⟩)
      · rcases le_or_gt t 1 with h' | h'
        · exact .inl (.inr (hin t ⟨h.le, h'⟩))
        · exact .inr ⟨_, hin (t - 1) ⟨by linarith, by linarith⟩, by simp [hd, shift]⟩
    rintro (⟨t, ht, x, hx, b, hb, w, rfl⟩ | ⟨t, ht, x, hx, b, hb, w, rfl⟩)
    · have := glue _ t x b w a (.inl ⟨rfl, rfl⟩) hx hb ht
      simpa only [columnFigure, RibbonDiagramB.figure, mem_ofPred_eq, mem_union, Figure.map,
        mem_image, hcyl, hd, ContinuousLinearMap.id_apply] using this
    · have := glue _ t x b w a' (.inr ⟨rfl, rfl⟩) hx hb ht
      simpa only [columnFigure, RibbonDiagramB.figure, mem_ofPred_eq, mem_union, Figure.map,
        mem_image, hcyl, hd, ContinuousLinearMap.id_apply] using this

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- **The image of a strand.** -/
theorem image_strandPoints {φ : ℝ × ℝ × ℝ → X} {y : ℝ} {σ : Bool} (c : C)
    (T N : ℝ → EuclideanSpace ℝ (Fin (2 + 1)))
    (hT : ∀ t ∈ Ioo (-1 : ℝ) 2, ∃ d > (0 : ℝ),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (1 / 2, y, t) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) = d • T t)
    (hN : ∀ t ∈ Ioo (-1 : ℝ) 2, ∃ d > (0 : ℝ), ∃ e : ℝ,
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (1 / 2, y, t) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) =
        d • N t + e • T t) :
    pushPoint φ '' strandPoints y σ c = {z | ∃ t ∈ Ioo (-1 : ℝ) 2, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ),
      ∃ w : ℝ, z = ⟨φ (1 / 2, y, t), (a * outward σ) • T t, b • N t + w • T t, c⟩} := by
  have key : ∀ t ∈ Ioo (-1 : ℝ) 2, ∃ d > (0 : ℝ), ∃ d' > (0 : ℝ), ∃ e : ℝ, ∀ a b w : ℝ,
      pushPoint φ (((1 / 2 : ℝ), y, t), (0, 0, a), (b, 0, w), c) =
        ⟨φ (1 / 2, y, t), (a * d) • T t, (b * d') • N t + (b * e + w * d) • T t, c⟩ := by
    intro t ht
    obtain ⟨d, hd, h1⟩ := hT t ht
    obtain ⟨d', hd', e, h2⟩ := hN t ht
    refine ⟨d, hd, d', hd', e, fun a b w => ?_⟩
    set L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (1 / 2, y, t) with hL
    have h1' : L (0, 0, 1) = d • T t := h1
    have h2' : L (1, 0, 0) = d' • N t + e • T t := h2
    refine figurePoint_ext rfl ?_ ?_ _
    · show L (0, 0, a) = _
      rw [show ((0 : ℝ), (0 : ℝ), a) = a • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp, map_smul, h1',
        smul_smul]
    · show L (b, 0, w) = _
      rw [show (b, (0 : ℝ), w) = b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
        w • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp, map_add, map_smul, map_smul, h1', h2', smul_add,
        smul_smul, smul_smul, smul_smul, add_smul, add_assoc]
  ext z
  constructor
  · rintro ⟨_, ⟨t, ht, a, ha, b, hb, w, rfl⟩, rfl⟩
    obtain ⟨d, hd, d', hd', e, h⟩ := key t ht
    exact ⟨t, ht, a * d, mul_pos ha hd, b * d', mul_pos hb hd', b * e + w * d,
      by rw [h, mul_right_comm a]⟩
  · rintro ⟨t, ht, a, ha, b, hb, w, rfl⟩
    obtain ⟨d, hd, d', hd', e, h⟩ := key t ht
    refine ⟨_, ⟨t, ht, a / d, div_pos ha hd, b / d', div_pos hb hd', (w - b / d' * e) / d,
      rfl⟩, ?_⟩
    rw [h]
    refine figurePoint_ext rfl (congrArg (· • T t) (by field_simp)) ?_ _
    rw [div_mul_cancel₀ _ hd'.ne', div_mul_cancel₀ _ hd.ne', add_sub_cancel]

end DGGPR.Spanning

end
