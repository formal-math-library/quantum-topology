/-
Figures of expressions of one strand, shown along the core.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Span.Strip
import Canon.Lemmas.RibbonDiagram.UprightFigure
import Canon.Lemmas.RibbonGraph.StackLaws

/-!
# Expressions along the core

A composite shown by a chart is its two factors shown by the chart after the retractions of the
cube onto the halves, and beside a straight strand an expression fills the left half.

## Main results

* `DGGPR.Spanning.image_comp_figure`.
* `DGGPR.Spanning.columnFigure_tensor_id`.
* `DGGPR.Spanning.BandSurgery.image_stripMap_comp`,
  `DGGPR.Spanning.BandSurgery.image_stripMap_columnFigure`.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set Function BordismB Filter

noncomputable section

universe v u

namespace DGGPR.Spanning

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of two figures together is the two images. -/
theorem image_sup (φ : ℝ × ℝ × ℝ → X) (F G : Figure C) :
    Figure.image (𝓡∂ (2 + 1)) φ (F ⊔ G) =
      Figure.image (𝓡∂ (2 + 1)) φ F ⊔ Figure.image (𝓡∂ (2 + 1)) φ G := by
  refine Prod.ext (image_union _ _ _) (Set.ext fun w => ?_)
  constructor
  · rintro ⟨w₀, hw₀ | hw₀, h⟩
    exacts [Or.inl ⟨w₀, hw₀, h⟩, Or.inr ⟨w₀, hw₀, h⟩]
  · rintro (⟨w₀, hw₀, h⟩ | ⟨w₀, hw₀, h⟩)
    exacts [⟨w₀, Or.inl hw₀, h⟩, ⟨w₀, Or.inr hw₀, h⟩]

/-- The ribbons of an expression lie over the square, at heights between `0` and `1`. -/
theorem fst_mem_closedCube {Y Y' : FreeMonoidalCategory (C × Bool)} (E : RibbonDiagramB C Y Y')
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ E.figure.1) :
    z.1 ∈ closedCube := by
  obtain ⟨D, hD⟩ := RibbonDiagramB.isDrawn E
  rw [← hD] at hz
  have h := D.mem_openSquare_and_mem_Icc_of_mem_support (D.fst_mem_support_of_mem_figure hz)
  exact ⟨⟨Ioo_subset_Icc_self h.1.1, Ioo_subset_Icc_self h.1.2⟩, h.2⟩

/-- The squares of an expression lie in the closed cube. -/
theorem snd_mem_closedCube {Y Y' : FreeMonoidalCategory (C × Bool)} (E : RibbonDiagramB C Y Y')
    {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C} (hw : w ∈ E.figure.2) (q : unitSquare) :
    w.1 q ∈ closedCube := by
  obtain ⟨D, hD⟩ := RibbonDiagramB.isDrawn E
  rw [← hD] at hw
  obtain ⟨c, rfl⟩ := hw
  have h := D.plaque_mem_openCube c q.1 q.2
  exact ⟨⟨Ioo_subset_Icc_self h.1.1, Ioo_subset_Icc_self h.1.2⟩, Ioo_subset_Icc_self h.2⟩

/-- **A composite shown by a chart**, half by half. -/
theorem image_comp_figure {Y₁ Y₂ Y₃ : FreeMonoidalCategory (C × Bool)}
    {φ : ℝ × ℝ × ℝ → X} (f : RibbonDiagramB C Y₁ Y₂) (g : RibbonDiagramB C Y₂ Y₃)
    (hφ : ∀ p : ℝ × ℝ × ℝ, p.2.2 ∈ Icc (0 : ℝ) 1 →
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ p) :
    Figure.image (𝓡∂ (2 + 1)) φ (f.comp g).figure =
      Figure.image (𝓡∂ (2 + 1)) (φ ∘ squeeze false) f.figure ⊔
        Figure.image (𝓡∂ (2 + 1)) (φ ∘ squeeze true) g.figure := by
  show Figure.image (𝓡∂ (2 + 1)) φ (f.figure.map (squeeze false) ⊔ g.figure.map (squeeze true)) = _
  rw [image_sup, figureImage_map (fun z hz => hφ _ ?_)
      ((contDiff_squeeze false).differentiable (by simp)),
    figureImage_map (fun z hz => hφ _ ?_) ((contDiff_squeeze true).differentiable (by simp))]
  · have h := (fst_mem_closedCube g hz).2
    simp only [squeeze, level, mem_Icc, if_true] at h ⊢
    constructor <;> linarith [h.1, h.2]
  · have h := (fst_mem_closedCube f hz).2
    simp only [squeeze, level, mem_Icc] at h ⊢
    constructor <;> norm_num <;> linarith [h.1, h.2]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The axis retracted into the right half. -/
theorem map_rHalf_axisPoints (b : C × Bool) :
    Figure.map (Block.tube fun _ => Block.rHalf) (axisPoints b (Ioo (-1) 2), ∅) =
      (strandPoints (3 / 4) b.2 b.1, ∅) := by
  show Figure.map (Block.tube fun _ => Block.rect 0 1 (1 / 2) (1 / 2))
    (axisPoints b (Ioo (-1) 2), ∅) = _
  rw [Figure.map_tube_rect]
  refine Prod.ext (Set.ext fun z => ?_) (Set.image_empty _)
  constructor
  · rintro ⟨_, ⟨t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    exact ⟨t, ht, x, hx, y, hy, w, by norm_num⟩
  · rintro ⟨t, ht, x, hx, y, hy, w, rfl⟩
    exact ⟨_, ⟨t, ht, x, hx, y, hy, w, rfl⟩, by norm_num⟩

/-- A figure of the column retracted into a half of the square stays in the slab. -/
theorem mem_columnSlab_tube_iff {b : ℝ} (hb : b ∈ Icc (0 : ℝ) (1 / 2)) {p : ℝ × ℝ × ℝ}
    (hp : (p.1, p.2.1) ∈ unitSquare) :
    ((p.1, b + p.2.1 / 2, p.2.2) : ℝ × ℝ × ℝ) ∈ columnSlab ↔ p ∈ columnSlab :=
  ⟨fun h => ⟨hp, h.2⟩, fun h => ⟨⟨hp.1,
    by linarith [hp.2.1, hb.1], by linarith [hp.2.2, hb.2]⟩, h.2⟩⟩

/-- The translations commute with the retraction into a half of the square. -/
theorem shift_comp_tube (e : ℝ) (L : Block) :
    shift e ∘ Block.tube (fun _ => L) = Block.tube (fun _ => L) ∘ shift e :=
  funext fun p => by simp [shift, Block.tube]

/-- **An expression beside a straight strand** fills the left half of the column. -/
theorem columnFigure_tensor_id (a b : C × Bool)
    (E : RibbonDiagramB C (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of a)) :
    columnFigure (E.tensor (RibbonDiagramB.id (FreeMonoidalCategory.of b))) =
      (columnFigure E).map (Block.tube fun _ => Block.lHalf) ⊔
        (columnFigure (RibbonDiagramB.id (FreeMonoidalCategory.of b))).map
          (Block.tube fun _ => Block.rHalf) := by
  set l : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := Block.tube fun _ => Block.lHalf
  set r : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := Block.tube fun _ => Block.rHalf
  set A : Boundary C := RibbonDiagramB.boundary (FreeMonoidalCategory.of a)
  set B : Boundary C := RibbonDiagramB.boundary (FreeMonoidalCategory.of b)
  have hl : Differentiable ℝ l := (Block.contDiff_tube contDiff_const).differentiable (by simp)
  have hr : Differentiable ℝ r := (Block.contDiff_tube contDiff_const).differentiable (by simp)
  have hsh : ∀ e, Differentiable ℝ (shift e) := fun e => by unfold shift; fun_prop
  have hcyl : ∀ e, (A.tensor B).cylinder.map (shift e) =
      (A.cylinder.map (shift e)).map l ⊔ (B.cylinder.map (shift e)).map r := fun e => by
    rw [Boundary.cylinder_eq_iSup ![A, B] ![Block.lHalf, Block.rHalf]
      (Boundary.tensor_pts_eq_iUnion A B), iSup_fin_two, Figure.map_map (hsh e) hl,
      Figure.map_map (hsh e) hr, ← shift_comp_tube, ← shift_comp_tube,
      ← Figure.map_map hl (hsh e), ← Figure.map_map hr (hsh e), ← RibbonGraphB.Figure.map_sup]
    rfl
  have hsq : ∀ {c : C × Bool} (F : RibbonDiagramB C (FreeMonoidalCategory.of c)
      (FreeMonoidalCategory.of c)) {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C},
      z ∈ ((RibbonDiagramB.boundary (FreeMonoidalCategory.of c)).cylinder.map (shift (-1))).1 ∪
        F.figure.1 ∪ ((RibbonDiagramB.boundary (FreeMonoidalCategory.of c)).cylinder.map
          (shift 1)).1 → (z.1.1, z.1.2.1) ∈ unitSquare := by
    intro c F z hz
    rw [shift_cylinder_point, shift_cylinder_point] at hz
    rcases hz with (⟨t, -, x, -, y, -, w, rfl⟩ | hz) | ⟨t, -, x, -, y, -, w, rfl⟩
    · exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
    · exact (fst_mem_closedCube F hz).1
    · exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  have hfilter : ∀ {c : C × Bool} (F : RibbonDiagramB C (FreeMonoidalCategory.of c)
      (FreeMonoidalCategory.of c)) {d : ℝ}, d ∈ Icc (0 : ℝ) (1 / 2) → ∀ z,
      z ∈ ((columnFigure F).map (Block.tube fun _ => Block.rect 0 1 d (1 / 2))).1 ↔
        z ∈ ((((RibbonDiagramB.boundary (FreeMonoidalCategory.of c)).cylinder.map (shift (-1))).map
              (Block.tube fun _ => Block.rect 0 1 d (1 / 2))).1 ∪
            (F.figure.map (Block.tube fun _ => Block.rect 0 1 d (1 / 2))).1 ∪
            (((RibbonDiagramB.boundary (FreeMonoidalCategory.of c)).cylinder.map (shift 1)).map
              (Block.tube fun _ => Block.rect 0 1 d (1 / 2))).1) ∧ z.1 ∈ columnSlab := by
    intro c F d hd z
    simp only [Figure.map_tube_rect, ← image_union, mem_image]
    constructor
    · rintro ⟨w, ⟨hw, hs⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, (mem_columnSlab_tube_iff hd (hsq F hw)).2 hs⟩
    · rintro ⟨⟨w, hw, rfl⟩, hs⟩
      exact ⟨w, ⟨hw, (mem_columnSlab_tube_iff hd (hsq F hw)).1 hs⟩, rfl⟩
  refine Prod.ext (Set.ext fun z => ?_) rfl
  show z ∈ {z ∈ ((A.tensor B).cylinder.map (shift (-1))).1 ∪
      (E.figure.map l ⊔ (RibbonDiagramB.id (FreeMonoidalCategory.of b)).figure.map r).1 ∪
      ((A.tensor B).cylinder.map (shift 1)).1 | z.1 ∈ columnSlab} ↔
    z ∈ ((columnFigure E).map l).1 ∪ ((columnFigure (RibbonDiagramB.id
      (FreeMonoidalCategory.of b))).map r).1
  rw [mem_union, show l = Block.tube (fun _ => Block.rect 0 1 0 (1 / 2)) from rfl,
    show r = Block.tube (fun _ => Block.rect 0 1 (1 / 2) (1 / 2)) from rfl,
    hfilter E ⟨le_rfl, by norm_num⟩, hfilter _ ⟨by norm_num, le_rfl⟩, hcyl, hcyl]
  simp only [mem_ofPred_eq, mem_union, Prod.fst_sup, Set.sup_eq_union]
  tauto

namespace BandSurgery

variable {S : DecoratedSurface C} (B : BandSurgery S)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Retracting onto a half of the heights before the chart changes angle and scale only. -/
theorem stripMap_comp_squeeze (φ ρ : ℝ → ℝ) (top : Bool) :
    B.stripMap φ ρ ∘ squeeze top = B.stripMap (fun t => φ ((level top + t) / 2))
      fun t => ρ ((level top + t) / 2) := rfl

/-- **A composite along the core**, half by half. -/
theorem image_stripMap_comp {Y₁ Y₂ Y₃ : FreeMonoidalCategory (C × Bool)} {φ ρ : ℝ → ℝ}
    (f : RibbonDiagramB C Y₁ Y₂) (g : RibbonDiagramB C Y₂ Y₃)
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ φ t)
    (hρ : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ ρ t) :
    Figure.image (𝓡∂ (2 + 1)) (B.stripMap φ ρ) (f.comp g).figure =
      Figure.image (𝓡∂ (2 + 1))
          (B.stripMap (fun t => φ (t / 2)) fun t => ρ (t / 2)) f.figure ⊔
        Figure.image (𝓡∂ (2 + 1))
          (B.stripMap (fun t => φ ((1 + t) / 2)) fun t => ρ ((1 + t) / 2)) g.figure := by
  rw [image_comp_figure f g fun p hp => B.mdifferentiableAt_stripMap (hφ _ hp) (hρ _ hp),
    B.stripMap_comp_squeeze, B.stripMap_comp_squeeze]
  simp [level]

/-- A straight segment along the core is an arc. -/
theorem image_stripMap_id {φ ρ : ℝ → ℝ} (a : C)
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, ∃ d > (0 : ℝ), HasDerivAt φ d t)
    (hρ : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ ρ t) (hρ0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ρ t) :
    Figure.image (𝓡∂ (2 + 1)) (B.stripMap φ ρ)
        (RibbonDiagramB.id (FreeMonoidalCategory.of (a, true))).figure =
      (B.coreArc a (φ '' Icc 0 1), ∅) := by
  refine Prod.ext ?_ (eq_empty_of_forall_notMem fun w ⟨w₀, hw₀, _⟩ => hw₀.elim)
  show pushPoint (B.stripMap φ ρ) '' _ = _
  rw [show (RibbonDiagramB.id (FreeMonoidalCategory.of (a, true))).figure =
    (RibbonDiagramB.boundary (FreeMonoidalCategory.of (a, true))).cylinder from rfl,
    cylinder_point, B.image_stripMap_axisPoints a hφ hρ hρ0]

/-- An expression in the column along the core is itself between two arcs. -/
theorem image_stripMap_columnFigure {φ ρ : ℝ → ℝ} (a : C)
    (E : RibbonDiagramB C (FreeMonoidalCategory.of (a, true)) (FreeMonoidalCategory.of (a, true)))
    (hφ : ∀ t ∈ Ioo (-1 : ℝ) 2, ∃ d > (0 : ℝ), HasDerivAt φ d t)
    (hρ : ∀ t ∈ Ioo (-1 : ℝ) 2, DifferentiableAt ℝ ρ t) (hρ0 : ∀ t ∈ Ioo (-1 : ℝ) 2, 0 < ρ t) :
    Figure.image (𝓡∂ (2 + 1)) (B.stripMap φ ρ) (columnFigure E) =
      (B.coreArc a (φ '' Ioc (-1) 0 ∪ φ '' Ico 1 2), ∅) ⊔
        Figure.image (𝓡∂ (2 + 1)) (B.stripMap φ ρ) E.figure := by
  obtain ⟨F, hF⟩ := RibbonDiagramB.isDrawn E
  have hs : Ioc (-1 : ℝ) 0 ∪ Ico 1 2 ⊆ Ioo (-1) 2 := by
    rintro t (⟨h, h'⟩ | ⟨h, h'⟩) <;> constructor <;> linarith
  rw [columnFigure_point E F hF, ← hF, ← image_union, ← B.image_stripMap_axisPoints a
    (fun t ht => hφ t (hs ht)) (fun t ht => hρ t (hs ht)) fun t ht => hρ0 t (hs ht)]
  refine Prod.ext (image_union _ _ _) ?_
  show _ = ∅ ∪ _
  rw [empty_union]
  rfl

end BandSurgery

end DGGPR.Spanning

end
