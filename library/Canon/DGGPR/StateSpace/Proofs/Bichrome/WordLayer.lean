/-
Words in the layer between a row and the linking feet.
-/
import Canon.DGGPR.StateSpace.Proofs.Bichrome.Slab

/-!
# The layer of a word

In the drawing of a closing the slide of the row and the coupon on the linking feet can be replaced
by any expression in elementary graphs.  It stands in a thin slab over the segment for rows, so
that the ribbons of the row go straight up into it; from it the linking feet slide to their starts.
Beside the feet round the holes its value is that of the expression.

## Main definitions

* `FieldTheoryResults.DGGPR.footAbscissa`: the places of the linking feet on an expression.
* `FieldTheoryResults.DGGPR.wordLayer`: **the layer of a word**.

## Main results

* `FieldTheoryResults.DGGPR.exists_wordDiagram`: the layer between the row and the starts.
* `FieldTheoryResults.DGGPR.exists_wordLevelDiagram`: the layer beside the feet round the holes.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set
open LatticeConjectures.Skein LatticeConjectures.Skein.LabelledLanes
open DefectTQFT.HandlebodyModel (layerMap HoleFoot Foot footPoint footColour holeRow linkRow
  endPlace startPlace cubePlace segFigure linkBoundary holeBoundary labels_holeRow_mem
  labels_linkRow_mem)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

/-! ### The row of the linking feet -/

section

/-- The abscissa of a linking foot in the row of the feet of `m + 1` loops. -/
def footAbscissa (m : ℕ) (x : HoleFoot) : ℝ :=
  1 - (if x.1 = Foot.front then 5 / 8 else 7 / 8) / 2 ^ (m - x.2)

variable {C : Type u} (pt : HoleFoot → C × Bool)

theorem pointList_boundary_of (a : C × Bool) :
    (RibbonDiagramB.boundary (FreeMonoidalCategory.of a)).pointList =
      [((1 / 2, 1 / 2), (1, 0), a)] :=
  (Boundary.eq_pointList _ (List.pairwise_singleton _ _) fun _ => List.mem_singleton).symm

/-- The points of the row of the linking feet. -/
theorem pointList_boundary_linkRow : ∀ m : ℕ,
    (RibbonDiagramB.boundary (labelRow pt (linkRow (m + 1)))).pointList =
      (labels (linkRow (m + 1))).map fun x => ((1 / 2, footAbscissa m x), (1, 0), pt x) := by
  have hstep : ∀ (m : ℕ) (f : HoleFoot → ℝ),
      (RibbonDiagramB.boundary (labelRow pt (linkRow m))).pointList =
        (labels (linkRow m)).map (fun x => ((1 / 2, f x), (1, 0), pt x)) →
      (∀ x ∈ labels (linkRow m), 1 / 2 + f x / 2 = footAbscissa m x) →
      (RibbonDiagramB.boundary (labelRow pt (linkRow (m + 1)))).pointList =
        (labels (linkRow (m + 1))).map fun x => ((1 / 2, footAbscissa m x), (1, 0), pt x) := by
    intro m f hf hfx
    change (((RibbonDiagramB.boundary (FreeMonoidalCategory.of (pt (Foot.back, m)))).tensor
      (RibbonDiagramB.boundary (FreeMonoidalCategory.of (pt (Foot.front, m))))).tensor
      (RibbonDiagramB.boundary (labelRow pt (linkRow m)))).pointList = List.map _
        ([(Foot.back, m), (Foot.front, m)] ++ labels (linkRow m))
    rw [Boundary.pointList_tensor, Boundary.pointList_tensor, pointList_boundary_of,
      pointList_boundary_of, hf]
    simp only [List.map_append, List.map_map]
    refine congrArg₂ _ ?_ (List.map_congr_left fun x hx => ?_)
    · simp [Boundary.movePt, Block.lHalf, Block.rHalf, Block.app_rect, Block.lin_rect, footAbscissa]
      norm_num
    · simp [Boundary.movePt, Block.rHalf, Block.app_rect, Block.lin_rect, ← hfx x hx]
      ring
  intro m
  induction m with
  | zero => exact hstep 0 (fun _ => 0) Boundary.pointList_empty fun _ h => absurd h List.not_mem_nil
  | succ m ih =>
    refine hstep (m + 1) _ ih fun x hx => ?_
    have : m + 1 - x.2 = m - x.2 + 1 := by
      have := (labels_linkRow_mem.1 hx).2
      omega
    rw [footAbscissa, footAbscissa, this, pow_succ]
    ring

end

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The comparison of a boundary in two parts is that of the parts. -/
theorem rowComparison_append {X A H : Boundary C} {R R' : FreeMonoidalCategory (C × Bool)}
    (w : X.pointList.map Boundary.ptObj =
      A.pointList.map Boundary.ptObj ++ H.pointList.map Boundary.ptObj)
    (hA : A.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs R)
    (hH : H.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs R')
    (e : X.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs (R.tensor R')) :
    (rowComparison X (R.tensor R') e).hom =
      eqToHom (congrArg RibbonGraphB.tensorList w) ≫ (RibbonGraphB.tensorListAppend _ _).inv ≫
        ((rowComparison A R hA).hom ⊗ₘ (rowComparison H R' hH).hom) := by
  have key : ∀ {l l' m m' n : List C} (hl : l' = l) (hm : m' = m) (hn : n = l' ++ m')
      (hn' : n = l ++ m) {P Q : C} (p : RibbonGraphB.tensorList l ⟶ P)
      (q : RibbonGraphB.tensorList m ⟶ Q),
      eqToHom (congrArg RibbonGraphB.tensorList hn') ≫
          (RibbonDiagramB.tensorListAppend l m).hom ≫ (p ⊗ₘ q) =
        eqToHom (congrArg RibbonGraphB.tensorList hn) ≫ (RibbonGraphB.tensorListAppend l' m').inv ≫
          ((eqToHom (congrArg RibbonGraphB.tensorList hl) ≫ p) ⊗ₘ
            (eqToHom (congrArg RibbonGraphB.tensorList hm) ≫ q)) := by
    intro l l' m m' n hl hm hn hn' P Q p q
    subst hl hm hn
    have e : (RibbonDiagramB.tensorListAppend l' m').hom =
        (RibbonGraphB.tensorListAppend l' m').inv := by
      rw [← cancel_epi (RibbonGraphB.tensorListAppend l' m').hom, Iso.hom_inv_id,
        RibbonDiagramB.tensorListAppend_comp_tensorListAppend]
    simp [e]
  exact key hA hH w e _ _

/-! ### The layer -/

variable (g : ℕ)

/-- The place of a word in the layer between the row and the linking feet. -/
def layerPlace (δ : ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  slabPlace (cubePlace g (-(5 / 2))) (8 / (5 * (3 * (g : ℝ) + 6))) δ

theorem cubePlace_window (y : ℝ) : cubePlace g (-(5 / 2)) + 8 / (5 * (3 * (g : ℝ) + 6)) * y =
    cubePlace g (16 / 5 * y - 5 / 2) := by
  have : (3 * (g : ℝ) + 6) ≠ 0 := by positivity
  simp only [cubePlace, DGGPR.StateSpace.Handlebody.xinv]
  field_simp
  ring

variable {R R' : FreeMonoidalCategory (C × Bool)}

/-- The ribbons of a row, straight up to a word. -/
def wordLines (R : FreeMonoidalCategory (C × Bool)) : Figure C :=
  slideFigure (List.finRange (RibbonDiagramB.ends R).length)
    (fun i => cubePlace g (DGGPR.StateSpace.Handlebody.rowPlace _ i))
    (fun i => cubePlace g (DGGPR.StateSpace.Handlebody.rowPlace _ i)) (RibbonDiagramB.rowEnd R)

/-- The linking feet from a word to their starts. -/
def wordFeet (pt : HoleFoot → C × Bool) : Figure C :=
  slideFigure (labels (linkRow (g + 1)))
    (fun x => cubePlace g (16 / 5 * footAbscissa g x - 5 / 2)) (startPlace g) pt

/-- **A word in the layer** between the row and the starts of the linking feet. -/
def wordLayer (pt : HoleFoot → C × Bool) (E : RibbonDiagramB C R R') (δ : ℝ) : Figure C :=
  ((wordLines g R).map (layerMap 0 (1 / 2)) ⊔ (wordFeet g pt).map (layerMap (3 / 4) (1 / 4))) ⊔
    E.figure.map (layerPlace g δ)

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} (X Y : ℕ → C)

/-- The layer between the row and the starts of the linking feet. -/
theorem exists_wordDiagram (hθ : TensorCat.IsRibbon θ)
    (E : RibbonDiagramB C R (labelRow (footColour X Y) (linkRow (g + 1))))
    (hE : ∀ j : Fin (RibbonDiagramB.ends R).length, 16 / 5 * RibbonDiagramB.rowY R j - 5 / 2 =
      DGGPR.StateSpace.Handlebody.rowPlace _ j) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    {P : Boundary C} (hP : P.IsCentred)
    (hPp : P.pts =
      footPoint (footColour X Y) (startPlace g) '' {x | x ∈ labels (linkRow (g + 1))}) :
    ∃ D : Diagram (rowLevel g R (footColour X Y)) P,
      D.figure = wordLayer g (footColour X Y) E δ ∧
      ∀ wA wB, D.presentedVal hθ (isCentred_rowLevel g R _) hP =
        (rowComparison _ R wA).hom ≫ RibbonDiagramB.eval θ E ≫ (rowComparison P _ wB).inv := by
  have hW : (6 : ℝ) ≤ 3 * g + 6 := by linarith [g.cast_nonneg (α := ℝ)]
  have hb : 0 ≤ cubePlace g (-(5 / 2)) := by
    have : 8 / (5 * (3 * (g : ℝ) + 6)) ≤ 1 / 2 :=
      (div_le_iff₀ (by linarith)).2 (by linarith)
    have h := cubePlace_window g 1
    rw [mul_one] at h
    have h' := (DefectTQFT.HandlebodyModel.half_lt_cubePlace g (q := 16 / 5 * 1 - 5 / 2)
      (by norm_num) (by linarith [g.cast_nonneg (α := ℝ)])).1
    linarith
  have hbh : cubePlace g (-(5 / 2)) + 8 / (5 * (3 * (g : ℝ) + 6)) ≤ 1 := by
    have h := cubePlace_window g 1
    rw [mul_one] at h
    rw [h]
    exact (DefectTQFT.HandlebodyModel.half_lt_cubePlace g (by norm_num)
      (by linarith [g.cast_nonneg (α := ℝ)])).2.le
  have eA : (rowLevel g R (footColour X Y)).pointList =
      (List.finRange (RibbonDiagramB.ends R).length).map fun i => ((1 / 2, cubePlace g (-(5 / 2)) +
        8 / (5 * (3 * (g : ℝ) + 6)) * RibbonDiagramB.rowY R i), (1, 0),
          RibbonDiagramB.rowEnd R i) := by
    rw [pointList_rowLevel]
    refine List.map_congr_left fun i _ => ?_
    rw [cubePlace_window, hE]
    rfl
  obtain ⟨D, hD, hv⟩ := exists_placedDiagram hθ E hb (by positivity) hbh hδ hδ'
    (pointList_boundary R) (pointList_boundary_linkRow _ g) (isCentred_rowLevel g R _) hP eA
    (DefectTQFT.HandlebodyModel.pointList_of_pts hPp (fun _ => Iff.rfl)
      (DefectTQFT.HandlebodyModel.pairwise_linkRow le_rfl))
  refine ⟨D, hD.trans ?_, hv⟩
  simp only [cubePlace_window, hE]
  rfl

omit [MonoidalCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  [BraidedCategory C] in
/-- A condition on the points of a slide. -/
theorem pointsSatisfy_slide {ι : Type*} {l : List ι} {a b : ι → ℝ} {c : ι → C × Bool}
    {Q : ℝ × ℝ × ℝ → Prop} {m t r : ℝ}
    (hmid : ∀ p : ℝ × ℝ × ℝ, p.1 = 1 / 2 → p.2.1 < m → p.2.2 ∈ Icc (0 : ℝ) 1 → Q p)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (htr : t + r ≤ 1) (ha : ∀ x ∈ l, a x < m) (hb : ∀ x ∈ l, b x < m) :
    PointsSatisfy Q ((slideFigure l a b c).map (layerMap t r)) := by
  refine pointsSatisfy_map (fun z hz => ?_) (by simp [snd_slideFigure])
  obtain ⟨x, hx, s, hs, e⟩ := exists_of_mem_slideFigure hz
  obtain ⟨h1, h2⟩ := slideCurve_mem (le_max_left (a x) (b x)) (le_max_right (a x) (b x)) s
  rw [e]
  refine hmid _ h1 (h2.trans_lt (max_lt (ha x hx) (hb x hx))) ⟨?_, ?_⟩ <;>
    simp only [layerMap, slideCurve] <;> nlinarith [hs.1, hs.2]

omit [MonoidalCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  [BraidedCategory C] in
/-- A condition on the points of the linking feet on a word. -/
theorem pointsSatisfy_wordFeet {Q : ℝ × ℝ × ℝ → Prop}
    (hmid : ∀ p : ℝ × ℝ × ℝ, p.1 = 1 / 2 → p.2.1 < cubePlace g (9 / 10) → p.2.2 ∈ Icc (0 : ℝ) 1 →
      Q p) (pt : HoleFoot → C × Bool) :
    PointsSatisfy Q ((wordFeet g pt).map (layerMap (3 / 4) (1 / 4))) := by
  refine pointsSatisfy_slide hmid (by norm_num) (by norm_num) (by norm_num) (fun x hx =>
    DefectTQFT.HandlebodyModel.strictMono_cubePlace g ?_) fun x hx => ?_
  · have : 0 < (if x.1 = Foot.front then 5 / 8 else 7 / 8) / (2 : ℝ) ^ (g - x.2) := by
      split_ifs <;> positivity
    rw [footAbscissa]
    linarith
  · obtain ⟨hf, hj⟩ := labels_linkRow_mem.1 hx
    refine (DefectTQFT.HandlebodyModel.startPlace_mem_link hf hj).2.trans
      (lt_of_lt_of_le ?_ half_le_cubePlace)
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [g.cast_nonneg (α := ℝ)])

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The figure of an expression is in the cube. -/
theorem pointsSatisfy_figure (E : RibbonDiagramB C R R') :
    PointsSatisfy (fun p => (p.1, p.2.1) ∈ openSquare ∧ p.2.2 ∈ Icc (0 : ℝ) 1) E.figure := by
  obtain ⟨F, hF⟩ := RibbonDiagramB.isDrawn E
  rw [← hF]
  refine ⟨fun z hz => F.mem_openSquare_and_mem_Icc_of_mem_support ?_,
    fun w hw q => F.mem_openSquare_and_mem_Icc_of_mem_support ?_⟩ <;> rw [F.support_eq_figure]
  · exact Or.inl ⟨z, hz, rfl⟩
  · exact Or.inr (mem_iUnion₂.2 ⟨w, hw, q, rfl⟩)

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- A condition on the points of the layer of a word. -/
theorem pointsSatisfy_wordLayer {Q : ℝ × ℝ × ℝ → Prop}
    (hmid : ∀ p : ℝ × ℝ × ℝ, p.1 = 1 / 2 → p.2.1 < cubePlace g (9 / 10) → p.2.2 ∈ Icc (0 : ℝ) 1 →
      Q p) {δ : ℝ}
    (hword : ∀ p : ℝ × ℝ × ℝ, (p.1, p.2.1) ∈ openSquare → p.2.2 ∈ Icc (0 : ℝ) 1 →
      Q (layerPlace g δ p))
    (E : RibbonDiagramB C R (labelRow (footColour X Y) (linkRow (g + 1)))) :
    PointsSatisfy Q (wordLayer g (footColour X Y) E δ) := by
  have hrow := fun i => DefectTQFT.HandlebodyModel.strictMono_cubePlace g
    (DGGPR.StateSpace.Handlebody.rowPlace_mem (RibbonDiagramB.ends R).length i).2
  refine pointsSatisfy_sup (pointsSatisfy_sup (pointsSatisfy_slide hmid le_rfl (by norm_num)
    (by norm_num) (fun i _ => hrow i) fun i _ => hrow i) (pointsSatisfy_wordFeet g hmid _)) ?_
  have h := pointsSatisfy_figure E
  exact pointsSatisfy_map (fun z hz => hword _ (h.1 z hz).1 (h.1 z hz).2)
    fun w hw q => hword _ (h.2 w hw q).1 (h.2 w hw q).2

/-- **The word beside the feet round the holes.** -/
theorem exists_wordLevelDiagram (hθ : TensorCat.IsRibbon θ)
    (E : RibbonDiagramB C R (labelRow (footColour X Y) (linkRow (g + 1))))
    (hE : ∀ j : Fin (RibbonDiagramB.ends R).length, 16 / 5 * RibbonDiagramB.rowY R j - 5 / 2 =
      DGGPR.StateSpace.Handlebody.rowPlace _ j) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ D : Diagram (levelBoundary g R (footColour X Y))
        ((linkBoundary g (footColour X Y)).tensor (holeBoundary g (footColour X Y))),
      D.figure = wordLayer g (footColour X Y) E δ ⊔ (⨆ x ∈ labels (holeRow (g + 1)),
        segFigure (footColour X Y) x (endPlace g x) 0 1) ∧
      ∀ hE hP e, D.presentedVal hθ hE hP =
        (rowComparison _ (R.tensor (labelRow (footColour X Y) (holeRow (g + 1)))) e).hom ≫
          RibbonDiagramB.eval θ E ▷ labelObj (footColour X Y) (holeRow (g + 1)) ≫
            (rowComparison _ _ (map_ptObj_startRow g X Y)).inv := by
  have hg := g.cast_nonneg (α := ℝ)
  have hmono := DefectTQFT.HandlebodyModel.strictMono_cubePlace g
  have hA : (linkBoundary g (footColour X Y)).IsCentred :=
    DefectTQFT.HandlebodyModel.isCentred_of_pts rfl
  have hC : (holeBoundary g (footColour X Y)).IsCentred :=
    DefectTQFT.HandlebodyModel.isCentred_of_pts rfl
  -- the starts of the linking feet and the feet round the holes
  set P : Boundary C := DefectTQFT.HandlebodyModel.footBoundary (footColour X Y) (startPlace g)
    (labels (linkRow (g + 1)))
    (fun _ hx => DefectTQFT.HandlebodyModel.startPlace_mem (labels_linkRow_mem.1 hx).2)
    (fun _ hx _ hy h => DefectTQFT.HandlebodyModel.injOn_startPlace (g := g)
      (labels_linkRow_mem.1 hx).2 (labels_linkRow_mem.1 hy).2 h)
  set H : Boundary C := DefectTQFT.HandlebodyModel.archBoundary g (footColour X Y)
  have hP : P.IsCentred := DefectTQFT.HandlebodyModel.isCentred_of_pts rfl
  have hH : H.IsCentred := DefectTQFT.HandlebodyModel.isCentred_of_pts rfl
  obtain ⟨D₁, hD₁, hv₁⟩ := exists_wordDiagram g X Y hθ E hE hδ hδ' hP rfl
  have hhole : H.pointList = (labels (holeRow (g + 1))).map
      fun x => ((1 / 2, endPlace g x), (1, 0), footColour X Y x) :=
    DefectTQFT.HandlebodyModel.pointList_of_pts rfl (fun _ => Iff.rfl)
      DefectTQFT.HandlebodyModel.pairwise_holeRow
  obtain ⟨Dv, hDv, hv₂⟩ := exists_slideDiagram hθ hH hH hhole hhole rfl
  have hX : (levelBoundary g R (footColour X Y)).pts =
      (rowLevel g R (footColour X Y)).pts ∪ H.pts := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases List.mem_append.1 hx with h | h
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
        exact Or.inl ⟨i, rfl⟩
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
        exact Or.inr ⟨y, hy, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact ⟨Sum.inl i, List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i)), rfl⟩
      · exact ⟨Sum.inr y, List.mem_append_right _ (List.mem_map_of_mem hy), rfl⟩
  have hY : ((linkBoundary g (footColour X Y)).tensor (holeBoundary g (footColour X Y))).pts =
      P.pts ∪ H.pts := by
    rw [DefectTQFT.HandlebodyModel.pts_linkBoundary_tensor]
    have e : {x | x ∈ labels ((linkRow (g + 1)).tensor (holeRow (g + 1)))} =
        {x | x ∈ labels (linkRow (g + 1))} ∪ {x | x ∈ labels (holeRow (g + 1))} :=
      Set.ext fun x => List.mem_append
    rw [e, image_union]
    refine congrArg _ (image_congr fun x hx => ?_)
    rw [footPoint, footPoint, startPlace_holeRow g hx]
  obtain ⟨hc0, hc1⟩ := DefectTQFT.HandlebodyModel.half_lt_cubePlace g (q := 9 / 10) (by norm_num)
    (by linarith)
  have hlow : ∀ p ∈ D₁.support, p.2.1 < cubePlace g (9 / 10) := fun p hp => by
    have h := pointsSatisfy_wordLayer (Q := fun p => p.2.1 < cubePlace g (9 / 10)) g X Y
      (fun _ _ h _ => h) (δ := δ) (fun p hp _ => by
        change cubePlace g (-(5 / 2)) + 8 / (5 * (3 * (g : ℝ) + 6)) * p.2.1 < _
        rw [cubePlace_window]
        exact hmono (by linarith [hp.2.2])) E
    rw [D₁.support_eq_figure, hD₁] at hp
    rcases hp with ⟨z, hz, rfl⟩ | hp
    · exact h.1 z hz
    · obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hp
      exact h.2 w hw q
  have hhigh : ∀ p ∈ Dv.support, cubePlace g (9 / 10) < p.2.1 := fun p hp => by
    rw [Dv.support_eq_figure, hDv] at hp
    rcases hp with ⟨z, hz, rfl⟩ | hp
    · obtain ⟨x, hx, s, -, e⟩ := exists_of_mem_slideFigure hz
      rw [e, slideCurve_self]
      refine hmono ?_
      obtain ⟨f, j⟩ := x
      have : (0 : ℝ) ≤ j := j.cast_nonneg
      rcases (labels_holeRow_mem.1 hx).1 with rfl | rfl <;>
        simp only [DefectTQFT.HandlebodyModel.endAbscissa] <;> linarith
    · simp [snd_slideFigure] at hp
  obtain ⟨K, w₁, w₂, hK, hv⟩ := FieldTheoryResults.Orbifold.exists_juxtaposed hθ (isCentred_rowLevel g R _)
    hP hH hH (isCentred_levelBoundary g R _) (hA.tensor hC) hX hY (by linarith) hc1 D₁ Dv hlow hhigh
  refine ⟨K, ?_, fun hE' hP' e => ?_⟩
  · rw [hK, hD₁, hDv, slideFigure]
    refine congrArg _ (iSup_congr fun x => iSup_congr fun _ => ?_)
    rw [slideCurve_self]
    rfl
  · have eA : (rowLevel g R (footColour X Y)).pointList.map Boundary.ptObj =
        RibbonDiagramB.endObjs R := by
      rw [← RibbonDiagramB.map_ptObj_pointList_boundary R, pointList_boundary, pointList_rowLevel]
      exact (map_ptObj_point _ _ _).trans (map_ptObj_point _ _ _).symm
    have eP : P.pointList.map Boundary.ptObj =
        RibbonDiagramB.endObjs (labelRow (footColour X Y) (linkRow (g + 1))) :=
      DefectTQFT.HandlebodyModel.map_ptObj_of_pts _ rfl (fun _ => Iff.rfl)
        (DefectTQFT.HandlebodyModel.pairwise_linkRow le_rfl)
    have eH : H.pointList.map Boundary.ptObj =
        RibbonDiagramB.endObjs (labelRow (footColour X Y) (holeRow (g + 1))) :=
      DefectTQFT.HandlebodyModel.map_ptObj_of_pts _ rfl (fun _ => Iff.rfl)
        DefectTQFT.HandlebodyModel.pairwise_holeRow
    have key : ∀ {X A H Y P Q Λ HH : C} {AH PH : C} (x : X ⟶ AH) (ta : A ⊗ H ≅ AH)
        (tp : P ⊗ H ≅ PH) (y : Y ≅ PH) (a : A ≅ Q) (p : P ≅ Λ) (h : H ≅ HH) (f : Q ⟶ Λ)
        (r : Y ≅ Λ ⊗ HH), r.hom = y.hom ≫ tp.inv ≫ (p.hom ⊗ₘ h.hom) →
        x ≫ ta.inv ≫ ((a.hom ≫ f ≫ p.inv) ⊗ₘ 𝟙 H) ≫ tp.hom ≫ y.inv =
          (x ≫ ta.inv ≫ (a.hom ⊗ₘ h.hom)) ≫ f ▷ HH ≫ r.inv := by
      intro X A H Y P Q Λ HH AH PH x ta tp y a p h f r hr
      rw [← Category.assoc _ _ r.inv, Iso.eq_comp_inv, hr]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
        tensorHom_comp_tensorHom, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    rw [hv, hv₁ eA eP, hv₂, eqToHom_refl, rowComparison_append w₁ eA eH e]
    exact key _ _ _ (eqToIso (congrArg RibbonGraphB.tensorList w₂)) _ _ _ _ _
      (rowComparison_append w₂ eP eH (map_ptObj_startRow g X Y))

end FieldTheoryResults.DGGPR

end
