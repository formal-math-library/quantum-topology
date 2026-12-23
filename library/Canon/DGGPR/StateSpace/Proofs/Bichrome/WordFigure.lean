/-
The figures of words in the closings of the standard surfaces.
-/
import Canon.DGGPR.StateSpace.Proofs.Bichrome.WordLoops
import Canon.DGGPR.StateSpace.Proofs.Bichrome.WordPlace
import Canon.Lemmas.RibbonGraph.Pushdown.WindowModel

/-!
# The figures of words

Outside the handlebody a closing with a word in it is the figure of the word on straight ribbons,
with the loops of the linking feet.

## Main results

* `FieldTheoryResults.DGGPR.closing_figure_eq`: **the part of a closing outside the handlebody**.
* `FieldTheoryResults.DGGPR.map_footedFigure`: the place of an expression on straight ribbons.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set DGGPR DGGPR.StateSpace
open LatticeConjectures.Skein LatticeConjectures.Skein.LabelledLanes
open DefectTQFT.HandlebodyModel (layerMap HoleFoot Foot footPoint footColour holeRow linkRow
  endPlace startPlace cubePlace segFigure labels_linkRow_mem)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable (g : ℕ) (R : FreeMonoidalCategory (C × Bool))

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Straight ribbons as a slide. -/
theorem wordLines_eq : wordLines g R = rowLines g R 0 1 := by
  simp only [wordLines, slideFigure, slideCurve_self]
  exact le_antisymm (iSup₂_le fun i _ => le_iSup_of_le i le_rfl)
    (iSup_le fun i => le_iSup₂_of_le i (List.mem_finRange i) le_rfl)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The straight ribbons under an expression. -/
theorem cylinder_boundary_eq : (RibbonDiagramB.boundary R).cylinder =
    ⨆ i, lineFigure (RibbonDiagramB.rowEnd R i) (RibbonDiagramB.rowY R i) 0 1 := by
  refine Prod.ext (Set.ext fun z => ?_) (by simp [Boundary.cylinder, Prod.snd_iSup, segFigure])
  rw [RibbonDiagramB.mem_cylinder_boundary_iff]
  simp only [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion]
  rfl

variable {R} {δ : ℝ}

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem isMiddle_rowLines {a b : ℝ} (hab : a < b) : IsMiddle (rowLines g R a b) := by
  have h := (isMiddle_slideFigure (List.finRange (RibbonDiagramB.ends R).length)
    (fun i => cubePlace g (DGGPR.StateSpace.Handlebody.rowPlace _ i))
    (fun i => cubePlace g (DGGPR.StateSpace.Handlebody.rowPlace _ i))
    (RibbonDiagramB.rowEnd R)).map_layerMap a (b - a)
  rwa [← wordLines, wordLines_eq, rowLines_map g R 0 1 a (sub_pos.2 hab), mul_zero, add_zero,
    mul_one, add_sub_cancel] at h

theorem hasFDerivAt_thin (δ : ℝ) (p : ℝ × ℝ × ℝ) : HasFDerivAt (thin δ)
    ((δ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
  (((hasFDerivAt_fst.sub_const (1 / 2 : ℝ)).const_mul δ).const_add (1 / 2)).prodMk hasFDerivAt_snd

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The straight ribbons under an expression are the lines from the row. -/
theorem map_cylinder_wordPlace (hE : ∀ j : Fin (RibbonDiagramB.ends R).length,
    16 / 5 * RibbonDiagramB.rowY R j - 5 / 2 = DGGPR.StateSpace.Handlebody.rowPlace _ j)
    (hδ : 0 < δ) :
    ((RibbonDiagramB.boundary R).cylinder.map fun p => (p.1, p.2.1, 18 * p.2.2 - 18)).map
      (wordPlace g δ) = rowLines g R 0 (9 / 16) := by
  have e : (fun p : ℝ × ℝ × ℝ => wordPlace g δ (p.1, p.2.1, 18 * p.2.2 - 18)) = fun p => thin δ
      (p.1, cubePlace g (-(5 / 2)) + 8 / (5 * (3 * (g : ℝ) + 6)) * p.2.1, 0 + 9 / 16 * p.2.2) := by
    funext p
    simp only [wordPlace, thin, cubePlace_window]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    dsimp only
    ring
  have hw : Differentiable ℝ (wordPlace g δ) := by
    unfold wordPlace cubePlace DGGPR.StateSpace.Handlebody.xinv
    fun_prop
  rw [Figure.map_map (by fun_prop) hw]
  refine (congrArg (fun h => Figure.map h _) e).trans ?_
  change Figure.map (thin δ ∘ _) _ = _
  rw [← Figure.map_map (by fun_prop) fun p => (hasFDerivAt_thin δ p).differentiableAt]
  have h : (RibbonDiagramB.boundary R).cylinder.map (fun p =>
      (p.1, cubePlace g (-(5 / 2)) + 8 / (5 * (3 * (g : ℝ) + 6)) * p.2.1, 0 + 9 / 16 * p.2.2)) =
      rowLines g R 0 (9 / 16) := by
    rw [cylinder_boundary_eq, Figure.map_iSup, rowLines]
    refine iSup_congr fun i => ?_
    rw [lineFigure, DefectTQFT.HandlebodyModel.segFigure_map _ _ _ _ _ _ _ _ (by norm_num),
      cubePlace_window, hE, mul_zero, zero_add, zero_add, mul_one]
  rw [h]
  refine (isMiddle_rowLines g (by norm_num)).map_eq fun p hp =>
    ⟨Prod.ext (by simp [thin, hp]) rfl, δ, hδ, fun v => ?_⟩
  rw [(hasFDerivAt_thin δ p).fderiv]
  rfl

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem map_sep {F : Figure C} {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {P Q : ℝ × ℝ × ℝ → Prop}
    (hPQ : ∀ p, Q (h p) ↔ P p) :
    Figure.map h ({z ∈ F.1 | P z.1}, F.2) = ({z ∈ (F.map h).1 | Q z.1}, (F.map h).2) := by
  refine Prod.ext (Set.ext fun z => ?_) rfl
  constructor
  · rintro ⟨w, ⟨hw, hP⟩, rfl⟩
    exact ⟨⟨w, hw, rfl⟩, (hPQ _).2 hP⟩
  · rintro ⟨⟨w, hw, rfl⟩, hQ⟩
    exact ⟨w, ⟨hw, (hPQ _).1 hQ⟩, rfl⟩

/-- The place of an expression on straight ribbons. -/
theorem map_footedFigure {R' : FreeMonoidalCategory (C × Bool)} (E : RibbonDiagramB C R R')
    (hE : ∀ j : Fin (RibbonDiagramB.ends R).length,
      16 / 5 * RibbonDiagramB.rowY R j - 5 / 2 = DGGPR.StateSpace.Handlebody.rowPlace _ j)
    (hδ : 0 < δ) : (footedFigure E).map (wordPlace g δ) =
      ({z ∈ (rowLines g R 0 (9 / 16) ⊔ E.figure.map (wordPlace g δ)).1 | 0 < z.1.2.2},
        (E.figure.map (wordPlace g δ)).2) := by
  have h2 : ((RibbonDiagramB.boundary R).cylinder.map
      fun p => (p.1, p.2.1, 18 * p.2.2 - 18)).2 = ∅ := by simp [Boundary.cylinder, Figure.map]
  have h := map_sep (F := (RibbonDiagramB.boundary R).cylinder.map
    (fun p => (p.1, p.2.1, 18 * p.2.2 - 18)) ⊔ E.figure) (h := wordPlace g δ)
    (P := fun p => -18 < p.2.2) (Q := fun p => 0 < p.2.2) fun p => by
      simp only [wordPlace]
      constructor <;> intro <;> linarith
  rw [Figure.map_sup, map_cylinder_wordPlace g hE hδ] at h
  refine Eq.trans ?_ (h.trans ?_)
  · rw [footedFigure, Prod.fst_sup, Prod.snd_sup, h2]
    exact congrArg (fun F => Figure.map _ F) (Prod.ext rfl (empty_union _).symm)
  · refine Prod.ext rfl ?_
    rw [Prod.snd_sup]
    simp [rowLines, Prod.snd_iSup, segFigure]

theorem squeeze_true_eq : squeeze true = layerMap (1 / 2) (1 / 2) := by
  funext p
  simp only [squeeze, layerMap, level, if_true]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  dsimp only
  ring

/-- The place of a word in the layers of a closing. -/
theorem squeeze_layerPlace (δ : ℝ) (p : ℝ × ℝ × ℝ) :
    squeeze true (layerMap 0 (1 / 4) (layerPlace g δ p)) = wordPlace g δ p := by
  simp only [squeeze, layerMap, layerPlace, slabPlace, wordPlace, level, if_true, cubePlace_window]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  dsimp only
  ring

/-- **The part of a closing outside the handlebody** is the expression on straight ribbons with the
loops of the linking feet. -/
theorem closing_figure_eq (X Y : ℕ → C)
    (E : RibbonDiagramB C R (labelRow (footColour X Y) (linkRow (g + 1)))) :
    rowLines g R 0 (1 / 2) ⊔ ((wordLayer g (footColour X Y) E δ).map (layerMap 0 (1 / 4)) ⊔
        feetPart g X Y (linkSlide g X Y)).map (squeeze true) =
      (rowLines g R 0 (9 / 16) ⊔ E.figure.map (wordPlace g δ)) ⊔
        ({z | ∃ j ≤ g, (z.1, z.2.1, z.2.2.1) ∈ loopSet g j ∧ z.2.2.2 = Y j}, ∅) := by
  have hl := DefectTQFT.HandlebodyModel.differentiable_layerMap
  have hs : Differentiable ℝ (squeeze true) := fun p =>
    (hasFDerivAt_squeeze true p).differentiableAt
  have hp : Differentiable ℝ (layerPlace g δ) := by
    unfold layerPlace slabPlace
    fun_prop
  have hE : ((E.figure.map (layerPlace g δ)).map (layerMap 0 (1 / 4))).map (squeeze true) =
      E.figure.map (wordPlace g δ) := by
    rw [Figure.map_map hp (hl _ _), Figure.map_map (by fun_prop) hs]
    exact congrArg (fun h => Figure.map h _) (funext (squeeze_layerPlace g δ))
  have hlines : rowLines g R 0 (1 / 2) ⊔ (((wordLines g R).map (layerMap 0 (1 / 2))).map
      (layerMap 0 (1 / 4))).map (squeeze true) = rowLines g R 0 (9 / 16) := by
    rw [wordLines_eq, squeeze_true_eq, rowLines_map g R 0 1 0 (by norm_num),
      rowLines_map g R _ _ 0 (by norm_num), rowLines_map g R _ _ _ (by norm_num)]
    norm_num
    rw [rowLines, rowLines, ← iSup_sup_eq, rowLines]
    exact iSup_congr fun i => DefectTQFT.HandlebodyModel.segFigure_sup _ _ (by norm_num)
      (by norm_num)
  rw [← map_feet_eq_loops g X Y, ← hlines, ← hE]
  simp only [wordLayer, Figure.map_sup]
  ac_rfl

end FieldTheoryResults.DGGPR
