/-
The lower half of the drawing of a closing, and the drawing of its part in the outside.
-/
import Canon.DGGPR.StateSpace.Proofs.Model.Closing.Drawing
import Canon.DGGPR.StateSpace.Proofs.Model.RowFilling
import Canon.DGGPR.StateSpace.Proofs.Twists.ColumnPlaces
import Canon.Lemmas.RibbonGraph.EvalLaws.TensorLeft

/-!
# The halves of the drawing of a closing

Below the middle level is the coupon of the filling, in its window, with straight ribbons to all
points of the level.  The part of the drawing outside the handlebody has straight ribbons from the
points of the row and, above them, the part without the loops round the holes.

## Main definitions

* `FieldTheoryResults.DGGPR.rowLines`: straight ribbons over the places of the row.

## Main results

* `FieldTheoryResults.DGGPR.exists_lowerDiagram`: the lower half and its value.
* `FieldTheoryResults.DGGPR.exists_linkDiagram`: the part outside the handlebody, and
  `FieldTheoryResults.DGGPR.exists_linkDiagramWith` with any layer in place of the slide.
* `FieldTheoryResults.DGGPR.linkPart_eq`: it does not depend on the colours of the loops round the holes.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB TensorCat DGGPR.Spanning
open LatticeConjectures.Skein LatticeConjectures.Skein.LabelledLanes
open DefectTQFT.HandlebodyModel (HoleFoot Foot footPoint footColour holeRow linkRow endPlace
  startPlace cubePlace layerMap segFigure linkBoundary labels_holeRow_mem labels_linkRow_mem
  restLanes slideLanes windowCoupon linkArchesAlone)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u} [Category.{v} C]

omit [Category.{v} C] in
/-- The feet round the holes in order have the colours of the feet of the loops of a filling. -/
theorem map_footColour_holeRow (X Y : ℕ → C) : ∀ n : ℕ,
    (labels (holeRow n)).map (footColour X Y) =
      (List.ofFn fun j : Fin n => [(X j, false), (X j, true)]).flatten
  | 0 => rfl
  | n + 1 => by
    rw [DefectTQFT.HandlebodyModel.labels_holeRow_succ, List.map_append,
      map_footColour_holeRow X Y n, List.ofFn_succ', List.concat_eq_append, List.flatten_append]
    simp [footColour]

variable (g : ℕ) (R : FreeMonoidalCategory (C × Bool))

omit [Category.{v} C] in
/-- The colours of the middle level are those of the coupon of a filling. -/
theorem map_levelLabel (X Y : ℕ → C) :
    (levelPlaces g R).map (levelLabel R (footColour X Y)) =
      fillingRow g (RibbonDiagramB.ends R) fun j => X j := by
  rw [levelPlaces, List.map_append, List.map_map, List.map_map]
  refine congrArg₂ _ (List.ext_getElem (by simp) fun i h h' => by
    simp [levelLabel, RibbonDiagramB.rowEnd]) ?_
  exact (map_footColour_holeRow X Y (g + 1)).trans rfl

/-- A straight ribbon over a place. -/
abbrev lineFigure (c : C × Bool) (y a b : ℝ) : Figure C :=
  segFigure (fun _ => c) (Foot.back, 0) y a b

/-- **Straight ribbons over the places of the row.** -/
def rowLines (a b : ℝ) : Figure C :=
  ⨆ i, lineFigure (RibbonDiagramB.rowEnd R i)
    (cubePlace g (DGGPR.StateSpace.Handlebody.rowPlace _ i)) a b

/-- An affine change of the height moves straight ribbons. -/
theorem rowLines_map (t₀ t₁ a : ℝ) {b : ℝ} (hb : 0 < b) :
    (rowLines g R t₀ t₁).map (layerMap a b) = rowLines g R (a + b * t₀) (a + b * t₁) := by
  rw [rowLines, Figure.map_iSup]
  refine iSup_congr fun i => ?_
  have e : layerMap a b = fun p => (p.1, 0 + 1 * p.2.1, a + b * p.2.2) := by
    funext p
    simp [layerMap]
  rw [e, DefectTQFT.HandlebodyModel.segFigure_map _ _ _ _ _ _ _ _ hb]
  simp

/-- The left edge of the window of the coupon of a filling. -/
theorem window_cubePlace :
    0 < (3 * (g : ℝ) + 567 / 100) / (2 * (3 * g + 6)) ∧ 0 < cubePlace g (-(6 / 5)) ∧
      cubePlace g (-(6 / 5)) + (3 * (g : ℝ) + 567 / 100) / (2 * (3 * g + 6)) < 1 := by
  obtain ⟨h1, h2, h3⟩ := DefectTQFT.HandlebodyModel.hole_window g
  have hW : (0 : ℝ) < 3 * g + 6 := by positivity
  refine ⟨by positivity, by unfold cubePlace; linarith, ?_⟩
  rw [cubePlace, show (3 * (g : ℝ) + 567 / 100) / (2 * (3 * g + 6)) =
    (3 * (g : ℝ) + 567 / 100) / (3 * g + 6) / 2 by field_simp]
  linarith

omit [Category.{v} C] in
/-- The points of the middle level are over the coupon of a filling. -/
theorem levelAbscissa_mem_window {x : Fin (RibbonDiagramB.ends R).length ⊕ HoleFoot}
    (hx : x ∈ levelPlaces g R) :
    levelAbscissa g R x ∈ Ioo (cubePlace g (-(6 / 5)))
      (cubePlace g (-(6 / 5)) + (3 * (g : ℝ) + 567 / 100) / (2 * (3 * g + 6))) := by
  have hmono := DefectTQFT.HandlebodyModel.strictMono_cubePlace g
  have hW : (0 : ℝ) < 3 * g + 6 := by positivity
  have hend : cubePlace g (3 * g + 447 / 100) =
      cubePlace g (-(6 / 5)) + (3 * (g : ℝ) + 567 / 100) / (2 * (3 * g + 6)) := by
    simp only [cubePlace, DGGPR.StateSpace.Handlebody.xinv]
    field_simp
    ring
  rw [← hend]
  have hg := g.cast_nonneg (α := ℝ)
  rcases List.mem_append.1 hx with h | h
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
    obtain ⟨a, b⟩ := DGGPR.StateSpace.Handlebody.rowPlace_mem _ i
    exact ⟨hmono (by linarith), hmono (by linarith)⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
    obtain ⟨a, b⟩ := DefectTQFT.HandlebodyModel.endAbscissa_mem (g := g)
      (labels_holeRow_mem.1 hy).2
    exact ⟨hmono a, hmono b⟩

variable [MonoidalCategory C] [RightRigidCategory C] (X Y : ℕ → C)

/-- The object of the middle level is that of the coupon of a filling. -/
theorem evalObj_levelBoundary : (levelBoundary g R (footColour X Y)).evalObj =
    rowObj (fillingRow g (RibbonDiagramB.ends R) fun j => X j) := by
  refine congrArg RibbonGraphB.tensorList ?_
  rw [pointList_levelBoundary]
  refine (map_ptObj_point _ (levelAbscissa g R) (levelLabel R (footColour X Y))).trans ?_
  rw [map_levelLabel]
  refine List.map_congr_left fun a _ => ?_
  rcases a with ⟨V, _ | _⟩ <;> rfl

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The colour of an arrow does not see identifications of its ends. -/
theorem arrow_eqToHom_comp {A B A' B' : C} (f : A ⟶ B) (e : A' = A) (e' : B = B') :
    Arrow.mk (eqToHom e ≫ f ≫ eqToHom e') = Arrow.mk f := by
  subst e e'
  simp

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The lower half and its value.** -/
theorem exists_lowerDiagram (hθ : IsRibbon θ)
    (φ : 𝟙_ C ⟶ rowObj (fillingRow g (RibbonDiagramB.ends R) fun j => X j)) :
    ∃ S : Diagram (Boundary.empty : Boundary C) (levelBoundary g R (footColour X Y)),
      S.figure = ((rowLines g R (3 / 4) 1 ⊔ ⨆ x ∈ labels (holeRow (g + 1)),
          segFigure (footColour X Y) x (endPlace g x) (3 / 4) 1) ⊔
        (∅, {(unitSquare.domRestrict (flatPlaque (1 / 2, cubePlace g (-(6 / 5)), 1 / 4)
          ((3 * (g : ℝ) + 567 / 100) / (2 * (3 * g + 6))) (1 / 2)), Arrow.mk φ)})) ∧
      S.presentedVal hθ Boundary.isCentred_empty (isCentred_levelBoundary g R _) =
        eqToHom Boundary.evalObj_empty ≫ φ ≫ eqToHom (evalObj_levelBoundary g R X Y).symm := by
  set B := levelBoundary g R (footColour X Y)
  set f := eqToHom Boundary.evalObj_empty ≫ φ ≫ eqToHom (evalObj_levelBoundary g R X Y).symm
  obtain ⟨h1, h2, h3⟩ := window_cubePlace g
  have hwin : ∀ b ∈ B.pts, b.1.2 ∈ Ioo (cubePlace g (-(6 / 5)))
      (cubePlace g (-(6 / 5)) + (3 * (g : ℝ) + 567 / 100) / (2 * (3 * g + 6))) := by
    rintro _ ⟨x, hx, rfl⟩
    exact levelAbscissa_mem_window g R hx
  refine ⟨windowCoupon (t := 1 / 4) (h := 1 / 2) (isCentred_levelBoundary g R _) f h1
    (by norm_num) h2 h3 (by norm_num) (by norm_num) hwin, ?_,
    DefectTQFT.HandlebodyModel.presentedVal_windowCoupon _ _ _ _ _ _ _ _ _ hθ⟩
  have hlen : B.pointList.length = (levelPlaces g R).length := by
    simp [B, pointList_levelBoundary]
  have hsup : (⨆ j : Fin B.pointList.length, curveFigure
      (vsegment (1 / 2, (B.pointList.get j).1.2) (1 / 4 + 1 / 2) 1)
      (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
      (outward (B.pointList.get j).2.2.2) (B.pointList.get j).2.2.1 : Figure C) =
      rowLines g R (3 / 4) 1 ⊔ ⨆ x ∈ labels (holeRow (g + 1)),
        segFigure (footColour X Y) x (endPlace g x) (3 / 4) 1 := by
    have hget : ∀ j : Fin B.pointList.length, curveFigure
        (vsegment (1 / 2, (B.pointList.get j).1.2) (1 / 4 + 1 / 2) 1)
        (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
        (outward (B.pointList.get j).2.2.2) (B.pointList.get j).2.2.1 =
        lineFigure (levelLabel R (footColour X Y) ((levelPlaces g R).get (j.cast hlen)))
          (levelAbscissa g R ((levelPlaces g R).get (j.cast hlen))) (3 / 4) 1 := fun j => by
      have e : B.pointList.get j =
          levelPoint g R (footColour X Y) ((levelPlaces g R).get (j.cast hlen)) := by
        simp [B, pointList_levelBoundary]
      rw [e, show (1 / 4 + 1 / 2 : ℝ) = 3 / 4 by norm_num]
      exact DefectTQFT.HandlebodyModel.curveFigure_vsegment
        (fun _ => levelLabel R (footColour X Y) ((levelPlaces g R).get (j.cast hlen)))
        (Foot.back, 0) (by norm_num)
    rw [iSup_congr hget]
    refine ((Equiv.iSup_comp (finCongr hlen) (g := fun i => lineFigure
      (levelLabel R (footColour X Y) ((levelPlaces g R).get i))
      (levelAbscissa g R ((levelPlaces g R).get i)) (3 / 4) 1)).trans
      (DefectTQFT.HandlebodyModel.iSup_get (levelPlaces g R) fun x => lineFigure
        (levelLabel R (footColour X Y) x) (levelAbscissa g R x) (3 / 4) 1)).trans ?_
    rw [levelPlaces, DefectTQFT.HandlebodyModel.iSup_mem_append, _root_.DGGPR.iSup_mem_map,
      _root_.DGGPR.iSup_mem_map]
    refine congrArg₂ _ ?_ rfl
    exact le_antisymm (iSup₂_le fun i _ => le_iSup_of_le i le_rfl)
      (iSup_le fun i => le_iSup₂_of_le i (List.mem_finRange i) le_rfl)
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sup, ← hsup, Prod.fst_iSup, iSup_eq_iUnion]
    refine Eq.trans ?_ (union_empty _).symm
    ext z
    rw [mem_iUnion]
    rfl
  · rw [Prod.snd_sup, Prod.snd_sup]
    have e : ((⨆ x ∈ labels (holeRow (g + 1)),
        segFigure (footColour X Y) x (endPlace g x) (3 / 4) 1 : Figure C)).2 = ∅ := by
      simp [Prod.snd_iSup, segFigure]
    have e' : (rowLines g R (3 / 4) 1).2 = ∅ := by
      simp [rowLines, Prod.snd_iSup, segFigure]
    rw [e, e']
    refine Eq.trans ?_ ((congrArg (· ∪ _) (union_self ∅)).trans (empty_union _)).symm
    change range _ = _
    refine (range_unique (ι := Fin 1)).trans ?_
    refine congrArg (fun z => ({(_, z)} : Set _)) ?_
    exact (arrow_eqToHom_comp _ _ _).trans (arrow_eqToHom_comp _ _ _)

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The linking feet do not see the colours of the loops round the holes. -/
theorem feetPart_eq (X' : ℕ → C) (Ly : Figure C) : feetPart g X' Y Ly = feetPart g X Y Ly := by
  have hc : ∀ x ∈ labels (linkRow (g + 1)), footColour X' Y x = footColour X Y x := by
    rintro ⟨k, j⟩ hx
    rcases (labels_linkRow_mem.1 hx).1 with rfl | rfl <;> rfl
  have harch : ∀ X : ℕ → C, (linkArchesAlone X Y g).diagram.figure =
      ⨆ j : Fin (g + 1), curveFigure (DefectTQFT.HandlebodyModel.capCurve g .back j)
        (fun _ => (1, 0, 0)) (outward false) (Y j) := fun X =>
    (DefectTQFT.HandlebodyModel.figure_capData X Y g (k := .back)
      (L := labels (linkRow (g + 1))) (l := []) _ _ _ _ _ _ _).trans (by simp [footColour])
  simp only [feetPart, restLanes, DefectTQFT.HandlebodyModel.figure_stepLanes]
  rw [harch X', harch X]
  exact congrArg₂ _ (congrArg (Figure.map _) (iSup_congr fun x => iSup_congr fun hx => by
    rw [hc x hx])) rfl

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The part outside with a given middle layer does not see the colours of the loops round the
holes. -/
theorem linkPartWith_eq (X' : ℕ → C)
    (f : RibbonDiagramB.obj R ⟶ labelObj (footColour X Y) (linkRow (g + 1))) (Ly : Figure C)
    (e : labelObj (footColour X Y) (linkRow (g + 1)) =
      labelObj (footColour X' Y) (linkRow (g + 1)))
    (hrow : labelRow (footColour X Y) (linkRow (g + 1)) =
      labelRow (footColour X' Y) (linkRow (g + 1))) :
    linkPartWith g R X' Y (f ≫ eqToHom e) Ly = linkPartWith g R X Y f Ly := by
  have key : ∀ {R₁ R₂ : FreeMonoidalCategory (C × Bool)} (_ : R₁ = R₂)
      (e : RibbonDiagramB.obj R₁ = RibbonDiagramB.obj R₂)
      (f : RibbonDiagramB.obj R ⟶ RibbonDiagramB.obj R₁),
      rowPart g R R₂ (f ≫ eqToHom e) = rowPart g R R₁ f := by
    rintro R₁ _ rfl e f
    simp
  rw [linkPartWith, linkPartWith, key hrow e f, feetPart_eq g X Y X' Ly]

omit [MonoidalCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  [BraidedCategory C] in
/-- The slide of the linking feet does not see the colours of the loops round the holes. -/
theorem linkSlide_eq (X' : ℕ → C) : linkSlide g X' Y = linkSlide g X Y := by
  simp only [linkSlide, slideLanes, DefectTQFT.HandlebodyModel.figure_stepLanes]
  refine iSup_congr fun x => iSup_congr fun hx => ?_
  obtain ⟨k, j⟩ := x
  rcases (labels_linkRow_mem.1 hx).1 with rfl | rfl <;> rfl

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- **The part outside does not see the colours of the loops round the holes.** -/
theorem linkPart_eq (X' : ℕ → C)
    (f : RibbonDiagramB.obj R ⟶ labelObj (footColour X Y) (linkRow (g + 1)))
    (e : labelObj (footColour X Y) (linkRow (g + 1)) =
      labelObj (footColour X' Y) (linkRow (g + 1)))
    (hrow : labelRow (footColour X Y) (linkRow (g + 1)) =
      labelRow (footColour X' Y) (linkRow (g + 1))) :
    linkPart g R X' Y (f ≫ eqToHom e) = linkPart g R X Y f := by
  rw [linkPart, linkSlide_eq g X Y X', linkPartWith_eq g R X Y X' f _ e hrow, linkPart]

/-- The part outside the handlebody with any diagram from the row to the starts of the linking feet
and any layer between the starts and the ends of the feet in place of their slide. -/
theorem exists_linkDiagramOver (hθ : IsRibbon θ) {P M : Boundary C}
    (hP : P.pts = footPoint (footColour X Y) (startPlace g) '' {x | x ∈ labels (linkRow (g + 1))})
    (hM : M.pts = footPoint (footColour X Y) (endPlace g) '' {x | x ∈ labels (linkRow (g + 1))})
    (D : Diagram (rowLevel g R (footColour X Y)) P) (L : Diagram P M) :
    ∃ Γ : Diagram (rowLevel g R (footColour X Y)) (Boundary.empty : Boundary C),
      Γ.figure = rowLines g R 0 (1 / 2) ⊔
        (D.figure.map (layerMap 0 (1 / 4)) ⊔ feetPart g X Y L.figure).map (squeeze true) := by
  have hB := isCentred_rowLevel g R (footColour X Y)
  have hrow : (rowLevel g R (footColour X Y)).pointList =
      (List.finRange (RibbonDiagramB.ends R).length).map fun i =>
        ((1 / 2, cubePlace g (DGGPR.StateSpace.Handlebody.rowPlace _ i)), (1, 0),
          RibbonDiagramB.rowEnd R i) := pointList_rowLevel g R _
  obtain ⟨D₀, hD₀, -⟩ := exists_slideDiagram hθ hB hB hrow hrow rfl
  have key : ∀ {B : Boundary C} (D : Diagram B (Boundary.empty : Boundary C)),
      B.pts = footPoint (footColour X Y) (endPlace g) '' {x | x ∈ labels (linkRow (g + 1))} →
      ∃ D' : Diagram M (Boundary.empty : Boundary C), D'.figure = D.figure := fun D h => by
    obtain rfl := Boundary.eq_of_pts_eq (hM.trans h.symm)
    exact ⟨D, rfl⟩
  obtain ⟨D₄, hD₄⟩ := key (linkArchesAlone X Y g).diagram rfl
  obtain ⟨S, hS⟩ := MovingPoints.exists_diagram (labelTracks (footColour X Y)
      (restLanes (g := g) (l := labels (linkRow (g + 1)))
        (fun _ h => (labels_linkRow_mem.1 h).2) (DefectTQFT.HandlebodyModel.nodup_linkRow g))
      (labels (linkRow (g + 1))).get) P P
    (hP.trans (DefectTQFT.HandlebodyModel.boundary_restLanes _ _ (Or.inl rfl)).symm)
    (hP.trans (DefectTQFT.HandlebodyModel.boundary_restLanes _ _ (Or.inr rfl)).symm)
  have hPc := DefectTQFT.HandlebodyModel.isCentred_of_pts hP
  obtain ⟨H, hfig, -⟩ := exists_layers hθ hB hPc hPc
    (DefectTQFT.HandlebodyModel.isCentred_of_pts hM) Boundary.isCentred_empty
    Boundary.isCentred_empty D S L D₄ (Diagram.void rfl rfl)
  obtain ⟨Γ, hΓ⟩ := D₀.exists_isStack H
  refine ⟨Γ, ?_⟩
  rw [show Γ.figure = D₀.figure.map (squeeze false) ⊔ H.figure.map (squeeze true) from
    Prod.ext hΓ.1 hΓ.2, hD₀]
  refine congrArg₂ _ ?_ (congrArg (Figure.map _) ?_)
  · have e : squeeze false = layerMap 0 (1 / 2) := by
      funext p
      simp [squeeze, layerMap, level]
      ring
    rw [e, show slideFigure (List.finRange (RibbonDiagramB.ends R).length)
        (fun i => cubePlace g (DGGPR.StateSpace.Handlebody.rowPlace _ i))
        (fun i => cubePlace g (DGGPR.StateSpace.Handlebody.rowPlace _ i))
        (RibbonDiagramB.rowEnd R) = rowLines g R 0 1 from ?_, rowLines_map g R 0 1 0 (by norm_num)]
    · norm_num
    · simp only [slideFigure, slideCurve_self]
      exact le_antisymm (iSup₂_le fun i _ => le_iSup_of_le i le_rfl)
        (iSup_le fun i => le_iSup₂_of_le i (List.mem_finRange i) le_rfl)
  have e0 : Figure.map (layerMap (1 / 2) (1 / 2)) ((∅, ∅) : Figure C) = ⊥ := by
    simp [Figure.map]
    rfl
  refine hfig.trans ((sup_of_le_left ?_).trans ?_)
  · exact (((congrArg (Figure.map _) (Diagram.void_figure _ _)).trans e0).le).trans bot_le
  rw [hS, hD₄, feetPart]

/-- The part outside the handlebody with any layer between the starts and the ends of the linking
feet in place of their slide. -/
theorem exists_linkDiagramWith (hθ : IsRibbon θ)
    (f : RibbonDiagramB.obj R ⟶ labelObj (footColour X Y) (linkRow (g + 1))) {P M : Boundary C}
    (hP₁ : P.pts = footPoint (footColour X Y) (startPlace g) '' {x | x ∈ labels (linkRow (g + 1))})
    (hM₁ : M.pts = footPoint (footColour X Y) (endPlace g) '' {x | x ∈ labels (linkRow (g + 1))})
    (L₁ : Diagram P M) {Ly : Figure C} (hL₁ : L₁.figure = Ly) :
    ∃ Γ : Diagram (rowLevel g R (footColour X Y)) (Boundary.empty : Boundary C),
      Γ.figure = rowLines g R 0 (1 / 2) ⊔ (linkPartWith g R X Y f Ly).map (squeeze true) := by
  have hdet : 0 < Block.lHalf.det := by norm_num [Block.lHalf, Block.det_rect]
  have hm : ∀ p ∈ openSquare, Block.lHalf.app p ∈ openSquare :=
    fun p hp => Block.isRect_lHalf.app_mem hp
  have hleft : ((RibbonDiagramB.boundary R).moveBy Block.lHalf hdet hm).pointList =
      (List.finRange (RibbonDiagramB.ends R).length).map fun i =>
        ((1 / 2, RibbonDiagramB.rowY R i / 2), (1, 0), RibbonDiagramB.rowEnd R i) := by
    rw [Boundary.pointList_moveBy _ Block.isRect_lHalf, pointList_boundary, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp [Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect]
    ring
  have hL : ((RibbonDiagramB.boundary R).moveBy Block.lHalf hdet hm).IsCentred :=
    (RibbonDiagramB.isCentred_boundary R).moveBy hdet hm
      (fun p => by simp [Block.lHalf, Block.app_rect]) (by simp [Block.lHalf, Block.lin_rect])
  have hrow : (rowLevel g R (footColour X Y)).pointList =
      (List.finRange (RibbonDiagramB.ends R).length).map fun i =>
        ((1 / 2, cubePlace g (DGGPR.StateSpace.Handlebody.rowPlace _ i)), (1, 0),
          RibbonDiagramB.rowEnd R i) := pointList_rowLevel g R _
  obtain ⟨E, hE, -⟩ := exists_slideDiagram hθ (isCentred_rowLevel g R _) hL hrow hleft
    (congrArg RibbonGraphB.tensorList (by rw [hrow, hleft, map_ptObj_point, map_ptObj_point]))
  obtain ⟨Dc, hDc, -⟩ := exists_couponDiagram g R X Y hθ f
  obtain ⟨D₁, hD₁⟩ := E.exists_isStack (Dc.moveBy Block.lHalf hdet hm)
  obtain rfl : P = (linkBoundary g (footColour X Y)).moveBy Block.lHalf hdet hm :=
    Boundary.eq_of_pts_eq (hP₁.trans ((image_image _ _ _).trans (image_congr fun x _ => by
      simp [footPoint, Block.lHalf, Block.app_rect, Block.lin_rect])).symm)
  obtain ⟨Γ, hΓ⟩ := exists_linkDiagramOver g R X Y hθ hP₁ hM₁ D₁ L₁
  have hrowPart : D₁.figure.map (layerMap 0 (1 / 4)) = rowPart g R _ f := by
    have hsq : ∀ top, Differentiable ℝ (squeeze top) := fun top p =>
      (hasFDerivAt_squeeze top p).differentiableAt
    have hlay := DefectTQFT.HandlebodyModel.differentiable_layerMap
    rw [show D₁.figure = E.figure.map (squeeze false) ⊔
      (Dc.moveBy Block.lHalf hdet hm).figure.map (squeeze true) from Prod.ext hD₁.1 hD₁.2,
      hE, Diagram.figure_moveBy, hDc, Figure.map_sup, Figure.map_map (hsq _) (hlay _ _),
      Figure.map_map (hsq _) (hlay _ _), rowPart]
    congr 2 <;> (funext p; simp [layerMap, squeeze, level]; ring)
  exact ⟨Γ, by rw [hΓ, hrowPart, hL₁, linkPartWith]⟩

/-- **The part outside the handlebody**: straight ribbons from the row into the linking part. -/
theorem exists_linkDiagram (hθ : IsRibbon θ)
    (f : RibbonDiagramB.obj R ⟶ labelObj (footColour X Y) (linkRow (g + 1))) :
    ∃ Γ : Diagram (rowLevel g R (footColour X Y)) (Boundary.empty : Boundary C),
      Γ.figure = rowLines g R 0 (1 / 2) ⊔ (linkPart g R X Y f).map (squeeze true) := by
  have hsl := @DefectTQFT.HandlebodyModel.boundary_slideLanes g C (footColour X Y)
    (labels (linkRow (g + 1))) (fun _ h => (labels_linkRow_mem.1 h).2)
    (DefectTQFT.HandlebodyModel.nodup_linkRow g)
  obtain ⟨L₁, hL₁⟩ := MovingPoints.exists_diagram (labelTracks (footColour X Y)
      (slideLanes (g := g) (l := labels (linkRow (g + 1))) (fun _ h => (labels_linkRow_mem.1 h).2)
        (DefectTQFT.HandlebodyModel.nodup_linkRow g))
      (labels (linkRow (g + 1))).get) _ _ rfl rfl
  exact exists_linkDiagramWith g R X Y hθ f (hsl false) (hsl true) L₁ hL₁

end FieldTheoryResults.DGGPR

end
