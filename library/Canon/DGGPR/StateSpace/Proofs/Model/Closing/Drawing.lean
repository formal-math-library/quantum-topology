/-
The drawing of a closing: the coupon of a filling below, linking loops and a coupon to the row
above.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Closing.Cofilling
import Canon.DGGPR.StateSpace.Proofs.Model.Closing.Layers
import Canon.DGGPR.StateSpace.Proofs.Model.Closing.Slide
import Canon.Lemmas.FurtherTheory.DGGPR.Bichrome.Recolour
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonGraph.Eval.Drawing.CouponValue

/-!
# The drawing of a closing

At the middle level of the drawing are the points of the row, at their places, and the feet of
the loops round the holes.  Above it the points of the row slide to the left of all holes and
enter a coupon on the linking feet; these slide into the holes as in the closing of handlebodies
without rows.

## Main definitions

* `FieldTheoryResults.DGGPR.levelBoundary`, `FieldTheoryResults.DGGPR.rowLevel`: the points of the middle level, all
  of them and those of the row alone.
* `FieldTheoryResults.DGGPR.linkPart`, `FieldTheoryResults.DGGPR.holePart`: the figure above the level in two parts.

## Main results

* `FieldTheoryResults.DGGPR.exists_upperDiagram`: the upper half and its value, and
  `FieldTheoryResults.DGGPR.exists_upperDiagramWith` with any layer in place of the slide.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB TensorCat
open LatticeConjectures.Skein LatticeConjectures.Skein.LabelledLanes
open DefectTQFT.HandlebodyModel (HoleFoot Foot footPoint footColour holeRow linkRow slotRow endPlace
  startPlace cubePlace layerMap segFigure linkBoundary holeBoundary slotBoundary archBoundary
  linkArches linkArchesAlone holeArches linkLanesValue capHoleValue capArchValue
  labels_holeRow_mem labels_linkRow_mem restLanes slideLanes)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {C : Type u} [Category.{v} C]

/-! ### Lists of the points of rows -/

omit [Category.{v} C] in
/-- The points of the boundary of a row, in order. -/
theorem pointList_boundary (X : FreeMonoidalCategory (C × Bool)) :
    (RibbonDiagramB.boundary X).pointList = (List.finRange (RibbonDiagramB.ends X).length).map
      fun j => ((1 / 2, RibbonDiagramB.rowY X j), (1, 0), RibbonDiagramB.rowEnd X j) := by
  refine (Boundary.eq_pointList _ (List.pairwise_map.2 ((List.pairwise_lt_finRange _).imp
    fun h => Or.inl (RibbonDiagramB.strictMono_rowY X h))) fun z => ?_).symm
  rw [RibbonDiagramB.mem_boundary_pts_iff, List.mem_map]
  exact ⟨fun ⟨j, _, e⟩ => ⟨j, e.symm⟩, fun ⟨j, e⟩ => ⟨j, List.mem_finRange j, e.symm⟩⟩

omit [Category.{v} C] in
/-- The entries of a row of labels are their colours. -/
theorem ends_labelRow {ι : Type*} (pt : ι → C × Bool) : ∀ W : FreeMonoidalCategory ι,
    RibbonDiagramB.ends (labelRow pt W) = (labels W).map pt
  | FreeMonoidalCategory.of _ => rfl
  | FreeMonoidalCategory.unit => rfl
  | FreeMonoidalCategory.tensor X Y => by
    change RibbonDiagramB.ends (labelRow pt X) ++ RibbonDiagramB.ends (labelRow pt Y) =
      (labels X ++ labels Y).map pt
    rw [ends_labelRow pt X, ends_labelRow pt Y, List.map_append]

/-! ### The middle level -/

variable (g : ℕ) (R : FreeMonoidalCategory (C × Bool)) (pt : HoleFoot → C × Bool)

/-- The labels of the middle level: the row, and then the feet round the holes. -/
def levelPlaces : List (Fin (RibbonDiagramB.ends R).length ⊕ HoleFoot) :=
  (List.finRange (RibbonDiagramB.ends R).length).map Sum.inl ++
    (labels (holeRow (g + 1))).map Sum.inr

/-- The abscissa of a point of the middle level. -/
def levelAbscissa : Fin (RibbonDiagramB.ends R).length ⊕ HoleFoot → ℝ :=
  Sum.elim (fun i => cubePlace g (DGGPR.StateSpace.Handlebody.rowPlace _ i)) (endPlace g)

/-- The signed colour of a point of the middle level. -/
def levelLabel : Fin (RibbonDiagramB.ends R).length ⊕ HoleFoot → C × Bool :=
  Sum.elim (RibbonDiagramB.rowEnd R) pt

omit [Category.{v} C] in
/-- A place of a row is left of the holes. -/
theorem cubePlace_rowPlace_lt {n : ℕ} (i : Fin n) {x : HoleFoot}
    (hx : x ∈ labels (holeRow (g + 1))) :
    cubePlace g (DGGPR.StateSpace.Handlebody.rowPlace n i) < endPlace g x := by
  refine DefectTQFT.HandlebodyModel.strictMono_cubePlace g ?_
  have h := (DGGPR.StateSpace.Handlebody.rowPlace_mem n i).2
  obtain ⟨f, j⟩ := x
  have : (0 : ℝ) ≤ j := j.cast_nonneg
  rcases (labels_holeRow_mem.1 hx).1 with rfl | rfl <;>
    simp only [DefectTQFT.HandlebodyModel.endAbscissa] <;> linarith

omit [Category.{v} C] in
theorem pairwise_levelAbscissa :
    (levelPlaces g R).Pairwise fun x y => levelAbscissa g R x < levelAbscissa g R y := by
  refine List.pairwise_append.2 ⟨List.pairwise_map.2 ((List.pairwise_lt_finRange _).imp fun h =>
      DefectTQFT.HandlebodyModel.strictMono_cubePlace g
        (DGGPR.StateSpace.Handlebody.strictMono_rowPlace _ h)),
    List.pairwise_map.2 DefectTQFT.HandlebodyModel.pairwise_holeRow, ?_⟩
  intro a ha b hb
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
  exact cubePlace_rowPlace_lt g i hx

omit [Category.{v} C] in
theorem levelAbscissa_mem {x : Fin (RibbonDiagramB.ends R).length ⊕ HoleFoot}
    (hx : x ∈ levelPlaces g R) : levelAbscissa g R x ∈ Ioo (0 : ℝ) 1 := by
  rcases List.mem_append.1 hx with h | h
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
    obtain ⟨a, b⟩ := DGGPR.StateSpace.Handlebody.rowPlace_mem _ i
    obtain ⟨c, d⟩ := DefectTQFT.HandlebodyModel.half_lt_cubePlace g (q :=
      DGGPR.StateSpace.Handlebody.rowPlace _ i) (by linarith)
      (by linarith [g.cast_nonneg (α := ℝ)])
    exact ⟨lt_trans (by norm_num : (0 : ℝ) < 1 / 2) c, d⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
    obtain ⟨c, d⟩ := DefectTQFT.HandlebodyModel.endPlace_mem (labels_holeRow_mem.1 hy).2
    exact ⟨lt_trans (by norm_num : (0 : ℝ) < 1 / 2) c, d⟩

/-- A point of the middle level. -/
def levelPoint (x : Fin (RibbonDiagramB.ends R).length ⊕ HoleFoot) :
    (ℝ × ℝ) × (ℝ × ℝ) × C × Bool :=
  ((1 / 2, levelAbscissa g R x), (1, 0), levelLabel R pt x)

/-- **The middle level.** -/
def levelBoundary : Boundary C where
  pts := levelPoint g R pt '' {x | x ∈ levelPlaces g R}
  finite := (levelPlaces g R).finite_toSet.image _
  mem_openSquare := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨by norm_num [levelPoint], by norm_num [levelPoint]⟩, levelAbscissa_mem g R hx⟩
  framing_ne_zero := by
    rintro _ ⟨x, -, rfl⟩ h
    exact one_ne_zero (α := ℝ) (congrArg Prod.fst h)
  position_injective := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    have hp : levelAbscissa g R x = levelAbscissa g R y := congrArg Prod.snd h
    by_contra hne
    have hne' : x ≠ y := fun e => hne (e ▸ rfl)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    rcases lt_trichotomy i j with l | l | l
    · exact (List.pairwise_iff_getElem.1 (pairwise_levelAbscissa g R) i j hi hj l).ne hp
    · exact hne' (by subst l; rfl)
    · exact (List.pairwise_iff_getElem.1 (pairwise_levelAbscissa g R) j i hj hi l).ne hp.symm

omit [Category.{v} C] in
theorem isCentred_levelBoundary : (levelBoundary g R pt).IsCentred := by
  rintro _ ⟨x, -, rfl⟩
  exact ⟨rfl, rfl⟩

omit [Category.{v} C] in
theorem pointList_levelBoundary :
    (levelBoundary g R pt).pointList = (levelPlaces g R).map (levelPoint g R pt) :=
  (Boundary.eq_pointList _
    (List.pairwise_map.2 ((pairwise_levelAbscissa g R).imp fun h => Or.inl h))
    fun z => by
      show _ ↔ z ∈ levelPoint g R pt '' _
      rw [List.mem_map]
      rfl).symm

/-- The points of the row at their places. -/
def rowLevel : Boundary C where
  pts := range fun i => levelPoint g R pt (Sum.inl i)
  finite := finite_range _
  mem_openSquare := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨by norm_num [levelPoint], by norm_num [levelPoint]⟩, levelAbscissa_mem g R
      (List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩))⟩
  framing_ne_zero := by
    rintro _ ⟨i, rfl⟩ h
    exact one_ne_zero (α := ℝ) (congrArg Prod.fst h)
  position_injective := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rw [(DGGPR.StateSpace.Handlebody.strictMono_rowPlace _).injective
      ((DefectTQFT.HandlebodyModel.strictMono_cubePlace g).injective (congrArg Prod.snd h))]

omit [Category.{v} C] in
theorem isCentred_rowLevel : (rowLevel g R pt).IsCentred := by
  rintro _ ⟨x, rfl⟩
  exact ⟨rfl, rfl⟩

omit [Category.{v} C] in
theorem pointList_rowLevel : (rowLevel g R pt).pointList =
    (List.finRange (RibbonDiagramB.ends R).length).map fun i => levelPoint g R pt (Sum.inl i) :=
  (Boundary.eq_pointList _
    (List.pairwise_map.2 ((List.pairwise_lt_finRange _).imp fun h => Or.inl
      (DefectTQFT.HandlebodyModel.strictMono_cubePlace g
        (DGGPR.StateSpace.Handlebody.strictMono_rowPlace _ h))))
    fun z => by
      show _ ↔ z ∈ range _
      rw [List.mem_map, mem_range]
      exact ⟨fun ⟨i, _, e⟩ => ⟨i, e⟩, fun ⟨i, e⟩ => ⟨i, List.mem_finRange i, e⟩⟩).symm

/-! ### The figures above the level -/

/-- The place of the linking foot `j` over the coupon on the linking feet. -/
def linkStart (j : ℕ) : ℝ :=
  2 * startPlace g ((labels (linkRow (g + 1))).getD j (Foot.back, 0))

variable [MonoidalCategory C] [RightRigidCategory C]

/-- The coupon on the linking feet in its window. -/
def couponPart (R' : FreeMonoidalCategory (C × Bool))
    (f : RibbonDiagramB.obj R ⟶ RibbonDiagramB.obj R') : Figure C :=
  (RibbonDiagramB.figure (RibbonDiagramB.coupon R R' f)).map (squeeze false) ⊔
    (slideFigure (List.finRange (RibbonDiagramB.ends R').length) (RibbonDiagramB.rowY R')
      (fun j => linkStart g j.1) (RibbonDiagramB.rowEnd R')).map (squeeze true)

/-- The slide of the row and the coupon on the linking feet. -/
def rowPart (R' : FreeMonoidalCategory (C × Bool))
    (f : RibbonDiagramB.obj R ⟶ RibbonDiagramB.obj R') : Figure C :=
  (slideFigure (List.finRange (RibbonDiagramB.ends R).length)
      (fun i => cubePlace g (DGGPR.StateSpace.Handlebody.rowPlace _ i))
      (fun i => RibbonDiagramB.rowY R i / 2) (RibbonDiagramB.rowEnd R)).map
        (layerMap 0 (1 / 8)) ⊔
    ((couponPart g R R' f).map (Block.tube fun _ => Block.lHalf)).map
      (layerMap (1 / 8) (1 / 8))

variable (X Y : ℕ → C)

/-- The linking feet above the layer of the row, with any layer in place of their slide. -/
def feetPart (Ly : Figure C) : Figure C :=
  (labelTracks (footColour X Y) (restLanes (g := g)
      (fun _ h => (labels_linkRow_mem.1 h).2) (DefectTQFT.HandlebodyModel.nodup_linkRow g))
      (labels (linkRow (g + 1))).get).figure.map (layerMap (1 / 4) (1 / 8)) ⊔
    (Ly.map (layerMap (3 / 8) (1 / 16)) ⊔
      (linkArchesAlone X Y g).diagram.figure.map (layerMap (7 / 16) (1 / 16)))

/-- The part above the level without the loops round the holes, with any layer in place of the
slide of the linking feet. -/
def linkPartWith (f : RibbonDiagramB.obj R ⟶ labelObj (footColour X Y) (linkRow (g + 1)))
    (Ly : Figure C) : Figure C :=
  rowPart g R _ f ⊔ feetPart g X Y Ly

/-- The slide of the linking feet. -/
def linkSlide : Figure C :=
  (labelTracks (footColour X Y) (slideLanes (g := g)
    (fun _ h => (labels_linkRow_mem.1 h).2) (DefectTQFT.HandlebodyModel.nodup_linkRow g))
    (labels (linkRow (g + 1))).get).figure

/-- **The part above the level without the loops round the holes.** -/
def linkPart (f : RibbonDiagramB.obj R ⟶ labelObj (footColour X Y) (linkRow (g + 1))) : Figure C :=
  linkPartWith g R X Y f (linkSlide g X Y)

/-- The loops round the holes above the level. -/
def holePart : Figure C :=
  (⨆ x ∈ labels (holeRow (g + 1)), segFigure (footColour X Y) x (endPlace g x) 0 (1 / 2)) ⊔
    (holeArches g X Y).diagram.figure.map (layerMap (1 / 2) (1 / 2))

/-! ### The diagrams -/

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
theorem map_ptObj_point {ι : Type*} (l : List ι) (p : ι → ℝ) (c : ι → C × Bool) :
    (l.map fun x => (((1 : ℝ) / 2, p x), ((1 : ℝ), (0 : ℝ)), c x)).map Boundary.ptObj =
      (l.map c).map RibbonDiagramB.signedObj := by
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  have key : ∀ q : C × Bool, Boundary.ptObj (((1 : ℝ) / 2, p x), ((1 : ℝ), (0 : ℝ)), q) =
      RibbonDiagramB.signedObj q := by rintro ⟨_, _ | _⟩ <;> rfl
  exact key (c x)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [BraidedCategory C] in
theorem startPlace_holeRow {x : HoleFoot} (hx : x ∈ labels (holeRow (g + 1))) :
    startPlace g x = endPlace g x := by
  obtain ⟨f, j⟩ := x
  rcases (labels_holeRow_mem.1 hx).1 with rfl | rfl <;> rfl

/-- The slide of the middle level to the two windows. -/
theorem exists_levelSlide (hθ : IsRibbon θ) :
    ∃ D : Diagram (levelBoundary g R (footColour X Y))
        ((RibbonDiagramB.boundary R).tensor (holeBoundary g (footColour X Y))),
      D.figure = slideFigure (List.finRange (RibbonDiagramB.ends R).length)
          (fun i => cubePlace g (DGGPR.StateSpace.Handlebody.rowPlace _ i))
          (fun i => RibbonDiagramB.rowY R i / 2) (RibbonDiagramB.rowEnd R) ⊔
        (⨆ x ∈ labels (holeRow (g + 1)), segFigure (footColour X Y) x (endPlace g x) 0 1) ∧
      ∀ (hA : (levelBoundary g R (footColour X Y)).IsCentred)
        (hB : ((RibbonDiagramB.boundary R).tensor
          (holeBoundary g (footColour X Y))).IsCentred)
        (e : (levelBoundary g R (footColour X Y)).evalObj =
          ((RibbonDiagramB.boundary R).tensor (holeBoundary g (footColour X Y))).evalObj),
        D.presentedVal hθ hA hB = eqToHom e := by
  have hC : (holeBoundary g (footColour X Y)).IsCentred :=
    DefectTQFT.HandlebodyModel.isCentred_of_pts rfl
  have hR := RibbonDiagramB.isCentred_boundary R
  set a := levelAbscissa g R
  set b : Fin (RibbonDiagramB.ends R).length ⊕ HoleFoot → ℝ :=
    Sum.elim (fun i => RibbonDiagramB.rowY R i / 2) (endPlace g)
  set c := levelLabel R (footColour X Y)
  have ha : (levelBoundary g R (footColour X Y)).pointList =
      (levelPlaces g R).map fun x => ((1 / 2, a x), (1, 0), c x) := pointList_levelBoundary g R _
  have hb : ((RibbonDiagramB.boundary R).tensor (holeBoundary g (footColour X Y))).pointList =
      (levelPlaces g R).map fun x => ((1 / 2, b x), (1, 0), c x) := by
    rw [Boundary.pointList_tensor, pointList_boundary,
      DefectTQFT.HandlebodyModel.pointList_of_pts (p := fun x => 2 * startPlace g x - 1) rfl
        (fun _ => Iff.rfl) (DefectTQFT.HandlebodyModel.pairwise_holeBoundary g),
      levelPlaces, List.map_append]
    refine congrArg₂ _ ?_ ?_
    · rw [List.map_map, List.map_map]
      refine List.map_congr_left fun i _ => ?_
      simp [Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect, b, c, levelLabel]
      ring
    · rw [List.map_map, List.map_map]
      refine List.map_congr_left fun x hx => ?_
      simp [Boundary.movePt, footPoint, Block.rHalf, Block.app_rect, Block.lin_rect, b, c,
        levelLabel, startPlace_holeRow g hx]
      ring
  have e : (levelBoundary g R (footColour X Y)).evalObj =
      ((RibbonDiagramB.boundary R).tensor (holeBoundary g (footColour X Y))).evalObj :=
    congrArg RibbonGraphB.tensorList (by rw [ha, hb, map_ptObj_point, map_ptObj_point])
  obtain ⟨D, hD, hv⟩ := exists_slideDiagram hθ (isCentred_levelBoundary g R _) (hR.tensor hC)
    ha hb e
  refine ⟨D, hD.trans ?_, fun _ _ _ => hv⟩
  rw [slideFigure, levelPlaces, DefectTQFT.HandlebodyModel.iSup_mem_append]
  rw [_root_.DGGPR.iSup_mem_map, _root_.DGGPR.iSup_mem_map]
  refine congrArg₂ _ rfl (iSup_congr fun x => iSup_congr fun _ => ?_)
  simp only [a, b, c, levelAbscissa, levelLabel, Sum.elim_inr, slideCurve_self]
  rfl

/-- The coupon on the linking feet, with its value. -/
theorem exists_couponDiagram (hθ : IsRibbon θ)
    (f : RibbonDiagramB.obj R ⟶ labelObj (footColour X Y) (linkRow (g + 1))) :
    ∃ D : Diagram (RibbonDiagramB.boundary R) (linkBoundary g (footColour X Y)),
      D.figure = couponPart g R _ f ∧
      ∀ (hA : (RibbonDiagramB.boundary R).IsCentred)
        (hB : (linkBoundary g (footColour X Y)).IsCentred)
        (eR : (RibbonDiagramB.boundary R).pointList.map Boundary.ptObj =
          RibbonDiagramB.endObjs R)
        (eA : (linkBoundary g (footColour X Y)).pointList.map Boundary.ptObj =
          RibbonDiagramB.endObjs (labelRow (footColour X Y) (linkRow (g + 1)))),
        D.presentedVal hθ hA hB =
          (rowComparison _ _ eR).hom ≫ f ≫ (rowComparison _ _ eA).inv := by
  set R' := labelRow (footColour X Y) (linkRow (g + 1)) with hR'
  obtain ⟨D, hD⟩ := RibbonDiagramB.isDrawn_coupon R R' f
  have hlen : (RibbonDiagramB.ends R').length = (labels (linkRow (g + 1))).length := by
    rw [hR', ends_labelRow, List.length_map]
  have hA : (linkBoundary g (footColour X Y)).IsCentred :=
    DefectTQFT.HandlebodyModel.isCentred_of_pts rfl
  have hb : (linkBoundary g (footColour X Y)).pointList =
      (List.finRange (RibbonDiagramB.ends R').length).map fun j =>
        ((1 / 2, linkStart g (j : Fin _).1), (1, 0), RibbonDiagramB.rowEnd R' j) := by
    rw [DefectTQFT.HandlebodyModel.pointList_of_pts (p := fun x => 2 * startPlace g x) rfl
      (fun _ => Iff.rfl)
      ((DefectTQFT.HandlebodyModel.pairwise_linkRow le_rfl).imp fun h => by linarith)]
    refine List.ext_getElem (by simp [hlen]) fun i h h' => ?_
    have hi : i < (labels (linkRow (g + 1))).length := by simpa using h
    simp [linkStart, footPoint, RibbonDiagramB.rowEnd, hR', ends_labelRow,
      List.getElem?_eq_getElem hi]
  have hR := RibbonDiagramB.isCentred_boundary R'
  have e : (RibbonDiagramB.boundary R').evalObj = (linkBoundary g (footColour X Y)).evalObj :=
    congrArg RibbonGraphB.tensorList (by
      rw [pointList_boundary, hb, map_ptObj_point, map_ptObj_point])
  obtain ⟨E, hE, hv⟩ := exists_slideDiagram hθ hR hA (pointList_boundary R') hb e
  obtain ⟨T, hT⟩ := D.exists_isStack E
  refine ⟨T, ?_, fun hA' hB' eR eA => ?_⟩
  · rw [show T.figure = D.figure.map (squeeze false) ⊔ E.figure.map (squeeze true) from
      Prod.ext hT.1 hT.2, hD, hE, couponPart]
  · rw [hT.presentedVal_eq hθ hA' hR hB', hv]
    have hval : D.presentedVal hθ hA' hR =
        (RibbonDiagramB.rowEval R).hom ≫ f ≫ (RibbonDiagramB.rowEval R').inv :=
      RibbonDiagramB.hasValue_coupon f hθ D hD
    rw [hval]
    simp only [RibbonDiagramB.rowEval, rowComparison, Iso.trans_hom, Iso.trans_inv, eqToIso.hom,
      eqToIso.inv, Category.assoc, eqToHom_trans]
    rfl

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The layers of the upper half over a figure `F`, sorted into the parts. -/
theorem upper_figure_eq (F Ly : Figure C) :
    (F ⊔ ⨆ x ∈ labels (holeRow (g + 1)),
        segFigure (footColour X Y) x (endPlace g x) 0 1).map (layerMap 0 (1 / 4)) ⊔
      ((labelTracks (footColour X Y) (restLanes (g := g)
          (fun _ => DefectTQFT.HandlebodyModel.labels_startRow_mem.1)
          DefectTQFT.HandlebodyModel.nodup_startRow)
          (labels ((linkRow (g + 1)).tensor (holeRow (g + 1)))).get).figure.map
            (layerMap (1 / 4) (1 / 8)) ⊔
        ((Ly ⊔ ⨆ x ∈ labels (holeRow (g + 1)),
            segFigure (footColour X Y) x (endPlace g x) 0 1).map (layerMap (3 / 8) (1 / 16)) ⊔
          (linkArches g X Y).diagram.figure.map (layerMap (7 / 16) (1 / 16)))) ⊔
      (holeArches g X Y).diagram.figure.map (layerMap (1 / 2) (1 / 2)) =
    (F.map (layerMap 0 (1 / 4)) ⊔ feetPart g X Y Ly) ⊔ holePart g X Y := by
  have happend : labels ((linkRow (g + 1)).tensor (holeRow (g + 1))) =
      labels (linkRow (g + 1)) ++ labels (holeRow (g + 1)) := rfl
  -- the feet round the holes rise straight
  have hseg : ∀ (y a b : ℝ), 0 < b → ∀ x, (segFigure (footColour X Y) x y 0 1).map (layerMap a b) =
      segFigure (footColour X Y) x y a (a + b) := fun y a b hb x => by
    have := DefectTQFT.HandlebodyModel.segFigure_map (footColour X Y) x y 0 1 a 0 1 hb
    simp only [one_mul, zero_add, mul_zero, add_zero, mul_one] at this
    exact this
  have hstill : ∀ {b : HoleFoot → ℝ}, (∀ x ∈ labels (holeRow (g + 1)), b x = endPlace g x) →
      ∀ (u w : ℝ), 0 < w →
      (⨆ x ∈ labels (holeRow (g + 1)), (curveFigure (fun s => (
          (DefectTQFT.HandlebodyModel.stepPath (startPlace g) b
            (DefectTQFT.HandlebodyModel.footDepth g) x s).1,
          (DefectTQFT.HandlebodyModel.stepPath (startPlace g) b
            (DefectTQFT.HandlebodyModel.footDepth g) x s).2, s))
        (fun _ => (1, 0, 0)) (outward (footColour X Y x).2)
          (footColour X Y x).1).map (layerMap u w)) =
        ⨆ x ∈ labels (holeRow (g + 1)), segFigure (footColour X Y) x (endPlace g x) u (u + w) :=
    fun {b} hb u w hw => iSup_congr fun x => iSup_congr fun hx => by
      have hd : DefectTQFT.HandlebodyModel.footDepth g x = 0 := by
        obtain ⟨f, j⟩ := x
        rcases (labels_holeRow_mem.1 hx).1 with rfl | rfl <;> rfl
      rw [DefectTQFT.HandlebodyModel.curveFigure_still (footColour X Y) x
        (startPlace_holeRow g hx) (hb x hx) hd, hseg _ u w hw x]
  have hlink : (linkArches g X Y).diagram.figure =
      (⨆ j : Fin (g + 1), curveFigure (DefectTQFT.HandlebodyModel.capCurve g .back j)
          (fun _ => (1, 0, 0)) (outward false) (Y j)) ⊔
        ⨆ x ∈ labels (holeRow (g + 1)), segFigure (footColour X Y) x (endPlace g x) 0 1 :=
    DefectTQFT.HandlebodyModel.figure_capData X Y g (Or.inl rfl) rfl rfl
      (DefectTQFT.HandlebodyModel.mem_slotRow_iff g) _ _ _
  have halone : (linkArchesAlone X Y g).diagram.figure =
      (⨆ j : Fin (g + 1), curveFigure (DefectTQFT.HandlebodyModel.capCurve g .back j)
          (fun _ => (1, 0, 0)) (outward false) (Y j)) :=
    (DefectTQFT.HandlebodyModel.figure_capData X Y g (k := .back)
      (L := labels (linkRow (g + 1))) (l := []) _ _ _ _ _ _ _).trans (by simp [footColour])
  have hjoin : (⨆ x ∈ labels (holeRow (g + 1)),
        segFigure (footColour X Y) x (endPlace g x) 0 (0 + 1 / 4)) ⊔
      ((⨆ x ∈ labels (holeRow (g + 1)),
          segFigure (footColour X Y) x (endPlace g x) (1 / 4) (1 / 4 + 1 / 8)) ⊔
        ((⨆ x ∈ labels (holeRow (g + 1)),
            segFigure (footColour X Y) x (endPlace g x) (3 / 8) (3 / 8 + 1 / 16)) ⊔
          ⨆ x ∈ labels (holeRow (g + 1)),
            segFigure (footColour X Y) x (endPlace g x) (7 / 16) (7 / 16 + 1 / 16))) =
      ⨆ x ∈ labels (holeRow (g + 1)),
        segFigure (footColour X Y) x (endPlace g x) 0 (1 / 2) := by
    simp only [← iSup_sup_eq]
    refine iSup_congr fun x => iSup_congr fun _ => ?_
    norm_num
    rw [DefectTQFT.HandlebodyModel.segFigure_sup _ x (by norm_num) (by norm_num),
      DefectTQFT.HandlebodyModel.segFigure_sup _ x (by norm_num) (by norm_num),
      DefectTQFT.HandlebodyModel.segFigure_sup _ x (by norm_num) (by norm_num)]
  have key : ∀ {α : Type (max u v)} [Lattice α] (F h₁ Ry h₂ Ly h₃ AY h₄ T : α),
      (F ⊔ h₁) ⊔ ((Ry ⊔ h₂) ⊔ ((Ly ⊔ h₃) ⊔ (AY ⊔ h₄))) ⊔ T =
        (F ⊔ (Ry ⊔ (Ly ⊔ AY))) ⊔ ((h₁ ⊔ (h₂ ⊔ (h₃ ⊔ h₄))) ⊔ T) := by
    intros
    ac_rfl
  simp only [feetPart, holePart, restLanes, DefectTQFT.HandlebodyModel.figure_stepLanes, happend,
    DefectTQFT.HandlebodyModel.iSup_mem_append, Figure.map_sup,
    DefectTQFT.HandlebodyModel.map_iSup_mem, hlink, halone]
  rw [(iSup_congr fun x => iSup_congr fun _ => hseg (endPlace g x) 0 (1 / 4) (by norm_num) x),
    (iSup_congr fun x => iSup_congr fun _ => hseg _ (7 / 16) (1 / 16) (by norm_num) x),
    (iSup_congr fun x => iSup_congr fun _ => hseg _ (3 / 8) (1 / 16) (by norm_num) x),
    hstill (fun x hx => startPlace_holeRow g hx) (1 / 4) (1 / 8) (by norm_num), ← hjoin]
  exact key _ _ _ _ _ _ _ _ _

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The objects of the linking feet beside the feet round the holes. -/
theorem map_ptObj_startRow : ((linkBoundary g (footColour X Y)).tensor
      (holeBoundary g (footColour X Y))).pointList.map Boundary.ptObj =
    RibbonDiagramB.endObjs
      (labelRow (footColour X Y) ((linkRow (g + 1)).tensor (holeRow (g + 1)))) :=
  DefectTQFT.HandlebodyModel.map_ptObj_of_pts _
    (DefectTQFT.HandlebodyModel.pts_linkBoundary_tensor g (footColour X Y)) (fun _ => Iff.rfl)
    DefectTQFT.HandlebodyModel.pairwise_startPlace

/-- The upper half over any diagram between the row and the linking feet, beside straight ribbons,
with any layer in place of the slide of the feet, and its value. -/
theorem exists_upperDiagramOver (hθ : IsRibbon θ)
    (f : RibbonDiagramB.obj R ⟶ labelObj (footColour X Y) (linkRow (g + 1))) {F : Figure C}
    (D : Diagram (levelBoundary g R (footColour X Y))
      ((linkBoundary g (footColour X Y)).tensor (holeBoundary g (footColour X Y))))
    (hD : D.figure = F ⊔ ⨆ x ∈ labels (holeRow (g + 1)),
      segFigure (footColour X Y) x (endPlace g x) 0 1)
    (hf : ∀ hE hP e, D.presentedVal hθ hE hP =
      (rowComparison _ (R.tensor (labelRow (footColour X Y) (holeRow (g + 1)))) e).hom ≫
        f ▷ labelObj (footColour X Y) (holeRow (g + 1)) ≫
          (rowComparison _ _ (map_ptObj_startRow g X Y)).inv)
    {Ly : Figure C}
    (L₀ : Diagram ((linkBoundary g (footColour X Y)).tensor (holeBoundary g (footColour X Y)))
      (slotBoundary g (footColour X Y)))
    (hL₀ : L₀.figure = Ly ⊔ ⨆ x ∈ labels (holeRow (g + 1)),
      segFigure (footColour X Y) x (endPlace g x) 0 1)
    (lv : labelObj (footColour X Y) ((linkRow (g + 1)).tensor (holeRow (g + 1))) ⟶
      labelObj (footColour X Y) (slotRow (g + 1)))
    (hlv : ∀ hP hM eP eM, L₀.presentedVal hθ hP hM =
      (rowComparison _ (labelRow (footColour X Y) ((linkRow (g + 1)).tensor (holeRow (g + 1))))
        eP).hom ≫ lv ≫ (rowComparison _ (labelRow (footColour X Y) (slotRow (g + 1))) eM).inv) :
    ∃ L : Diagram (levelBoundary g R (footColour X Y)) (Boundary.empty : Boundary C),
      L.figure = (F.map (layerMap 0 (1 / 4)) ⊔ feetPart g X Y Ly) ⊔ holePart g X Y ∧
      ∀ e, L.presentedVal hθ (isCentred_levelBoundary g R _) Boundary.isCentred_empty =
        (rowComparison _ (R.tensor (labelRow (footColour X Y) (holeRow (g + 1)))) e).hom ≫
          f ▷ labelObj (footColour X Y) (holeRow (g + 1)) ≫
            (lv ≫ capHoleValue X Y (g + 1) ≫ capArchValue X Y (g + 1)) ≫
              eqToHom Boundary.evalObj_empty.symm := by
  have hA : (linkBoundary g (footColour X Y)).IsCentred :=
    DefectTQFT.HandlebodyModel.isCentred_of_pts rfl
  have hC : (holeBoundary g (footColour X Y)).IsCentred :=
    DefectTQFT.HandlebodyModel.isCentred_of_pts rfl
  have hM : (slotBoundary g (footColour X Y)).IsCentred :=
    DefectTQFT.HandlebodyModel.isCentred_of_pts rfl
  have hN : (archBoundary g (footColour X Y)).IsCentred :=
    DefectTQFT.HandlebodyModel.isCentred_of_pts rfl
  have hE := isCentred_levelBoundary g R (footColour X Y)
  have hP := DefectTQFT.HandlebodyModel.pts_linkBoundary_tensor g (footColour X Y)
  obtain ⟨S, hS⟩ := MovingPoints.exists_diagram (labelTracks (footColour X Y)
      (restLanes (g := g) (fun _ => DefectTQFT.HandlebodyModel.labels_startRow_mem.1)
        DefectTQFT.HandlebodyModel.nodup_startRow)
      (labels ((linkRow (g + 1)).tensor (holeRow (g + 1)))).get)
    ((linkBoundary g (footColour X Y)).tensor (holeBoundary g (footColour X Y)))
    ((linkBoundary g (footColour X Y)).tensor (holeBoundary g (footColour X Y)))
    (hP.trans (DefectTQFT.HandlebodyModel.boundary_restLanes _ _ (Or.inl rfl)).symm)
    (hP.trans (DefectTQFT.HandlebodyModel.boundary_restLanes _ _ (Or.inr rfl)).symm)
  obtain ⟨H, hfig, hval⟩ := exists_layers hθ hE (hA.tensor hC)
    (hA.tensor hC) hM hN Boundary.isCentred_empty D S L₀
    (linkArches g X Y).diagram (holeArches g X Y).diagram
  refine ⟨H, ?_, fun e => ?_⟩
  · rw [hfig, hS, hL₀, hD]
    exact upper_figure_eq g X Y F Ly
  have eP := map_ptObj_startRow g X Y
  have eM : (slotBoundary g (footColour X Y)).pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs (labelRow (footColour X Y) (slotRow (g + 1))) :=
    DefectTQFT.HandlebodyModel.map_ptObj_of_pts _ rfl (fun _ => Iff.rfl)
      DefectTQFT.HandlebodyModel.pairwise_endPlace
  have eN : (archBoundary g (footColour X Y)).pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs (labelRow (footColour X Y) (holeRow (g + 1))) :=
    DefectTQFT.HandlebodyModel.map_ptObj_of_pts _ rfl (fun _ => Iff.rfl)
      DefectTQFT.HandlebodyModel.pairwise_holeRow
  have eZ : (Boundary.empty : Boundary C).pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs (labelRow (footColour X Y) .unit) :=
    DefectTQFT.HandlebodyModel.map_ptObj_of_pts _ (p := endPlace g) (l := [])
      (by simp [Boundary.empty]) (fun _ => Iff.rfl) List.Pairwise.nil
  have hsub : (labels (holeRow (g + 1))).Sublist (labels (slotRow (g + 1))) :=
    List.sublist_of_subperm_of_pairwise (r := fun x y => endPlace g x < endPlace g y)
      ((DefectTQFT.HandlebodyModel.nodup_holeRow g).subperm fun x hx =>
        DefectTQFT.HandlebodyModel.labels_slotRow_mem.2 (labels_holeRow_mem.1 hx).2)
      DefectTQFT.HandlebodyModel.pairwise_holeRow DefectTQFT.HandlebodyModel.pairwise_endPlace
  have hz : (rowComparison (Boundary.empty : Boundary C) _ eZ).inv =
      eqToHom Boundary.evalObj_empty.symm := by
    simp only [rowComparison, Iso.trans_inv, eqToIso.inv]
    exact Category.id_comp _
  have hv₄ : (linkArches g X Y).diagram.presentedVal hθ hM hN =
      (rowComparison _ _ eM).hom ≫ capHoleValue X Y (g + 1) ≫ (rowComparison _ _ eN).inv :=
    DefectTQFT.HandlebodyModel.presentedVal_capData hθ X Y _ _ _
      (DefectTQFT.HandlebodyModel.mem_slotRow_iff g) _ _ _ hsub
      DefectTQFT.HandlebodyModel.pairwise_endPlace
      (DefectTQFT.HandlebodyModel.adjacentCaps_capHoleValue θ X Y (g + 1)) eM eN
  have hv₅ : (holeArches g X Y).diagram.presentedVal hθ hN Boundary.isCentred_empty =
      (rowComparison _ _ eN).hom ≫ capArchValue X Y (g + 1) ≫
        eqToHom Boundary.evalObj_empty.symm := by
    rw [← hz]
    exact DefectTQFT.HandlebodyModel.presentedVal_capData hθ X Y (W := holeRow (g + 1))
      (W' := .unit) _ _ _
      (fun x => ⟨fun hx => Or.inr (labels_holeRow_mem.1 hx),
        fun hx => hx.elim (fun h => absurd h List.not_mem_nil) labels_holeRow_mem.2⟩) _ _ _
      (List.nil_sublist _) DefectTQFT.HandlebodyModel.pairwise_holeRow
      (DefectTQFT.HandlebodyModel.adjacentCaps_capArchValue θ X Y (g + 1)) eN eZ
  rw [hval, hf hE (hA.tensor hC) e,
    DefectTQFT.HandlebodyModel.presentedVal_rest (g := g) hθ (footColour X Y)
      (fun _ => DefectTQFT.HandlebodyModel.labels_startRow_mem.1)
      DefectTQFT.HandlebodyModel.nodup_startRow (hA.tensor hC) hP (List.Perm.refl _)
      DefectTQFT.HandlebodyModel.pairwise_startPlace hS,
    hlv (hA.tensor hC) hM eP eM, hv₄, hv₅]
  have key : ∀ {E Q P P' M B N T Z : C} (c : E ⟶ Q) (f : Q ⟶ P') (a : P ≅ P') (l : P' ⟶ B)
      (bM : M ≅ B) (κ : B ⟶ T) (bN : N ≅ T) (κ' : T ⟶ 𝟙_ C) (z : 𝟙_ C ⟶ Z),
      ((c ≫ f ≫ a.inv) ≫ 𝟙 P ≫ (a.hom ≫ l ≫ bM.inv) ≫ bM.hom ≫ κ ≫ bN.inv) ≫
        bN.hom ≫ κ' ≫ z = c ≫ f ≫ (l ≫ κ ≫ κ') ≫ z := by
    intros
    simp
  exact key _ _ _ _ _ _ _ _ _

/-- The slide of the row and the coupon on the linking feet, beside straight ribbons. -/
theorem exists_rowDiagram (hθ : IsRibbon θ)
    (f : RibbonDiagramB.obj R ⟶ labelObj (footColour X Y) (linkRow (g + 1))) :
    ∃ (D : Diagram (levelBoundary g R (footColour X Y))
        ((linkBoundary g (footColour X Y)).tensor (holeBoundary g (footColour X Y))))
      (F : Figure C), F.map (layerMap 0 (1 / 4)) = rowPart g R _ f ∧
      D.figure = F ⊔ (⨆ x ∈ labels (holeRow (g + 1)),
        segFigure (footColour X Y) x (endPlace g x) 0 1) ∧
      ∀ hE hP e, D.presentedVal hθ hE hP =
        (rowComparison _ (R.tensor (labelRow (footColour X Y) (holeRow (g + 1)))) e).hom ≫
          f ▷ labelObj (footColour X Y) (holeRow (g + 1)) ≫
            (rowComparison _ _ (map_ptObj_startRow g X Y)).inv := by
  have hA : (linkBoundary g (footColour X Y)).IsCentred :=
    DefectTQFT.HandlebodyModel.isCentred_of_pts rfl
  have hC : (holeBoundary g (footColour X Y)).IsCentred :=
    DefectTQFT.HandlebodyModel.isCentred_of_pts rfl
  have hR := RibbonDiagramB.isCentred_boundary R
  obtain ⟨E, hEfig, hEval⟩ := exists_levelSlide g R X Y hθ
  obtain ⟨Dc, hDc, hDcval⟩ := exists_couponDiagram g R X Y hθ f
  have hhole : (holeBoundary g (footColour X Y)).pointList = (labels (holeRow (g + 1))).map
      fun x => ((1 / 2, 2 * startPlace g x - 1), (1, 0), footColour X Y x) :=
    DefectTQFT.HandlebodyModel.pointList_of_pts rfl (fun _ => Iff.rfl)
      (DefectTQFT.HandlebodyModel.pairwise_holeBoundary g)
  obtain ⟨Dv, hDv, hDvval⟩ := exists_slideDiagram hθ hC hC hhole hhole rfl
  obtain ⟨T, hT⟩ := Dc.exists_isTensor Dv
  obtain ⟨D₁, hD₁⟩ := E.exists_isStack T
  have hsq : ∀ top, Differentiable ℝ (squeeze top) := fun top p =>
    (hasFDerivAt_squeeze top p).differentiableAt
  have hlay := DefectTQFT.HandlebodyModel.differentiable_layerMap
  have htube : ∀ m : Block, Differentiable ℝ (Block.tube fun _ => m) := fun m =>
    (Block.contDiff_tube contDiff_const).differentiable (by simp)
  refine ⟨D₁, (slideFigure (List.finRange (RibbonDiagramB.ends R).length)
      (fun i => cubePlace g (DGGPR.StateSpace.Handlebody.rowPlace _ i))
      (fun i => RibbonDiagramB.rowY R i / 2) (RibbonDiagramB.rowEnd R)).map (squeeze false) ⊔
    ((couponPart g R _ f).map (Block.tube fun _ => Block.lHalf)).map (squeeze true), ?_, ?_,
    fun hE hP e => ?_⟩
  · have e0 : layerMap 0 (1 / 4) ∘ squeeze false = layerMap 0 (1 / 8) := by
      funext p
      simp [layerMap, squeeze, level]
      ring
    have e1 : layerMap 0 (1 / 4) ∘ squeeze true = layerMap (1 / 8) (1 / 8) := by
      funext p
      simp [layerMap, squeeze, level]
      ring
    rw [Figure.map_sup, Figure.map_map (hsq _) (hlay _ _), Figure.map_map (hsq _) (hlay _ _), e0,
      e1, rowPart]
  · have hlow : ∀ x, (segFigure (footColour X Y) x (endPlace g x) 0 1).map (squeeze false) =
        segFigure (footColour X Y) x (endPlace g x) 0 (1 / 2) := fun x => by
      have e : squeeze false = fun p => (p.1, 0 + 1 * p.2.1, 0 + 1 / 2 * p.2.2) := by
        funext p
        simp [squeeze, level]
        ring
      rw [e, DefectTQFT.HandlebodyModel.segFigure_map _ _ _ _ _ _ _ _ (by norm_num)]
      norm_num
    have hright : ∀ x ∈ labels (holeRow (g + 1)),
        ((curveFigure (slideCurve (2 * startPlace g x - 1) (2 * startPlace g x - 1))
          (fun _ => (1, 0, 0)) (outward (footColour X Y x).2) (footColour X Y x).1).map
            (Block.tube fun _ => Block.rHalf)).map (squeeze true) =
          segFigure (footColour X Y) x (endPlace g x) (1 / 2) 1 := fun x hx => by
      have e : squeeze true ∘ Block.tube (fun _ => Block.rHalf) =
          fun p => (p.1, 1 / 2 + 1 / 2 * p.2.1, 1 / 2 + 1 / 2 * p.2.2) := by
        funext p
        simp [squeeze, level, Block.tube, Block.rHalf, Block.app_rect]
        ring
      rw [Figure.map_map (htube _) (hsq _), e, slideCurve_self]
      show (segFigure (footColour X Y) x _ 0 1).map _ = _
      rw [DefectTQFT.HandlebodyModel.segFigure_map (footColour X Y) x _ _ _ _ _ _ (by norm_num),
        startPlace_holeRow g hx]
      congr 1 <;> ring
    have hjoin : (⨆ x ∈ labels (holeRow (g + 1)),
          segFigure (footColour X Y) x (endPlace g x) 0 (1 / 2)) ⊔
        (⨆ x ∈ labels (holeRow (g + 1)), segFigure (footColour X Y) x (endPlace g x) (1 / 2) 1) =
        ⨆ x ∈ labels (holeRow (g + 1)), segFigure (footColour X Y) x (endPlace g x) 0 1 := by
      simp only [← iSup_sup_eq]
      exact iSup_congr fun x => iSup_congr fun _ =>
        DefectTQFT.HandlebodyModel.segFigure_sup _ x (by norm_num) (by norm_num)
    rw [show D₁.figure = E.figure.map (squeeze false) ⊔ T.figure.map (squeeze true) from
      Prod.ext hD₁.1 hD₁.2, hEfig, show T.figure = _ from hT, hDc, hDv]
    simp only [slideFigure, Figure.map_sup, DefectTQFT.HandlebodyModel.map_iSup_mem, hlow]
    rw [iSup_congr fun x => iSup_congr (hright x), ← hjoin]
    exact sup_sup_sup_comm _ _ _ _
  have : MonoidalLinear ℤ C :=
    ⟨fun X _ _ r f => (tensorLeft X).map_zsmul, fun r _ _ f X => (tensorRight X).map_zsmul⟩
  have eR := RibbonDiagramB.map_ptObj_pointList_boundary R
  have eA : (linkBoundary g (footColour X Y)).pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs (labelRow (footColour X Y) (linkRow (g + 1))) :=
    DefectTQFT.HandlebodyModel.map_ptObj_of_pts _ rfl (fun _ => Iff.rfl)
      ((DefectTQFT.HandlebodyModel.pairwise_linkRow le_rfl).imp fun h => by linarith)
  have eC : (holeBoundary g (footColour X Y)).pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs (labelRow (footColour X Y) (holeRow (g + 1))) :=
    DefectTQFT.HandlebodyModel.map_ptObj_of_pts _ rfl (fun _ => Iff.rfl)
      (DefectTQFT.HandlebodyModel.pairwise_holeBoundary g)
  have eP₀ : ((RibbonDiagramB.boundary R).tensor
      (holeBoundary g (footColour X Y))).pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs (R.tensor (labelRow (footColour X Y) (holeRow (g + 1)))) := by
    rw [Boundary.map_ptObj_pointList_tensor, eR, eC]
    rfl
  have eP := map_ptObj_startRow g X Y
  have key : ∀ {E P₀ P₁ A A' H Q Λ HH : C} (eE : E = P₀) (c : E ≅ Q ⊗ HH)
      (T₀ : A ⊗ H ≅ P₀) (T₁ : A' ⊗ H ≅ P₁) (a : A ≅ Q) (a' : A' ≅ Λ) (b : H ≅ HH)
      (c₀ : P₀ ≅ Q ⊗ HH) (c₁ : P₁ ≅ Λ ⊗ HH) (f : Q ⟶ Λ),
      T₀.hom ≫ c₀.hom = a.hom ⊗ₘ b.hom → T₁.hom ≫ c₁.hom = a'.hom ⊗ₘ b.hom →
      eqToHom eE ≫ c₀.hom = c.hom →
      eqToHom eE ≫ T₀.inv ≫ ((a.hom ≫ f ≫ a'.inv) ⊗ₘ 𝟙 H) ≫ T₁.hom =
        c.hom ≫ f ▷ HH ≫ c₁.inv := by
    intro E P₀ P₁ A A' H Q Λ HH eE c T₀ T₁ a a' b c₀ c₁ f h₀ h₁ hc
    rw [← hc, show T₁.hom = (a'.hom ⊗ₘ b.hom) ≫ c₁.inv from (Iso.eq_comp_inv c₁).2 h₁,
      show T₀.inv = c₀.hom ≫ (a.inv ⊗ₘ b.inv) from by
        rw [← cancel_epi T₀.hom, Iso.hom_inv_id, reassoc_of% h₀, tensorHom_comp_tensorHom,
          Iso.hom_inv_id, Iso.hom_inv_id, tensorHom_id, id_whiskerRight]]
    simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.id_comp, Category.comp_id]
    rw [tensorHom_id]
  have hid : Dv.presentedVal hθ hC hC = 𝟙 _ := hDvval.trans (eqToHom_refl _ _)
  rw [hD₁.presentedVal_eq hθ hE (hR.tensor hC) (hA.tensor hC),
    hEval hE (hR.tensor hC) (congrArg RibbonGraphB.tensorList (e.trans eP₀.symm)),
    hT.presentedVal_eq ℤ hθ hR hA hC hC, hDcval hR hA eR eA, hid]
  refine key _ _ _ _ _ _ _ _ _ f
    (evalObjTensor_comp_rowComparison eR eC eP₀) (evalObjTensor_comp_rowComparison eA eC eP) ?_
  simp only [rowComparison, Iso.trans_hom, eqToIso.hom]
  exact eqToHom_trans_assoc _ _ _

/-- The upper half with any layer in place of the slide, and its value. -/
theorem exists_upperDiagramWith (hθ : IsRibbon θ)
    (f : RibbonDiagramB.obj R ⟶ labelObj (footColour X Y) (linkRow (g + 1))) {Ly : Figure C}
    (L₀ : Diagram ((linkBoundary g (footColour X Y)).tensor (holeBoundary g (footColour X Y)))
      (slotBoundary g (footColour X Y)))
    (hL₀ : L₀.figure = Ly ⊔ ⨆ x ∈ labels (holeRow (g + 1)),
      segFigure (footColour X Y) x (endPlace g x) 0 1)
    (lv : labelObj (footColour X Y) ((linkRow (g + 1)).tensor (holeRow (g + 1))) ⟶
      labelObj (footColour X Y) (slotRow (g + 1)))
    (hlv : ∀ hP hM eP eM, L₀.presentedVal hθ hP hM =
      (rowComparison _ (labelRow (footColour X Y) ((linkRow (g + 1)).tensor (holeRow (g + 1))))
        eP).hom ≫ lv ≫ (rowComparison _ (labelRow (footColour X Y) (slotRow (g + 1))) eM).inv) :
    ∃ L : Diagram (levelBoundary g R (footColour X Y)) (Boundary.empty : Boundary C),
      L.figure = linkPartWith g R X Y f Ly ⊔ holePart g X Y ∧
      ∀ e, L.presentedVal hθ (isCentred_levelBoundary g R _) Boundary.isCentred_empty =
        (rowComparison _ (R.tensor (labelRow (footColour X Y) (holeRow (g + 1)))) e).hom ≫
          f ▷ labelObj (footColour X Y) (holeRow (g + 1)) ≫
            (lv ≫ capHoleValue X Y (g + 1) ≫ capArchValue X Y (g + 1)) ≫
              eqToHom Boundary.evalObj_empty.symm := by
  obtain ⟨D, F, hF, hD, hf⟩ := exists_rowDiagram g R X Y hθ f
  obtain ⟨L, hL, hval⟩ := exists_upperDiagramOver g R X Y hθ f D hD hf L₀ hL₀ lv hlv
  exact ⟨L, hL.trans (by rw [hF, linkPartWith]), hval⟩

omit [MonoidalCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  [BraidedCategory C] in
/-- The slide of all feet at the start is the slide of the linking feet beside straight ribbons. -/
theorem figure_slideLanes_startRow :
    (labelTracks (footColour X Y) (slideLanes (g := g)
        (fun _ => DefectTQFT.HandlebodyModel.labels_startRow_mem.1)
        DefectTQFT.HandlebodyModel.nodup_startRow)
        (labels ((linkRow (g + 1)).tensor (holeRow (g + 1)))).get).figure =
      linkSlide g X Y ⊔
        ⨆ x ∈ labels (holeRow (g + 1)), segFigure (footColour X Y) x (endPlace g x) 0 1 := by
  simp only [linkSlide, slideLanes, DefectTQFT.HandlebodyModel.figure_stepLanes,
    show labels ((linkRow (g + 1)).tensor (holeRow (g + 1))) =
      labels (linkRow (g + 1)) ++ labels (holeRow (g + 1)) from rfl,
    DefectTQFT.HandlebodyModel.iSup_mem_append]
  refine congrArg₂ _ rfl (iSup_congr fun x => iSup_congr fun hx => ?_)
  refine DefectTQFT.HandlebodyModel.curveFigure_still (footColour X Y) x
    (startPlace_holeRow g hx) rfl ?_
  obtain ⟨f, j⟩ := x
  rcases (labels_holeRow_mem.1 hx).1 with rfl | rfl <;> rfl

/-- The value of the slide of all feet. -/
theorem presentedVal_slideLanes_startRow (hθ : IsRibbon θ)
    {L₀ : Diagram ((linkBoundary g (footColour X Y)).tensor (holeBoundary g (footColour X Y)))
      (slotBoundary g (footColour X Y))}
    (hL₀ : L₀.figure = (labelTracks (footColour X Y) (slideLanes (g := g)
        (fun _ => DefectTQFT.HandlebodyModel.labels_startRow_mem.1)
        DefectTQFT.HandlebodyModel.nodup_startRow)
        (labels ((linkRow (g + 1)).tensor (holeRow (g + 1)))).get).figure) (hP' hM) (eP eM) :
    L₀.presentedVal hθ hP' hM =
      (rowComparison _ (labelRow (footColour X Y) ((linkRow (g + 1)).tensor (holeRow (g + 1))))
          eP).hom ≫ linkLanesValue X Y (g + 1) ≫
        (rowComparison _ (labelRow (footColour X Y) (slotRow (g + 1))) eM).inv :=
  have hP := DefectTQFT.HandlebodyModel.pts_linkBoundary_tensor g (footColour X Y);
    (DefectTQFT.HandlebodyModel.isLaneValue_linkLanesValue X Y hθ (g + 1)).presentedVal_eq
      (DefectTQFT.HandlebodyModel.nodup_startRow.map DefectTQFT.HandlebodyModel.injective_footRank)
      (DefectTQFT.HandlebodyModel.hasLabels_of_sorted (c := startPlace g)
        (fun i => congrArg Prod.snd (DefectTQFT.HandlebodyModel.stepLanes_pos_zero
          (DefectTQFT.HandlebodyModel.isSteppable_feet
            (g := g) fun _ => DefectTQFT.HandlebodyModel.labels_startRow_mem.1)
          DefectTQFT.HandlebodyModel.nodup_startRow i))
        (List.Perm.refl _) DefectTQFT.HandlebodyModel.nodup_startRow
        DefectTQFT.HandlebodyModel.pairwise_startPlace)
      (DefectTQFT.HandlebodyModel.hasLabels_of_sorted (c := endPlace g)
        (fun i => congrArg Prod.snd (DefectTQFT.HandlebodyModel.stepLanes_pos_one
          (DefectTQFT.HandlebodyModel.isSteppable_feet
            (g := g) fun _ => DefectTQFT.HandlebodyModel.labels_startRow_mem.1)
          DefectTQFT.HandlebodyModel.nodup_startRow i))
        DefectTQFT.HandlebodyModel.perm_slotRow DefectTQFT.HandlebodyModel.nodup_startRow
        DefectTQFT.HandlebodyModel.pairwise_endPlace)
      (DefectTQFT.HandlebodyModel.layered_stepLanes (DefectTQFT.HandlebodyModel.isSteppable_feet
        (g := g) fun _ => DefectTQFT.HandlebodyModel.labels_startRow_mem.1)
        DefectTQFT.HandlebodyModel.nodup_startRow
        fun _ _ _ _ h => DefectTQFT.HandlebodyModel.footDepth_le h)
      hP' hM
      (hP.trans (DefectTQFT.HandlebodyModel.boundary_slideLanes (g := g)
        (fun _ => DefectTQFT.HandlebodyModel.labels_startRow_mem.1)
        DefectTQFT.HandlebodyModel.nodup_startRow false).symm)
      ((congrArg (footPoint _ _ '' ·) (Set.ext fun _ =>
        DefectTQFT.HandlebodyModel.perm_slotRow.mem_iff)).trans
        (DefectTQFT.HandlebodyModel.boundary_slideLanes (g := g)
          (fun _ => DefectTQFT.HandlebodyModel.labels_startRow_mem.1)
          DefectTQFT.HandlebodyModel.nodup_startRow true).symm) eP eM hL₀

/-- The slide of the linking feet beside straight ribbons, and its value. -/
theorem exists_linkSlideDiagram (hθ : IsRibbon θ) :
    ∃ L : Diagram ((linkBoundary g (footColour X Y)).tensor (holeBoundary g (footColour X Y)))
        (slotBoundary g (footColour X Y)),
      L.figure = linkSlide g X Y ⊔
        (⨆ x ∈ labels (holeRow (g + 1)), segFigure (footColour X Y) x (endPlace g x) 0 1) ∧
      ∀ hP hM eP eM, L.presentedVal hθ hP hM =
        (rowComparison _ (labelRow (footColour X Y) ((linkRow (g + 1)).tensor (holeRow (g + 1))))
            eP).hom ≫ linkLanesValue X Y (g + 1) ≫
          (rowComparison _ (labelRow (footColour X Y) (slotRow (g + 1))) eM).inv := by
  have hP := DefectTQFT.HandlebodyModel.pts_linkBoundary_tensor g (footColour X Y)
  have hsl := @DefectTQFT.HandlebodyModel.boundary_slideLanes g C (footColour X Y)
    (labels ((linkRow (g + 1)).tensor (holeRow (g + 1))))
    (fun _ => DefectTQFT.HandlebodyModel.labels_startRow_mem.1)
    DefectTQFT.HandlebodyModel.nodup_startRow
  have hM' : (slotBoundary g (footColour X Y)).pts = footPoint (footColour X Y) (endPlace g) ''
      {x | x ∈ labels ((linkRow (g + 1)).tensor (holeRow (g + 1)))} :=
    congrArg (footPoint _ _ '' ·) (Set.ext fun x =>
      DefectTQFT.HandlebodyModel.perm_slotRow.mem_iff)
  obtain ⟨L, hL⟩ := MovingPoints.exists_diagram (labelTracks (footColour X Y)
      (slideLanes (g := g) (fun _ => DefectTQFT.HandlebodyModel.labels_startRow_mem.1)
        DefectTQFT.HandlebodyModel.nodup_startRow)
      (labels ((linkRow (g + 1)).tensor (holeRow (g + 1)))).get)
    ((linkBoundary g (footColour X Y)).tensor (holeBoundary g (footColour X Y)))
    (slotBoundary g (footColour X Y)) (hP.trans (hsl false).symm) (hM'.trans (hsl true).symm)
  exact ⟨L, hL.trans (figure_slideLanes_startRow g X Y), fun hP' hM eP eM =>
    presentedVal_slideLanes_startRow g X Y hθ hL hP' hM eP eM⟩

/-- **The upper half and its value**: the row slides into the coupon on the linking feet, and the
feet link and close round the holes. -/
theorem exists_upperDiagram (hθ : IsRibbon θ)
    (f : RibbonDiagramB.obj R ⟶ labelObj (footColour X Y) (linkRow (g + 1))) :
    ∃ L : Diagram (levelBoundary g R (footColour X Y)) (Boundary.empty : Boundary C),
      L.figure = linkPart g R X Y f ⊔ holePart g X Y ∧
      ∀ e, L.presentedVal hθ (isCentred_levelBoundary g R _) Boundary.isCentred_empty =
        (rowComparison _ (R.tensor (labelRow (footColour X Y) (holeRow (g + 1)))) e).hom ≫
          f ▷ labelObj (footColour X Y) (holeRow (g + 1)) ≫
            (linkLanesValue X Y (g + 1) ≫ capHoleValue X Y (g + 1) ≫ capArchValue X Y (g + 1)) ≫
              eqToHom Boundary.evalObj_empty.symm := by
  obtain ⟨L₀, hL₀, hlv⟩ := exists_linkSlideDiagram g X Y hθ
  exact exists_upperDiagramWith g R X Y hθ f L₀ hL₀ _ hlv

end FieldTheoryResults.DGGPR

end
