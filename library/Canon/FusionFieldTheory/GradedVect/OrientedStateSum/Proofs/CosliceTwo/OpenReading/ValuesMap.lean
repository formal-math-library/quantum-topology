/-
The points and the cells of surfaces under maps of values.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.FamilyImages
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.PinnedImages
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SurfaceRestriction

/-!
# Open surfaces under maps of values

Let maps of the source and of the target carry one pair of values and head to another, as the maps
of a change of label do.  Then the map of pinned spaces of steps carries the points of a family to
those of the image family, and its pseudofunctor carries the circles, the edges and, up to the
comparison of composites, the cell of two vertices of the family to those of the image.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.RectangleData.map`: the image of a family.
* `FusionFieldTheory.CosliceTwo.SquareValues.IsCarried`: values carried along two maps.
* `FusionFieldTheory.CosliceTwo.SquareValues.map_rowPoint`: **the points.**
* `FusionFieldTheory.CosliceTwo.SquareValues.surfaceCell_map`: **the cells.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open CartesianMonoidalCategory (lift)
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- A map of diagrams as a map of the spaces of steps. -/
def stepSpaceMap {Y Y' : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (ψ : Y ⟶ Y') :
    stepSpace Y ⟶ stepSpace Y' where
  app s := Functor.whiskerLeft (rowLine s.unop).op ψ
  naturality _ _ _ := NatTrans.ext (funext fun _ ↦ ψ.naturality _)

/-- The image of an identification. -/
theorem imageIso_eqToIso {W W' : SimplicialObject (SimplicialObject SSet.{0})} {S S' : Type}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h : IsMarked σ}
    {h' : IsMarked σ'} {P : Type} [Preorder P] (G : SimplexFamily W P) (F : MarkMap h h')
    {a b : MarkedBicat h} {f : MarkedArr h a b} {p q : P} (hpq : p ≤ q)
    (e : HoPoint.mk (hZ := h.isPinned.segal 1) (G.edge hpq) = f.point) :
    (G.imageIso F hpq (eqToIso e)).hom =
      eqToHom (congrArg (fun x : HoPoint _ ↦ HoPoint.mk (hZ := h'.isPinned.segal 1)
        (mapPoint F.space x.point)) e) :=
  mapCell_eqToHom h.isPinned h'.isPinned F.space (congrArg HoPoint.point e)
    (congrArg (fun x : HoPoint _ ↦ mapPoint F.space x.point) e) rfl rfl

variable {F F' Y Y' : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}

/-- The image of a family along a map of diagrams. -/
def RectangleData.map (φ : F ⟶ F') {n : SimplexCategory} (D : RectangleData F n) :
    RectangleData F' n where
  point f g h := (φ.app _).app (op ⦋0⦌) (D.point f g h)
  map_point f g h s t :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality (pairHom s t).op) (op ⦋0⦌))
      (D.point f g h)).symm.trans (congrArg ((φ.app _).app (op ⦋0⦌)) (D.map_point f g h s t))

namespace SquareValues

/-- Values and heads carried along maps of the source and of the target. -/
structure IsCarried (V : SquareValues F Y) (V' : SquareValues F' Y') (φ : F ⟶ F')
    (ψ : Y ⟶ Y') : Prop where
  /-- The values commute with the maps. -/
  value : (chainsInto ◁ φ) ≫ V'.value = V.value ≫ ψ
  /-- The heads commute with the map of the target. -/
  head : ∀ a : SimplexCategoryᵒᵖ,
    ((ψ.app (op (firstLine.obj (shiftUp.obj a.unop)))) ▷ Δ[1]) ≫ V'.head.app a =
      V.head.app a ≫ ψ.app (op (firstLine.obj a.unop))

variable {V : SquareValues F Y} {V' : SquareValues F' Y'} {φ : F ⟶ F'} {ψ : Y ⟶ Y'}
  (hV : IsCarried V V' φ ψ)

include hV

/-- The values at the rectangles of the image family. -/
theorem map_rectValue_eq {n a b : SimplexCategory} (D : RectangleData F n) (c : b ⟶ ⦋1⦌)
    (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    (ψ.app (op (pairIndex a b))).app (op ⦋0⦌) (V.rectValue D c f g h) =
      V'.rectValue (D.map φ) c f g h :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hV.value
    (op (pairIndex a b))) (op ⦋0⦌)) ((c, D.point f g h) :
      (b ⟶ ⦋1⦌) × ((F.obj (op (pairIndex a b))) _⦋0⦌))).symm

/-- The paths of the image family. -/
theorem map_headPath {n a : SimplexCategory} (D : RectangleData F n) (k : ⦋0⦌ ⟶ ⦋1⦌) (f : a ⟶ n)
    (i : ⦋0⦌ ⟶ n) (h : IsBelow f i) :
    V.headPath D k f i h ≫ ψ.app (op (pairIndex a ⦋0⦌)) = V'.headPath (D.map φ) k f i h := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hV.head (op a))).symm.trans ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ V'.head.app (op a)) ?_)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (CartesianMonoidalCategory.whiskerRight_fst _ _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (CartesianMonoidalCategory.lift_fst _ _)).trans ?_)))
    exact (SSet.const_comp _ _).trans ((congrArg SSet.const (map_rectValue_eq hV D k _ i
      (isBelow_consVertex i f h))).trans (CartesianMonoidalCategory.lift_fst _ _).symm)
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (CartesianMonoidalCategory.whiskerRight_snd _ _)).trans
        ((CartesianMonoidalCategory.lift_snd _ _).trans
          (CartesianMonoidalCategory.lift_snd _ _).symm))

/-- **The points of the image family.** -/
theorem map_rowPoint {n a b : SimplexCategory} (D : RectangleData F n) (c : b ⟶ ⦋1⦌) (f : a ⟶ n)
    (g : b ⟶ n) (h : IsBelow f g) :
    (((pinnedMap (stepSpaceMap ψ)).app (op b)).app (op a)).app (op ⦋0⦌) (V.rowPoint D c f g h) =
      V'.rowPoint (D.map φ) c f g h :=
  pinnedMap_pinPoint (stepSpaceMap ψ) _ _ (map_rectValue_eq hV D c f g h)
    (fun _ ↦ map_rectValue_eq hV D _ _ _ _) fun _ ↦ map_headPath hV D _ f _ _

section Cells

variable {hr : ∀ a, IsSegalSpace ((stepSpace Y).obj a)}
  {hc : ∀ b, IsSegalSpace (stepSpace Y ⋙ (evaluation _ _).obj b)}
  {hr' : ∀ a, IsSegalSpace ((stepSpace Y').obj a)}
  {hc' : ∀ b, IsSegalSpace (stepSpace Y' ⋙ (evaluation _ _).obj b)} {N : ℕ}
  (D : RectangleData F ⦋N⦌)

/-- The circles of the image family. -/
theorem circleObj_map (i : Fin (N + 1)) :
    (pinnedMarkMap (stepSpaceMap ψ) hr hc hr' hc').obj (V.circleObj D i) =
      V'.circleObj (D.map φ) i :=
  congrArg MarkedBicat.mk (map_rectValue_eq hV D _ _ _ _)

/-- The point at the last vertex of the image family. -/
theorem lastPoint_map :
    mapPoint (pinnedMap (stepSpaceMap ψ)) (V.lastPoint D) = V'.lastPoint (D.map φ) :=
  map_rowPoint hV D _ _ _ _

/-- The last object of the image family. -/
theorem lastObj_map :
    (pinnedMarkMap (stepSpaceMap ψ) hr hc hr' hc').obj (V.lastObj D) = V'.lastObj (D.map φ) :=
  congrArg MarkedBicat.mk (((pinnedMarkMap (stepSpaceMap ψ) hr hc hr' hc').markAt_mapPoint
    (a := V.lastObj D) rfl).symm.trans
    (congrArg (fun t ↦ markAt (pinnedMark (stepSpace Y')) t 0) (lastPoint_map hV D)))

/-- The edge of a vertex of the image family. -/
theorem edge_circleArr_map (f i : Fin (N + 1)) (hi : i ≤ f) :
    ((pinnedMarkMap (stepSpaceMap ψ) hr hc hr' hc').arr (V.circleArr D f i hi)).edge =
      (V'.circleArr (hW := isMarked_pinned hr' hc') (D.map φ) f i hi).edge :=
  map_rowPoint hV D _ _ _ _

/-- The edge between two vertices of the image family. -/
theorem edge_sideArr_map (f i j : Fin (N + 1)) (hij : i ≤ j) (hj : j ≤ f) :
    ((pinnedMarkMap (stepSpaceMap ψ) hr hc hr' hc').arr (V.sideArr D f i j hij hj)).edge =
      (V'.sideArr (hW := isMarked_pinned hr' hc') (D.map φ) f i j hij hj).edge :=
  map_rowPoint hV D _ _ _ _

/-- The move of the edge of a vertex of the image family. -/
theorem moveCircle_map (f f' i : Fin (N + 1)) (hf : f ≤ f') (hi : i ≤ f) :
    (pinnedMarkMap (stepSpaceMap ψ) hr hc hr' hc').cell
          (V.moveCircle (hW := isMarked_pinned hr hc) D f f' i hf hi) ≫
        eqToHom (congrArg HoPoint.mk (edge_circleArr_map hV D f' i (hi.trans hf))) =
      eqToHom (congrArg HoPoint.mk (edge_circleArr_map hV D f i hi)) ≫
        V'.moveCircle (D.map φ) f f' i hf hi := by
  have h₁ : IsBelow (SimplexCategory.mkOfLe f f' hf) (SimplexCategory.const ⦋1⦌ ⦋N⦌ i) :=
    fun _ y ↦ by fin_cases y; exacts [hi, hi.trans hf]
  rw [← cancel_epi (eqToHom (congrArg HoPoint.mk (edge_circleArr_map hV D f i hi)).symm),
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  refine HoPoint.arrow_injective ?_
  rw [HoPoint.arrow_eqToHom_comp_comp_eqToHom]
  refine (IsPinned.arrow_mapCell _ _ _ _).trans ?_
  refine (congrArg (fun t ↦ HoArrow.map ((pinnedMap (stepSpaceMap ψ)).app (op ⦋1⦌)) t)
    (HoPoint.arrow_edgeHom _ _ _)).trans ((HoArrow.map_ofEdge _ _).trans
      ((congrArg HoArrow.ofEdge ?_).trans (HoPoint.arrow_edgeHom _ _ _).symm))
  exact map_rowPoint hV D (𝟙 ⦋1⦌) (SimplexCategory.mkOfLe f f' hf)
    (SimplexCategory.const ⦋1⦌ ⦋N⦌ i) h₁

/-- The square of two vertices of the image family. -/
theorem columnSquare_map (f i j : Fin (N + 1)) (hij : i ≤ j) (hjf : j ≤ f) :
    (pinnedMarkMap (stepSpaceMap ψ) hr hc hr' hc').cell
        (V.columnSquare (hW := isMarked_pinned hr hc) D f
          (g₀ := SimplexCategory.mkOfLe i j hij) (mkOfLe_le hij hjf) (k := 0) (k' := 1) (by decide)
          rfl rfl hij hjf) ≫
        (pinnedMarkMap (stepSpaceMap ψ) hr hc hr' hc').compCell
          (V.sideArr D f i j hij hjf) (V.circleArr D f j hjf) ≫
        eqToHom (point_compArr_congr (circleObj_map hV D i) (circleObj_map hV D j)
          (lastObj_map hV D) (edge_sideArr_map hV D f i j hij hjf)
          (edge_circleArr_map hV D f j hjf)) =
      eqToHom (congrArg HoPoint.mk (edge_circleArr_map hV D f i (hij.trans hjf))) ≫
        V'.columnSquare (D.map φ) f (g₀ := SimplexCategory.mkOfLe i j hij) (mkOfLe_le hij hjf)
          (k := 0) (k' := 1) (by decide) rfl rfl hij hjf := by
  unfold columnSquare
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (SimplexFamily.cell_squareCell _ (pinnedMarkMap (stepSpaceMap ψ) hr hc hr' hc')
      _ _ _ _ _ _ _ _)).trans ?_)
  refine squareCell_transport ?_ (circleObj_map hV D i) (circleObj_map hV D j) (lastObj_map hV D)
    (edge_circleArr_map hV D f i (hij.trans hjf)) (edge_sideArr_map hV D f i j hij hjf)
    (edge_circleArr_map hV D f j hjf) _ _ _ _ ?_ ?_ ?_ ?_
  · refine (fun {G G' : SimplexFamily (pinned (stepSpace Y')) (Fin 2 × Fin 2)}
      (e : G.simplex = G'.simplex) ↦ (by cases G; cases G'; subst e; rfl : G = G')) ?_
    funext K e
    exact map_rowPoint hV D _ _ _ _
  · simp only [crossIso, eqToIso.hom]
    exact ((congrArg (· ≫ _) (imageIso_eqToIso _ _ _ _)).trans (eqToHom_trans _ _)).trans
      (eqToHom_trans _ _).symm
  · simp only [SimplexFamily.imageSide, SimplexFamily.imageIso, SimplexFamily.imageAt,
      SquareValues.sideCell, Iso.trans_hom, eqToIso.hom, asIso_hom]
    refine (congrArg (fun u ↦ (u ≫ (pinnedMarkMap (stepSpaceMap ψ) hr hc hr' hc').idCell _) ≫ _)
      (mapCell_eqToHom_comp _ _ _
      (V.edge_right D _ _ _ _)
      ((congrArg (mapPoint (pinnedMarkMap (stepSpaceMap ψ) hr hc hr' hc').space)
        (V.edge_right D _ _ _ _)).trans
        (IsPinned.mapPoint_edgeOf (pinnedMarkMap (stepSpaceMap ψ) hr hc hr' hc').space
          (V.lastPoint D) 0 0)) _
      (IsPinned.mapPoint_edgeOf (pinnedMarkMap (stepSpaceMap ψ) hr hc hr' hc').space
        (V.lastPoint D) 0 0) _ _)).trans ?_
    refine (congrArg (· ≫ _) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((pinnedMarkMap (stepSpaceMap ψ) hr hc hr' hc').toArr_unitCell
        _)))).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (_ ≫ ·) (eqToHom_comp_unitCell (lastPoint_map hV D) 0 (lastObj_map hV D) _
      rfl)).trans ((eqToHom_trans_assoc _ _ _).trans (eqToHom_trans_assoc _ _ _).symm)
  · simp only [startIso, eqToIso.hom]
    exact ((congrArg (· ≫ _) (imageIso_eqToIso _ _ _ _)).trans (eqToHom_trans _ _)).trans
      (eqToHom_trans _ _).symm
  · simp only [crossIso, eqToIso.hom]
    exact ((congrArg (· ≫ _) (imageIso_eqToIso _ _ _ _)).trans (eqToHom_trans _ _)).trans
      (eqToHom_trans _ _).symm

/-- **The cell of two vertices of the image family.** -/
theorem surfaceCell_map (i j : Fin (N + 1)) (hij : i ≤ j) :
    (pinnedMarkMap (stepSpaceMap ψ) hr hc hr' hc').cell
          (V.surfaceCell (hW := isMarked_pinned hr hc) D i j hij) ≫
        (pinnedMarkMap (stepSpaceMap ψ) hr hc hr' hc').compCell
          (V.sideArr D j i j hij le_rfl) (V.circleArr D j j le_rfl) ≫
        eqToHom (point_compArr_congr (circleObj_map hV D i) (circleObj_map hV D j)
          (lastObj_map hV D) (edge_sideArr_map hV D j i j hij le_rfl)
          (edge_circleArr_map hV D j j le_rfl)) =
      eqToHom (congrArg HoPoint.mk (edge_circleArr_map hV D i i le_rfl)) ≫
        V'.surfaceCell (D.map φ) i j hij := by
  unfold surfaceCell
  refine ((congrArg (· ≫ _) ((pinnedMarkMap (stepSpaceMap ψ) hr hc hr' hc').cell_comp
    _ _)).trans (Category.assoc _ _ _)).trans ?_
  exact (congrArg (_ ≫ ·) (columnSquare_map hV D j i j hij le_rfl)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (moveCircle_map hV D i j i hij le_rfl)).trans (Category.assoc _ _ _)))

end Cells

end SquareValues

end FusionFieldTheory.CosliceTwo
