/-
Edges between objects as arrows and as pinned cells.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.AdjointCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.LevelsAdjoint
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ConstantPins

/-!
# Edges between objects as arrows with constant paths

An edge of the levels `(m, 0, …, 0)` between two objects is an arrow between them, with constant
paths; its 1-morphism is the edge with constant pins, and its class as a cell is the class of its
pinned image. So two edges of a space of arrows whose pinned images are cells of adjoint arrows
are adjoint 1-morphisms there.

## Main results

* `FusionFieldTheory.Colour.edge_arr_exactArr`: the 1-morphism of an edge.
* `FusionFieldTheory.Colour.nonempty_adjunction_valueArr_of_areAdjointCells`: **adjoint edges.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Algebras (markObj markIndexHom markIndex_hom_ext)
open FusionFieldTheory.Dualizable
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Colour

variable {n : ℕ} (Y : NUpleSimplicialSpace.{0} (n + 2))

/-- The index of a cell of degree one over the index of an edge of the first direction. -/
def edgePlace : (cellIndexFunctor 1 (n + 2)).obj (⦋1⦌, ⦋0⦌) ⟶
    (consFunctor (n + 1)).obj (⦋1⦌, zeroIndex (n + 1)) :=
  fun i => Fin.cases (𝟙 _) (fun _ => SimplexCategory.const _ _ 0) i

/-- The index of an edge of the first direction over that of a cell of degree one. -/
def placeEdge : (consFunctor (n + 1)).obj (⦋1⦌, zeroIndex (n + 1)) ⟶
    (cellIndexFunctor 1 (n + 2)).obj (⦋1⦌, ⦋0⦌) :=
  fun i => Fin.cases (𝟙 _) (fun _ => SimplexCategory.const _ _ 0) i

/-- An edge of the levels `(m, 0, …, 0)` as a cell. -/
def edgeCell (e : (Y.zeroSlice _⦋1⦌) _⦋0⦌) : levelPoint (Y.cells 1) 1 :=
  (Y.map (edgePlace (n := n)).op).app (op ⦋0⦌) e

/-- A cell of height zero as an edge of the levels `(m, 0, …, 0)`. -/
def cellEdge (S : levelPoint (Y.cells 1) 1) : (Y.zeroSlice _⦋1⦌) _⦋0⦌ :=
  (Y.map (placeEdge (n := n)).op).app (op ⦋0⦌) S

variable {Y}

/-- Operators of a space compose on points. -/
theorem map_app_map_app {p q r : Fin (n + 2) → SimplexCategory} (u : p ⟶ q) (v : q ⟶ r)
    (z : (Y.obj (op r)) _⦋0⦌) :
    (Y.map u.op).app (op ⦋0⦌) ((Y.map v.op).app (op ⦋0⦌) z) =
      (Y.map (u ≫ v).op).app (op ⦋0⦌) z := by
  rw [op_comp, Y.map_comp]
  rfl

/-- The operator of an endomorphism of an index equal to the identity is the identity. -/
theorem map_app_eq_self {p : Fin (n + 2) → SimplexCategory} {u : p ⟶ p} (h : u = 𝟙 p)
    (z : (Y.obj (op p)) _⦋0⦌) : (Y.map u.op).app (op ⦋0⦌) z = z := by
  subst h
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (Y.map_id (op p)) (op ⦋0⦌)) z

/-- A cell of height zero is the cell of its edge. -/
theorem edgeCell_cellEdge (S : levelPoint (Y.cells 1) 1) : edgeCell Y (cellEdge Y S) = S := by
  refine (map_app_map_app _ _ S).trans (map_app_eq_self (funext fun i => ?_) S)
  induction i using Fin.cases with
  | zero => rfl
  | succ j => induction j using Fin.cases <;> exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- A mark is the mark of its object. -/
theorem objMark_markObj (j : levelPoint (Y.cells 1) 0) : objMark Y (markObj Y j) = j := by
  exact (map_app_map_app _ _ j).trans (map_app_eq_self (markIndex_hom_ext _ _) j)

/-- The source of the edge of a cell. -/
theorem edgeSource_cellEdge (S : levelPoint (Y.cells 1) 1) :
    edgeSource Y.zeroSlice (cellEdge Y S) = Y.objZero (markObj Y (startOf S)) := by
  refine (map_app_map_app _ _ S).trans (Eq.symm ?_)
  refine (congrArg _ (map_app_map_app _ _ S)).trans ((map_app_map_app _ _ S).trans ?_)
  refine congrArg (fun t => (Y.map (Quiver.Hom.op t)).app (op ⦋0⦌) S) (funext fun i => ?_)
  induction i using Fin.cases with
  | zero => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => rfl))
  | succ j => induction j using Fin.cases <;> exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- The target of the edge of a cell. -/
theorem edgeTarget_cellEdge (S : levelPoint (Y.cells 1) 1) :
    edgeTarget Y.zeroSlice (cellEdge Y S) = Y.objZero (markObj Y (endOf S)) := by
  refine (map_app_map_app _ _ S).trans (Eq.symm ?_)
  refine (congrArg _ (map_app_map_app _ _ S)).trans ((map_app_map_app _ _ S).trans ?_)
  refine congrArg (fun t => (Y.map (Quiver.Hom.op t)).app (op ⦋0⦌) S) (funext fun i => ?_)
  induction i using Fin.cases with
  | zero => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => rfl))
  | succ j => induction j using Fin.cases <;> exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- An edge between two objects as an arrow, with constant paths. -/
def exactArr {x y : Y.Obj} (S : levelPoint (Y.cells 1) 1)
    (hs : edgeSource Y.zeroSlice (cellEdge Y S) = Y.objZero x)
    (ht : edgeTarget Y.zeroSlice (cellEdge Y S) = Y.objZero y) : (Y.homSpace x y).Obj :=
  let t := mapSpace.point Y.zeroSlice (cellEdge Y S) hs ht
  t

/-- A cell with exact ends as a level of a space of arrows. -/
def homLift {x y : Y.Obj} (b : SimplexCategoryᵒᵖ)
    {a : Δ[0] ⟶ (Y.curry.obj (op ⦋1⦌)).obj ((onePlace n).op.obj b)}
    (w : a ≫ (arrowEnds Y).app b = 𝟙 _ ≫ (Dualizable.objPair Y x y).app b) :
    Δ[0] ⟶ (Y.homSpace x y).zeroSlice.obj b :=
  hoPullback.lift w

/-- A cell with exact ends, pinned. -/
theorem homLift_comp_pairPins {x y : Y.Obj} (b : SimplexCategoryᵒᵖ)
    {a : Δ[0] ⟶ (Y.curry.obj (op ⦋1⦌)).obj ((onePlace n).op.obj b)}
    (w : a ≫ (arrowEnds Y).app b = 𝟙 _ ≫ (Dualizable.objPair Y x y).app b) :
    homLift b w ≫ (pairPins Y x y).app b = hoPullback.lift w ≫
      hoPullback.map ((placeInv Y (op ⦋1⦌)).app b) ((pairMark Y x y).app b) ((endsInv Y).app b)
        (congrArg (fun t => t.app b) (ends_comp_endsInv Y))
        (congrArg (fun t => t.app b) (objPoints_comp_endsInv Y x y)) :=
  rfl

/-- A cell with exact ends, pinned, has at each vertex the constant pin of its object. -/
theorem homLift_pairPins_vertex {x y : Y.Obj} (b : SimplexCategoryᵒᵖ)
    {a : Δ[0] ⟶ (Y.curry.obj (op ⦋1⦌)).obj ((onePlace n).op.obj b)}
    (w : a ≫ (arrowEnds Y).app b = 𝟙 _ ≫ (Dualizable.objPair Y x y).app b) (v : Fin 2) :
    (homLift b w ≫ (pairPins Y x y).app b) ≫
        ((pinned (Y.cells 1)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app b =
      hoPullback.lift (const_comp_vertexLeg (objMark Y (![x, y] v))) ≫
        ((pinned (Y.cells 1)).obj (op ⦋0⦌)).map (SimplexCategory.const b.unop ⦋0⦌ 0).op := by
  rw [homLift_comp_pairPins]
  dsimp only [Bridge.pinned, hoPullbackRows]
  refine lift_map_map_eq
    (h' := congrArg (fun t => t.app b)
      ((vertexLeg (Y.cells 1)).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).symm)
    (k' := congrArg (fun t => t.app b)
      ((markLeg (Y.cells 1)).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).symm)
    (h₃ := (((vertexLeg (Y.cells 1)).app (op ⦋0⦌)).naturality
      (SimplexCategory.const b.unop ⦋0⦌ 0).op).symm)
    (k₃ := (((markLeg (Y.cells 1)).app (op ⦋0⦌)).naturality
      (SimplexCategory.const b.unop ⦋0⦌ 0).op).symm) ?_ ?_
  · have hw : a ≫ (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app ((onePlace n).op.obj b) =
        (Y.objPoint (![x, y] v)).app ((onePlace n).op.obj b) := by
      fin_cases v
      · exact ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ CartesianMonoidalCategory.fst _ _) w)).trans
            ((Category.assoc _ _ _).trans (Category.id_comp _))
      · exact ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ CartesianMonoidalCategory.snd _ _) w)).trans
            ((Category.assoc _ _ _).trans (Category.id_comp _))
    refine (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) (congrArg (fun t => t.app b)
      (curryMap_comp_placeInv Y (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op)).symm).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hw).trans
      ((objPoint_comp_placeInv Y _ b).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)))
    exact congrArg SSet.const (congrArg _ (discreteVertexMap_app_zero _ _))
  · refine ((congrArg (· ≫ _) (Category.id_comp _)).trans (SSet.const_comp _ _)).trans
      (Eq.symm ?_)
    refine (congrArg (· ≫ _) (rfl : _ = SSet.const (X := Δ[0])
      (Y := discrete.obj (Fin 1 → levelPoint (Y.cells 1) 0)) fun _ => objMark Y (![x, y] v))).trans
      ((SSet.const_comp _ _).trans ?_)
    exact congrArg SSet.const (funext fun u : Fin 1 => by fin_cases v <;> rfl)

/-- The arrow of an edge with exact ends, at the levels of the cells. -/
theorem exists_objZero_exactArr {x y : Y.Obj} (S : levelPoint (Y.cells 1) 1)
    (hs : edgeSource Y.zeroSlice (cellEdge Y S) = Y.objZero x)
    (ht : edgeTarget Y.zeroSlice (cellEdge Y S) = Y.objZero y) :
    ∃ w : (SSet.const (cellEdge Y S) ≫ (Y.curry.obj (op ⦋1⦌)).map
        (toZero ((onePlace n).obj ⦋0⦌)).op) ≫ (arrowEnds Y).app (op ⦋0⦌) =
          𝟙 _ ≫ (Dualizable.objPair Y x y).app (op ⦋0⦌),
      (Y.homSpace x y).objZero (exactArr S hs ht) = SSet.yonedaEquiv (homLift (op ⦋0⦌) w) := by
  refine ⟨?_, ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (SSet.const (cellEdge Y S) ≫ ·)
      ((CartesianMonoidalCategory.lift (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).naturality (toZero _).op)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_
      ((CartesianMonoidalCategory.lift (Y.objPoint x) (Y.objPoint y)).naturality
        (toZero _).op).symm)
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · exact (SSet.const_comp _ _).trans (congrArg SSet.const hs)
    · exact (SSet.const_comp _ _).trans (congrArg SSet.const ht)
  · refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
    dsimp only [homLift, homSpace, hoPullbackFunctor]
    exact (hoPullback.lift_map _ _ _ _ _ _).trans
      (hoPullback.lift_congr _ rfl (Category.id_comp _))

/-- The arrow of an edge with exact ends lies over the edge. -/
theorem mapPoint_pinnedι_exactArr (hY : IsCompleteNFoldSegal Y) {x y : Y.Obj}
    (S : levelPoint (Y.cells 1) 1)
    (hs : edgeSource Y.zeroSlice (cellEdge Y S) = Y.objZero x)
    (ht : edgeTarget Y.zeroSlice (cellEdge Y S) = Y.objZero y) :
    mapPoint (pinnedι (Y.cells 1)) (arr hY (exactArr S hs ht)).edge = S := by
  obtain ⟨w, hw⟩ := exists_objZero_exactArr S hs ht
  refine (mapPoint_pinnedι_arrFunctor hY x y (exactArr S hs ht)).trans ?_
  rw [hw]
  refine (congrArg _ (SSet.yonedaEquiv_comp _ _).symm).trans ?_
  refine (congrArg _ (congrArg SSet.yonedaEquiv (hoPullback.lift_fst w))).trans ?_
  refine (congrArg _ (SSet.yonedaEquiv_comp _ _)).trans ?_
  rw [SSet.yonedaEquiv_const]
  refine Eq.trans ?_ (edgeCell_cellEdge S)
  refine (map_app_map_app _ _ (cellEdge Y S)).trans ?_
  refine congrArg (fun t => (Y.map (Quiver.Hom.op t)).app (op ⦋0⦌) (cellEdge Y S))
    (funext fun i => ?_)
  induction i using Fin.cases with
  | zero => rfl
  | succ j => exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- **The 1-morphism of an edge with exact ends is the edge with constant pins.** -/
theorem edge_arr_exactArr (hY : IsCompleteNFoldSegal Y) {x y : Y.Obj}
    (S : levelPoint (Y.cells 1) 1)
    (hs : edgeSource Y.zeroSlice (cellEdge Y S) = Y.objZero x)
    (ht : edgeTarget Y.zeroSlice (cellEdge Y S) = Y.objZero y) :
    (arr hY (exactArr S hs ht)).edge = pinAt S := by
  obtain ⟨w, hw⟩ := exists_objZero_exactArr S hs ht
  have hv : ∀ v, levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (arr hY (exactArr S hs ht)).edge =
      pinPoint (objMark Y (![x, y] v)) := fun v => by
    refine (congrArg _ (congrArg (((pairPins Y x y).app (op ⦋0⦌)).app (op ⦋0⦌)) hw)).trans ?_
    refine (congrArg _ (SSet.yonedaEquiv_comp _ _).symm).trans
      ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
        ((homLift_pairPins_vertex (op ⦋0⦌) w v).trans ?_)))
    rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  have himg := mapPoint_pinnedι_exactArr hY S hs ht
  refine pinned_point_ext (himg.trans (mapPoint_pinnedι_pinAt S).symm) fun v => ?_
  rw [hv v, levelMap_const_pinAt]
  refine congrArg pinPoint ((mapPoint_pinnedι_pinPoint _).symm.trans ?_)
  rw [← hv v, ← levelMap_mapPoint, himg]

/-- The arrow of an edge with exact ends is that of the edge. -/
theorem zeroArrow_exactArr {x y : Y.Obj} (S : levelPoint (Y.cells 1) 1)
    (hs : edgeSource Y.zeroSlice (cellEdge Y S) = Y.objZero x)
    (ht : edgeTarget Y.zeroSlice (cellEdge Y S) = Y.objZero y) :
    zeroArrow (exactArr S hs ht) = HoArrow.ofEdge (cellEdge Y S) :=
  HoArrow.mk_point_eq_ofEdge (cellEdge Y S) hs ht

/-- The class of an arrow between two arrows is the pinned image of its arrow. -/
theorem arrow_edgeFunctor_map_homMk (hY : IsCompleteNFoldSegal Y) {x y : Y.Obj}
    {u v : (Y.homSpace x y).Obj} (c : ((Y.homSpace x y).homSpace u v).Obj) :
    HoPoint.arrow ((edgeFunctor hY x y).map (hoCat.homMk c)) =
      (zeroArrow c).map (pairPins Y x y) :=
  (HoPoint.arrow_map (pairPins Y x y) _).trans
    (congrArg (HoArrow.map (pairPins Y x y)) (arrow_zeroFunctor_map_homMk _ c))

/-- An edge between two marks as an arrow between their objects. -/
def endsArr (S : levelPoint (Y.cells 1) 1) {j k : levelPoint (Y.cells 1) 0} (hs : startOf S = j)
    (ht : endOf S = k) : (Y.homSpace (markObj Y j) (markObj Y k)).Obj :=
  exactArr S ((edgeSource_cellEdge S).trans (congrArg (fun i => Y.objZero (markObj Y i)) hs))
    ((edgeTarget_cellEdge S).trans (congrArg (fun i => Y.objZero (markObj Y i)) ht))

/-- The arrow of an edge between two marks is that of the edge. -/
theorem zeroArrow_endsArr (S : levelPoint (Y.cells 1) 1) {j k : levelPoint (Y.cells 1) 0}
    (hs : startOf S = j) (ht : endOf S = k) :
    zeroArrow (endsArr S hs ht) = HoArrow.ofEdge (cellEdge Y S) :=
  zeroArrow_exactArr S _ _

/-- Edges are adjoint as soon as their arrows are. -/
theorem nonempty_adjunction_valueArr_of_endsArr (hY : IsCompleteNFoldSegal Y)
    {hr : ∀ a, IsSegalSpace ((Y.cells 1).obj a)}
    {hc : ∀ b, IsSegalSpace (Y.cells 1 ⋙ (evaluation _ _).obj b)}
    {S₀ S : levelPoint (Y.cells 1) 1} (h₀ : startOf S = endOf S₀) (h₁ : endOf S = startOf S₀)
    (adj : Nonempty (arr hY (endsArr S₀ rfl rfl) ⊣ arr hY (endsArr S h₀ h₁))) :
    Nonempty (Bicategory.Adjunction (valueArr hr hc S₀ rfl rfl) (valueArr hr hc S h₀ h₁)) :=
  CosliceTwo.nonempty_adjunction_of_edge_eq (hr := hr) (hc := hc)
    (a := pt hY (markObj Y (startOf S₀))) (b := pt hY (markObj Y (endOf S₀)))
    (objMark_markObj (startOf S₀))
    (objMark_markObj (endOf S₀)) (edge_arr_exactArr hY S₀ _ _) (edge_arr_exactArr hY S _ _) adj

/-- Classes with one arrow agree up to the names of their ends. -/
theorem exists_comp_eqToHom_of_arrow_eq {W : SimplicialObject SSet.{0}} {hW : IsSegalSpace W}
    {p q p' q' : HoPoint hW} {φ : p ⟶ q} {φ' : p' ⟶ q'}
    (h : HoPoint.arrow φ = HoPoint.arrow φ') :
    ∃ (hp : p = p') (hq : q = q'), φ ≫ eqToHom hq = eqToHom hp ≫ φ' := by
  obtain rfl : p = p' := congrArg HoPoint.mk (congrArg HoArrow.src h)
  obtain rfl : q = q' := congrArg HoPoint.mk (congrArg HoArrow.tgt h)
  obtain rfl := HoPoint.arrow_injective h
  exact ⟨rfl, rfl, by simp⟩

section TwoFold

variable {H : NUpleSimplicialSpace.{0} 2}

/-- An edge of a 2-fold space as an arrow between the objects of its ends. -/
def flatArr (S : levelPoint (H.cells 1) 1) {j k : levelPoint (H.cells 1) 0} (hs : startOf S = j)
    (ht : endOf S = k) : (H.homSpace (markObj (n := 0) H j) (markObj (n := 0) H k)).Obj :=
  endsArr (n := 0) S hs ht

/-- An edge of a 2-fold space as an edge of the levels `(m, 0)`. -/
abbrev flatEdge (S : levelPoint (H.cells 1) 1) : (H.zeroSlice _⦋1⦌) _⦋0⦌ :=
  cellEdge (n := 0) H S

/-- The arrow of an edge of a 2-fold space is that of the edge. -/
theorem zeroArrow_flatArr (S : levelPoint (H.cells 1) 1) {j k : levelPoint (H.cells 1) 0}
    (hs : startOf S = j) (ht : endOf S = k) :
    zeroArrow (flatArr S hs ht) = HoArrow.ofEdge (flatEdge S) :=
  zeroArrow_endsArr (n := 0) S hs ht

/-- Edges of a 2-fold space are adjoint as soon as their arrows are. -/
theorem nonempty_adjunction_valueArr_of_flatArr (hH : IsCompleteNFoldSegal H)
    {hr : ∀ a, IsSegalSpace ((H.cells 1).obj a)}
    {hc : ∀ b, IsSegalSpace (H.cells 1 ⋙ (evaluation _ _).obj b)}
    {S₀ S : levelPoint (H.cells 1) 1} (h₀ : startOf S = endOf S₀) (h₁ : endOf S = startOf S₀)
    (adj : Extension.HasRightAdjointArr hH (flatArr S₀ rfl rfl) (flatArr S h₀ h₁)) :
    Nonempty (Bicategory.Adjunction (valueArr hr hc S₀ rfl rfl) (valueArr hr hc S h₀ h₁)) :=
  nonempty_adjunction_valueArr_of_endsArr (n := 0) hH h₀ h₁ adj

end TwoFold

variable {X : NUpleSimplicialSpace.{0} 3}

/-- An edge of a space of arrows as a square of pinned cells. -/
def homPins (x y : X.Obj) (S : levelPoint ((X.homSpace x y).cells 1) 1) :
    ((pinned (X.cells 1) _⦋1⦌) _⦋1⦌) _⦋0⦌ :=
  ((pairPins (n := 1) X x y).app (op ⦋1⦌)).app (op ⦋0⦌) (flatEdge S)

/-- The class of an edge of a space of arrows is that of its pinned square. -/
theorem arrow_arrowCell_flatArr (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
    (S : levelPoint ((X.homSpace x y).cells 1) 1) {j k : levelPoint ((X.homSpace x y).cells 1) 0}
    (hs : startOf S = j) (ht : endOf S = k) :
    HoPoint.arrow (arrowCell hX (flatArr S hs ht)) = HoArrow.ofEdge (homPins x y S) :=
  (arrow_edgeFunctor_map_homMk (n := 1) hX (flatArr S hs ht)).trans
    ((congrArg (HoArrow.map (pairPins (n := 1) X x y)) (zeroArrow_flatArr S hs ht)).trans
      (HoArrow.map_ofEdge _ _))

/-- **Adjoint edges.** Edges of a space of arrows whose pinned squares have the classes of cells
of adjoint arrows are adjoint. -/
theorem nonempty_adjunction_valueArr_of_areAdjointCells (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
    {hr : ∀ a, IsSegalSpace (((X.homSpace x y).cells 1).obj a)}
    {hc : ∀ b, IsSegalSpace ((X.homSpace x y).cells 1 ⋙ (evaluation _ _).obj b)}
    {S₀ S : levelPoint ((X.homSpace x y).cells 1) 1} (h₀ : startOf S = endOf S₀)
    (h₁ : endOf S = startOf S₀)
    {p q : HoPoint ((isMarked_cells (n := 1) hX).isPinned.segal 1)} {φ : p ⟶ q} {ψ : q ⟶ p}
    (hφ : HoPoint.arrow φ = HoArrow.ofEdge (homPins x y S₀))
    (hψ : HoPoint.arrow ψ = HoArrow.ofEdge (homPins x y S))
    (h : AreAdjointCells hX φ ψ) :
    Nonempty (Bicategory.Adjunction (valueArr hr hc S₀ rfl rfl) (valueArr hr hc S h₀ h₁)) := by
  obtain ⟨hp, hq, hd⟩ := exists_comp_eqToHom_of_arrow_eq
    (hφ.trans (arrow_arrowCell_flatArr hX S₀ rfl rfl).symm)
  obtain ⟨_, _, he⟩ := exists_comp_eqToHom_of_arrow_eq
    (hψ.trans (arrow_arrowCell_flatArr hX S h₀ h₁).symm)
  exact nonempty_adjunction_valueArr_of_flatArr (isCompleteNFoldSegal_homSpace hX x y) h₀ h₁
    ((areAdjointCells_iff_of_eq hp hq hd he).1 h).nonempty_adjunction

end FusionFieldTheory.Colour

end
