/-
The values of shifted cells on composable pairs of arrows of the total simplicial space.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.EdgePairs

/-!
# Composable pairs of arrows read in shifted cells

At the join of an interval with either of its ends the total simplicial space restricts to one of
the two edges of an arrow. So at a simplex with two intervals shifted cells give a composable
pair of triangles with squares on their long sides. For the shifted cells of the undercategory
and arrows with sides in the décalage this pair lies in the component of the pair of these sides.

## Main definitions

* `FusionFieldTheory.Codiagonal.sideCell`: the index of an edge, as that of a cell.
* `FusionFieldTheory.EdgePairs.read`: the pair of a simplex with two intervals.

## Main results

* `FusionFieldTheory.Codiagonal.joinRestrict_degeneracy`: a join is restricted to a rectangle.
* `FusionFieldTheory.EdgePairs.π₀_mk_read_eq`: **the pair of two arrows.**
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  CobordismLow
open HigherCat (SegalGamma NUpleSimplicialSpace shiftUp)
open CobordismLow.Local (Index IsTarget model corepMap part vertexIndex)
open CobordismLow.DimensionTwo.DualPart (cellIndex labelCells)
open FusionFieldTheory.CircleValue (cellMap shiftedCell shiftedValue squareIndex fromTotal)

noncomputable section

namespace FusionFieldTheory

namespace Codiagonal

/-- The index of a rectangle, as that of a cell. -/
def sideCell (r a b : ℕ) : Index.mk r (pairIndex ⦋a⦌ ⦋b⦌) ⟶ Index.mk r (cellIndex a b) :=
  vertexIndex r fun i ↦ match i with
    | 0 => (𝟙 ⦋a⦌ : _)
    | 1 => (𝟙 ⦋b⦌ : _)

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **A join over a simplex is restricted to a rectangle**, spanned by the two parts. -/
theorem joinRestrict_degeneracy (r : ℕ) {n : SimplexCategory} (a b : ℕ) (φ : join ⦋a⦌ ⦋b⦌ ⟶ n)
    (f : ⦋a⦌ ⟶ n) (g : ⦋b⦌ ⟶ n) (hf : inRight ⦋a⦌ ⦋b⦌ ≫ φ = f) (hg : inLeft ⦋a⦌ ⦋b⦌ ≫ φ = g)
    (h : IsBelow f g) :
    (diagram D).map (lineMap r φ : lineIndex r n ⟶ joinIndex.obj (Index.mk r (cellIndex a b))) ≫
        (joinRestrict D).app (Index.mk r (cellIndex a b)) =
      restrict D r f g h ≫ (model D).map (sideCell r a b) := by
  let d := Index.mk r (cellIndex a b)
  have e : corepMap (sideCell r a b) ≫ boxLift r f g h =
      joinLift d ≫ shapeMap (lineMap r φ : lineIndex r n ⟶ joinIndex.obj d) := by
    refine (cancel_mono (part (triangle r n)).ι).1 ?_
    change corepMap (sideCell r a b) ≫ corepMap (vertexIndex r (planeHom f g)) =
      corepMap (joinSides d) ≫
        corepMap (planeIndex (lineMap r φ : lineIndex r n ⟶ joinIndex.obj d))
    refine (Local.corepMap_comp _ _).trans (Eq.trans ?_ (Local.corepMap_comp _ _).symm)
    refine congrArg corepMap (Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ ?_)))
    fin_cases i
    · exact (Category.id_comp f).trans hf.symm
    · exact (Category.id_comp g).trans hg.symm
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ (congrArg (Canon.mapSpace.precomp (boxLift r f g h) (model D) ≫ ·)
    (Local.precomp_evalModel (sideCell r a b)))
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact congrArg (· ≫ (Local.evalModel D d).hom) ((Canon.mapSpace.precomp_comp _ _ _).symm.trans
    ((congrArg (Canon.mapSpace.precomp · (model D)) e.symm).trans
      (Canon.mapSpace.precomp_comp _ _ _)))

end Codiagonal

namespace EdgePairs

open Codiagonal (onLevels shiftLevels joinIndex joinRestrict lineIndex lineMap join inLeft inRight
  total restrict horEdge verEdge sideCell joinRestrict_degeneracy)

section Read

variable {F : Local.Diagram 1} {M : Local.Diagram 2} (W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M)
  (r : ℕ)

/-- The pair of triangles with squares of a simplex with two intervals. -/
def read : F.obj (lineIndex r ⦋2⦌) ⟶ LaxSpan.pairs (labelCells M r) :=
  joinPairs F r ≫ map r W ≫ toLax M r

/-- The triangles of the images of pairs. -/
@[reassoc]
theorem toLax_triangle (k : Fin 2) :
    toLax M r ≫ LaxSpan.half (labelCells M r) k ≫ LaxSpan.triangle (labelCells M r) =
      edge (onLevels shiftLevels ⋙ M) r k ≫ M.map (shiftedCell r 1 0) := by
  fin_cases k
  · exact (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _).symm))
  · exact (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _).symm))

/-- The squares of the images of pairs. -/
@[reassoc]
theorem toLax_square (k : Fin 2) :
    toLax M r ≫ LaxSpan.half (labelCells M r) k ≫ LaxSpan.square (labelCells M r) =
      square (onLevels shiftLevels ⋙ M) r k ≫ M.map (shiftedCell r 0 1) := by
  fin_cases k
  · exact (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (Category.assoc _ _ _).symm))
  · exact (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (Category.assoc _ _ _).symm))

/-- The triangle of a half is the value at the join with the first end. -/
theorem read_triangle (k : Fin 2) :
    read W r ≫ LaxSpan.half (labelCells M r) k ≫ LaxSpan.triangle (labelCells M r) =
      F.map (piece r k ≫ edgeIndex r) ≫ shiftedValue W r 1 0 :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (toLax_triangle r k)).trans (map_edge_assoc W k _)))).trans
      (joinPairs_edge_assoc F k _))

/-- The square of a half is the value at the join with the second end. -/
theorem read_square (k : Fin 2) :
    read W r ≫ LaxSpan.half (labelCells M r) k ≫ LaxSpan.square (labelCells M r) =
      F.map (piece r k ≫ squareIndex r) ≫ shiftedValue W r 0 1 :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (toLax_square r k)).trans (map_square_assoc W k _)))).trans
      (joinPairs_square_assoc F k _))

end Read

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {e : joinIndex ⋙ Canon.InjectiveReplacement.obj (Functor.uncurry.obj (Codiagonal.obj D)) ⟶
    model D}
  (he : Functor.whiskerLeft joinIndex (Canon.InjectiveReplacement.unit _) ≫ e =
    Functor.whiskerLeft joinIndex (fromTotal D) ≫ joinRestrict D) (r : ℕ)

include he in
/-- The extended restriction at the join of an arrow of the total simplicial space. -/
theorem unit_join (a b : ℕ) (φ : join ⦋a⦌ ⦋b⦌ ⟶ ⦋1⦌) (f : ⦋a⦌ ⟶ ⦋1⦌) (h : ⦋b⦌ ⟶ ⦋1⦌)
    (hf : inRight ⦋a⦌ ⦋b⦌ ≫ φ = f) (hh : inLeft ⦋a⦌ ⦋b⦌ ≫ φ = h)
    (hb : Codiagonal.IsBelow f h) :
    (Canon.InjectiveReplacement.unit (Functor.uncurry.obj (Codiagonal.obj D))).app
          (lineIndex r ⦋1⦌) ≫
        (Canon.InjectiveReplacement.obj (Functor.uncurry.obj (Codiagonal.obj D))).map
          (lineMap r φ : lineIndex r ⦋1⦌ ⟶ joinIndex.obj (Index.mk r (cellIndex a b))) ≫
        e.app (Index.mk r (cellIndex a b)) =
      (fromTotal D).app (lineIndex r ⦋1⦌) ≫
        restrict D r f h hb ≫ (model D).map (sideCell r a b) := by
  let u := Canon.InjectiveReplacement.unit (Functor.uncurry.obj (Codiagonal.obj D))
  let ι : lineIndex r ⦋1⦌ ⟶ joinIndex.obj (Index.mk r (cellIndex a b)) := lineMap r φ
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ e.app _) (u.naturality ι).symm).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (congrArg (fun t ↦ NatTrans.app t (Index.mk r (cellIndex a b))) he)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (joinRestrict D).app _)
    ((fromTotal D).naturality ι)).trans ((Category.assoc _ _ _).trans ?_))
  exact congrArg ((fromTotal D).app (lineIndex r ⦋1⦌) ≫ ·)
    (joinRestrict_degeneracy r a b φ f h hf hh hb)

/-- A composite at a vertex. -/
theorem app_app_of_comp_eq {A B Y : SSet.{0}} {u : A ⟶ B} {v : B ⟶ Y} {w : A ⟶ Y} (h : u ≫ v = w)
    (E : A _⦋0⦌) : v.app (op ⦋0⦌) (u.app (op ⦋0⦌) E) = w.app (op ⦋0⦌) E := by
  subst h
  rfl

/-- Out of the uncurried total simplicial spaces a value is that on the total ones. -/
theorem app_fromTotal_comp (x : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ) {Y : SSet.{0}}
    (p : (Codiagonal.diagram D).obj x ⟶ Y) (E : ((Codiagonal.diagram D).obj x) _⦋0⦌) :
    ((fromTotal D).app x ≫ p).app (op ⦋0⦌) E = p.app (op ⦋0⦌) E :=
  rfl

include he in
/-- The extended restriction at a piece which is an arrow. -/
theorem app_map_join (a b : ℕ) (φ : join ⦋a⦌ ⦋b⦌ ⟶ ⦋1⦌) (f : ⦋a⦌ ⟶ ⦋1⦌) (h : ⦋b⦌ ⟶ ⦋1⦌)
    (hf : inRight ⦋a⦌ ⦋b⦌ ≫ φ = f) (hh : inLeft ⦋a⦌ ⦋b⦌ ≫ φ = h)
    (hb : Codiagonal.IsBelow f h)
    {x : ((Canon.InjectiveReplacement.obj (Functor.uncurry.obj (Codiagonal.obj D))).obj
      (lineIndex r ⦋1⦌)) _⦋0⦌} {E : ((total D r) _⦋1⦌) _⦋0⦌}
    (hx : x = ((Canon.InjectiveReplacement.unit (Functor.uncurry.obj (Codiagonal.obj D))).app
      (lineIndex r ⦋1⦌)).app (op ⦋0⦌) E) :
    ((Canon.InjectiveReplacement.obj (Functor.uncurry.obj (Codiagonal.obj D))).map
          (lineMap r φ : lineIndex r ⦋1⦌ ⟶ joinIndex.obj (Index.mk r (cellIndex a b))) ≫
        e.app (Index.mk r (cellIndex a b))).app (op ⦋0⦌) x =
      ((model D).map (sideCell r a b)).app (op ⦋0⦌) ((restrict D r f h hb).app (op ⦋0⦌) E) := by
  subst hx
  exact (app_app_of_comp_eq (unit_join he r a b φ f h hf hh hb) E).trans
    (app_fromTotal_comp _ _ E)

variable {M : Local.Diagram 2} {g : model D ⟶ onLevels shiftLevels ⋙ M}
  {W : Functor.uncurry.obj D ⟶ onLevels shiftLevels ⋙ M}

include he in
/-- **The pair of two arrows.** If `g` is `W` up to a path, a simplex whose intervals are arrows
with sides from a pair `pt` has the pair of values in the component of the image of `pt`. -/
theorem π₀_mk_read_eq (hM : Canon.IsInjectivelyFibrant M)
    (hg : SSet.π₀.mk (Canon.mapSpace.ofHom ((Canon.InjectiveReplacement.unit _ ≫ g) ≫
        Canon.InjectiveReplacement.unit (onLevels shiftLevels ⋙ M))) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (W ≫
        Canon.InjectiveReplacement.unit (onLevels shiftLevels ⋙ M))))
    (S : ((Canon.InjectiveReplacement.obj (Functor.uncurry.obj (Codiagonal.obj D))).obj
      (lineIndex r ⦋2⦌)) _⦋0⦌)
    (E : Fin 2 → ((total D r) _⦋1⦌) _⦋0⦌)
    (hS : ∀ k, ((Canon.InjectiveReplacement.obj (Functor.uncurry.obj (Codiagonal.obj D))).map
        (piece r k)).app (op ⦋0⦌) S =
      ((Canon.InjectiveReplacement.unit (Functor.uncurry.obj (Codiagonal.obj D))).app
        (lineIndex r ⦋1⦌)).app (op ⦋0⦌) (E k))
    (pt : (pairs (Functor.uncurry.obj D) r) _⦋0⦌)
    (hh : ∀ k, ((model D).map (sideCell r 1 0)).app (op ⦋0⦌)
        ((horEdge D r).app (op ⦋0⦌) (E k)) =
      ((Canon.InjectiveReplacement.unit (Functor.uncurry.obj D)).app _).app (op ⦋0⦌)
        ((edge _ r k).app (op ⦋0⦌) pt))
    (hv : ∀ k, ((model D).map (sideCell r 0 1)).app (op ⦋0⦌)
        ((verEdge D r).app (op ⦋0⦌) (E k)) =
      ((Canon.InjectiveReplacement.unit (Functor.uncurry.obj D)).app _).app (op ⦋0⦌)
        ((square _ r k).app (op ⦋0⦌) pt)) :
    SSet.π₀.mk ((read (e ≫ g) r).app (op ⦋0⦌) S) =
      SSet.π₀.mk ((toLax M r).app (op ⦋0⦌) ((map r W).app (op ⦋0⦌) pt)) := by
  let R := Canon.InjectiveReplacement.obj (Functor.uncurry.obj (Codiagonal.obj D))
  let u := Canon.InjectiveReplacement.unit (Functor.uncurry.obj D)
  have key : (map r e).app (op ⦋0⦌) ((joinPairs R r).app (op ⦋0⦌) S) =
      (map r u).app (op ⦋0⦌) pt := by
    refine point_ext (fun k ↦ ?_) fun k ↦ ?_
    · refine (app_app_of_comp_eq (map_edge e k) _).trans ?_
      refine Eq.trans ?_ (app_app_of_comp_eq (map_edge u k) _).symm
      refine Eq.trans ?_ (hh k)
      refine (congrArg ((e.app _).app (op ⦋0⦌))
        (app_app_of_comp_eq (joinPairs_edge R k) S)).trans ?_
      refine Eq.trans ?_ (app_map_join he r 1 0 (SimplexCategory.σ (0 : Fin 2)) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (by decide) (by decide)
        (Codiagonal.isBelow_const_zero _ _) (hS k))
      exact congrArg (fun t ↦ (e.app _).app (op ⦋0⦌) (t.app (op ⦋0⦌) S)) (R.map_comp _ _)
    · refine (app_app_of_comp_eq (map_square e k) _).trans ?_
      refine Eq.trans ?_ (app_app_of_comp_eq (map_square u k) _).symm
      refine Eq.trans ?_ (hv k)
      refine (congrArg ((e.app _).app (op ⦋0⦌))
        (app_app_of_comp_eq (joinPairs_square R k) S)).trans ?_
      refine Eq.trans ?_ (app_map_join he r 0 1 (SimplexCategory.σ (1 : Fin 2))
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌) (by decide) (by decide)
        (Codiagonal.isBelow_const_last _ _) (hS k))
      exact congrArg (fun t ↦ (e.app _).app (op ⦋0⦌) (t.app (op ⦋0⦌) S)) (R.map_comp _ _)
  have hcomp : (map r (e ≫ g)).app (op ⦋0⦌) ((joinPairs R r).app (op ⦋0⦌) S) =
      (map r (u ≫ g)).app (op ⦋0⦌) pt :=
    (app_app_of_comp_eq (map_comp e g) _).symm.trans
      ((congrArg ((map r g).app (op ⦋0⦌)) key).trans (app_app_of_comp_eq (map_comp u g) pt))
  refine Eq.trans ?_ (π₀_mk_toLax_eq hM hg pt)
  exact congrArg SSet.π₀.mk (congrArg ((toLax M r).app (op ⦋0⦌)) hcomp)

end EdgePairs

end FusionFieldTheory
