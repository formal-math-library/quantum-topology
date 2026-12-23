/-
The boxes of the universal boundaries on the replacement of the undercategory.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.UniversalBoundary
import Canon.FusionFieldTheory.Proofs.Extension.RowBoxes
import Canon.Lemmas.HigherCat.ParallelPairsDiagonal

/-!
# The boxes of universal boundaries

Boundaries whose cells are in the components of an extended restriction followed by shifted cells
have at an element of the undercategory the components of the shifted cells of its restrictions to
the rectangles.  At
an arrow with its second cut doubled this is the shifted cell of the vertical edge of the arrow.

## Main results

* `FusionFieldTheory.CircleValue.π₀_mk_boxValue_unit`: the boxes at elements.
* `FusionFieldTheory.CircleValue.π₀_mk_boxValue_doubled`: **the square of an arrow.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory
open HigherCat hiding cellIndex
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (Index model)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels decalage join joinIndex joinRestrict
  lineIndex lineMap verEdge)
open FusionFieldTheory.Extension (boxValue cutsAt)

noncomputable section

namespace FusionFieldTheory.CircleValue

/-- Shifted cells of a composite are those of the second map at the images. -/
theorem shiftedValue_comp_app {X Y M : Local.Diagram 2} (f : X ⟶ Y)
    (g : Y ⟶ onLevels shiftLevels ⋙ M) (m a b : ℕ)
    (z : (X.obj (Index.mk m (cellIndex a b))) _⦋0⦌) :
    (shiftedValue (f ≫ g) m a b).app (op ⦋0⦌) z =
      (shiftedValue g m a b).app (op ⦋0⦌) ((f.app _).app (op ⦋0⦌) z) :=
  rfl

/-- The values at a simplex of two equal composites out of a restricted diagram. -/
theorem app_app_of_whiskerLeft_eq {I J : Type} [SmallCategory I] [SmallCategory J] {K : I ⥤ J}
    {X Y Y' : J ⥤ SSet.{0}} {Z : I ⥤ SSet.{0}} {a : X ⟶ Y} {b : X ⟶ Y'} {e : K ⋙ Y ⟶ Z}
    {c : K ⋙ Y' ⟶ Z} (h : Functor.whiskerLeft K a ≫ e = Functor.whiskerLeft K b ≫ c) (d : I)
    (y : (X.obj (K.obj d)) _⦋0⦌) :
    (e.app d).app (op ⦋0⦌) ((a.app (K.obj d)).app (op ⦋0⦌) y) =
      (c.app d).app (op ⦋0⦌) ((b.app (K.obj d)).app (op ⦋0⦌) y) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h d) (op ⦋0⦌)) y

/-- At a pair the restriction of the total space at a join is that to the two sides. -/
theorem joinRestrict_app_pair (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (m : ℕ)
    (p q : SimplexCategory) :
    (joinRestrict D).app (Index.mk m (Codiagonal.pairIndex p q)) =
      Codiagonal.restrict D m (Codiagonal.inRight p q) (Codiagonal.inLeft p q)
        (Codiagonal.isBelow_join p q) := by
  refine congrArg (fun t ↦ Canon.mapSpace.precomp t (model D) ≫ _) ?_
  refine (cancel_mono (Local.part (Codiagonal.triangle _ _)).ι).1 ?_
  refine congrArg Local.corepMap (Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ ?_)))
  fin_cases i <;> rfl

/-- The place of a cell with one step in the second direction as a pair. -/
def verPlace : cellIndex 0 1 ⟶ Codiagonal.pairIndex ⦋0⦌ ⦋1⦌ := fun i ↦ match i with
  | 0 => 𝟙 ⦋0⦌
  | 1 => 𝟙 ⦋1⦌

/-- An arrow with its second cut doubled restricts to its vertical edge. -/
theorem joinRestrict_doubled (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (m : ℕ) :
    (Codiagonal.total D m).map (SimplexCategory.σ (1 : Fin 2)).op ≫
        (joinRestrict D).app (Index.mk m (cellIndex 0 1)) =
      verEdge D m ≫ (model D).map (Local.vertexIndex m (verPlace : cellIndex 0 1 ⟶ _)) := by
  let v := Local.vertexIndex m (verPlace : cellIndex 0 1 ⟶ _)
  have hv : (joinIndex.map v : lineIndex m (join ⦋0⦌ ⦋1⦌) ⟶ lineIndex m (join ⦋0⦌ ⦋1⦌)) = 𝟙 _ := by
    refine Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    change Codiagonal.joinMap (𝟙 ⦋0⦌) (𝟙 ⦋1⦌) = 𝟙 (join ⦋0⦌ ⦋1⦌)
    exact Codiagonal.join_hom_ext ((Codiagonal.inRight_joinMap _ _).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm))
      ((Codiagonal.inLeft_joinMap _ _).trans ((Category.id_comp _).trans (Category.comp_id _).symm))
  have h : (joinRestrict D).app (Index.mk m (cellIndex 0 1)) =
      Codiagonal.restrict D m (Codiagonal.inRight ⦋0⦌ ⦋1⦌) (Codiagonal.inLeft ⦋0⦌ ⦋1⦌)
        (Codiagonal.isBelow_join _ _) ≫ (model D).map v :=
    ((Category.id_comp _).symm.trans ((congrArg (· ≫ _)
      (((Codiagonal.diagram D).congr_map hv).trans ((Codiagonal.diagram D).map_id _))).symm.trans
        ((joinRestrict D).naturality v))).trans (congrArg (· ≫ _) (joinRestrict_app_pair D m _ _))
  refine (congrArg (_ ≫ ·) h).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_))
  exact (Codiagonal.map_restrict (C := D) (r := m) (SimplexCategory.σ (1 : Fin 2))
    (Codiagonal.inRight ⦋0⦌ ⦋1⦌) (Codiagonal.inLeft ⦋0⦌ ⦋1⦌) (Codiagonal.isBelow_join _ _)).trans
      (Codiagonal.restrict_congr (by decide) (by decide) _)

/-- The image of a cut element under a map out of a diagram of curves. -/
theorem app_cutsAt {F F' : Local.Diagram 1} (f : F ⟶ F') {m : ℕ} {p q : SimplexCategory}
    (α : p ⟶ q) (x : (F.obj (lineIndex m q)) _⦋0⦌) :
    (f.app (lineIndex m p)).app (op ⦋0⦌) (cutsAt α x) =
      cutsAt α ((f.app (lineIndex m q)).app (op ⦋0⦌) x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality (lineMap m α)) (op ⦋0⦌)) x

/-- An element of an undercategory with its second cut doubled, restricted, is the vertical
edge. -/
theorem joinRestrict_fromTotal_doubled (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (m : ℕ)
    (x : ((Functor.uncurry.obj (Codiagonal.obj D)).obj (lineIndex m ⦋1⦌)) _⦋0⦌) :
    ((joinRestrict D).app (Index.mk m (cellIndex 0 1))).app (op ⦋0⦌)
        (((fromTotal D).app (lineIndex m (join ⦋0⦌ ⦋1⦌))).app (op ⦋0⦌)
          (cutsAt (SimplexCategory.σ (1 : Fin 2)) x)) =
      ((model D).map (Local.vertexIndex m (verPlace : cellIndex 0 1 ⟶ _))).app (op ⦋0⦌)
        ((verEdge D m).app (op ⦋0⦌) (((fromTotal D).app (lineIndex m ⦋1⦌)).app (op ⦋0⦌) x)) := by
  have h := app_cutsAt (fromTotal D)
    (SimplexCategory.σ (1 : Fin 2) : join ⦋0⦌ ⦋1⦌ ⟶ ⦋1⦌) x
  refine (congrArg (fun t ↦ ((joinRestrict D).app (Index.mk m (cellIndex 0 1))).app (op ⦋0⦌) t)
    h).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (joinRestrict_doubled D m) (op ⦋0⦌))
    (((fromTotal D).app (lineIndex m ⦋1⦌)).app (op ⦋0⦌) x)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {M : Local.Diagram 2}
  {e : joinIndex ⋙ underDiagram C ⟶ model (decalage C)}
  (he : Functor.whiskerLeft joinIndex (Canon.InjectiveReplacement.unit _) ≫ e =
    Functor.whiskerLeft joinIndex (fromTotal (decalage C)) ≫ joinRestrict (decalage C))
  {g : model (decalage C) ⟶ onLevels shiftLevels ⋙ M}
  {W : joinIndex ⋙ underDiagram C ⟶ onLevels shiftLevels ⋙ M}
  (hW : ∀ m a b z, SSet.π₀.mk ((shiftedValue W m a b).app (op ⦋0⦌) z) =
    SSet.π₀.mk ((shiftedValue (e ≫ g) m a b).app (op ⦋0⦌) z)) {m : ℕ}

include he hW in
/-- **The boxes at elements** of the undercategory are in the components of the shifted cells of
their restrictions to the rectangles. -/
theorem π₀_mk_boxValue_unit (a b : ℕ)
    (y : ((Functor.uncurry.obj (Codiagonal.obj (decalage C))).obj
      (lineIndex m (join ⦋a⦌ ⦋b⦌))) _⦋0⦌) :
    SSet.π₀.mk ((boxValue W m a b).app (op ⦋0⦌)
        (((Canon.InjectiveReplacement.unit _).app (lineIndex m (join ⦋a⦌ ⦋b⦌))).app (op ⦋0⦌) y)) =
      SSet.π₀.mk ((shiftedValue g m a b).app (op ⦋0⦌)
        (((joinRestrict (decalage C)).app (Index.mk m (cellIndex a b))).app (op ⦋0⦌)
          (((fromTotal (decalage C)).app (lineIndex m (join ⦋a⦌ ⦋b⦌))).app (op ⦋0⦌) y))) := by
  refine (hW m a b _).trans (congrArg SSet.π₀.mk ?_)
  refine (shiftedValue_comp_app e g m a b _).trans
    (congrArg ((shiftedValue g m a b).app (op ⦋0⦌)) ?_)
  exact app_app_of_whiskerLeft_eq he (Index.mk m (cellIndex a b)) y

include he hW in
/-- **The square of an arrow**: at an arrow with its second cut doubled, the boundaries are in
the component of the shifted cell of its vertical edge. -/
theorem π₀_mk_boxValue_doubled
    (x : ((Functor.uncurry.obj (Codiagonal.obj (decalage C))).obj (lineIndex m ⦋1⦌)) _⦋0⦌) :
    SSet.π₀.mk ((boxValue W m 0 1).app (op ⦋0⦌) (cutsAt (SimplexCategory.σ (1 : Fin 2))
        (((Canon.InjectiveReplacement.unit _).app (lineIndex m ⦋1⦌)).app (op ⦋0⦌) x))) =
      SSet.π₀.mk ((shiftedValue g m 0 1).app (op ⦋0⦌)
        (((model (decalage C)).map (Local.vertexIndex m (verPlace : cellIndex 0 1 ⟶ _))).app
          (op ⦋0⦌) ((verEdge (decalage C) m).app (op ⦋0⦌)
            (((fromTotal (decalage C)).app (lineIndex m ⦋1⦌)).app (op ⦋0⦌) x)))) := by
  refine (congrArg (fun t ↦ SSet.π₀.mk ((boxValue W m 0 1).app (op ⦋0⦌) t))
    (app_cutsAt (Canon.InjectiveReplacement.unit _) _ x).symm).trans
    ((π₀_mk_boxValue_unit he hW 0 1 _).trans (congrArg
      (fun t ↦ SSet.π₀.mk ((shiftedValue g m 0 1).app (op ⦋0⦌) t)) ?_))
  exact joinRestrict_fromTotal_doubled (decalage C) m x

end FusionFieldTheory.CircleValue
