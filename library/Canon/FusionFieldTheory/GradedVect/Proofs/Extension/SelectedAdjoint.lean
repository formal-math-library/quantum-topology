/-
Adjoint edges from adjoint arrows.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.ArrowTranspose
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.AdjointPath
import Canon.FusionFieldTheory.Proofs.Dualizable.ReadingConj
import Canon.HigherCat.UnderlyingSegal

/-!
# Adjoint edges from adjoint arrows

In a 3-fold space read in a diagram, the cells of the space of arrows between two objects lie in
the edges of the last two directions over an edge of the first, and adjoint arrows there give
adjoint edges.

## Main definitions

* `FusionFieldTheory.Extension.arrowForget`: arrows between two objects, their ends forgotten.
* `FusionFieldTheory.Extension.arrowImage`: the image of an arrow as a 1-morphism over an edge.

## Main results

* `FusionFieldTheory.Extension.nonempty_adjunction_of_arr`: adjoint arrows give adjoint edges.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart CobordismGeneral.Values
open FusionFieldTheory.Dualizable (arr pt objMark)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {Z : Local.Diagram 3}
  (σ : D ⟶ Functor.curry.obj Z) {x y : (D.obj (1 : ℕ)).Obj}

variable (x y) in
/-- Arrows between two objects read in the last two directions over an edge of the first. -/
def arrowForget : (D.obj (1 : ℕ)).homSpace x y ⟶
    (Functor.curry.obj (fixIndex (.mk 1) 2 ⋙ Z)).obj (1 : ℕ) :=
  hoPullbackFunctor.fst _ _ ≫ Functor.whiskerLeft (consIndex (.mk 1) 2).op (σ.app (1 : ℕ))

variable (x y) in
/-- The cells of the space of arrows between two objects in those over an edge. -/
def forgetCells : ((D.obj (1 : ℕ)).homSpace x y).cells 1 ⟶
    diagramCells (fixIndex (.mk 1) 2 ⋙ Z) :=
  HigherCat.Bridge.cellsMap 1 (arrowForget σ x y)

section Image

variable {X : NUpleSimplicialSpace.{0} 2} (hX : IsCompleteNFoldSegal X)
  (φ : X.cells 1 ⟶ diagramCells (fixIndex (.mk 1) 2 ⋙ Z))
  (hZs : IsSymmetricMonoidalComplete (Functor.curry.obj (fixIndex (.mk 1) 2 ⋙ Z)))
  {u v : X.Obj}

/-- A map of cells as a map of marked spaces. -/
def arrowMarkMap :
    MarkMap (Dualizable.isMarked_cells (n := 0) hX)
      (isMarked_pinned (edgeRows hZs) (edgeColumns hZs)) :=
  pinnedMarkMap φ (fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
    (fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b)
    (edgeRows hZs) (edgeColumns hZs)

/-- The image of an arrow as a 1-morphism over an edge. -/
def arrowImage (d : (X.homSpace u v).Obj) :
    (arrowMarkMap hX φ hZs).obj (pt (n := 0) hX u) ⟶
      (arrowMarkMap hX φ hZs).obj (pt (n := 0) hX v) :=
  (arrowMarkMap hX φ hZs).mapHom (arr (n := 0) hX d)

variable {p q : levelPoint (diagramCells (fixIndex (.mk 1) 2 ⋙ Z)) 0}
  {a b : levelPoint (diagramCells (fixIndex (.mk 1) 2 ⋙ Z)) 1}
  {ha : startOf a = p} {ha' : endOf a = q} {hb : startOf b = q} {hb' : endOf b = p}
  (eu : valueObj (edgeRows hZs) (edgeColumns hZs) p ≌
    (arrowMarkMap hX φ hZs).obj (pt (n := 0) hX u))
  (ev : valueObj (edgeRows hZs) (edgeColumns hZs) q ≌
    (arrowMarkMap hX φ hZs).obj (pt (n := 0) hX v))
  {d : (X.homSpace u v).Obj}
  {e : (X.homSpace v u).Obj}

/-- **Adjoint arrows give adjoint edges.** Edges whose 1-morphisms are, along equivalences of
their ends, the images of adjoint arrows are adjoint. -/
theorem nonempty_adjunction_of_arr
    (adj : Bicategory.Adjunction (arr (n := 0) hX d) (arr (n := 0) hX e))
    (ia : valueArr (edgeRows hZs) (edgeColumns hZs) a ha ha' ≅
      eu.hom ≫ arrowImage hX φ hZs d ≫ ev.inv)
    (ib : valueArr (edgeRows hZs) (edgeColumns hZs) b hb hb' ≅
      ev.hom ≫ arrowImage hX φ hZs e ≫ eu.inv) :
    Nonempty (valueArr (edgeRows hZs) (edgeColumns hZs) a ha ha' ⊣
      valueArr (edgeRows hZs) (edgeColumns hZs) b hb hb') :=
  ⟨(({ unit := eu.unit.hom
       counit := eu.counit.hom
       left_triangle := eu.left_triangle_hom
       right_triangle := eu.right_triangle_hom } : Bicategory.Adjunction eu.hom eu.inv).comp
      (((arrowMarkMap hX φ hZs).pseudofunctor.mapAdjunction adj).comp
        (FusionFieldTheory.Dualizable.TCReading.invAdjunction ev))).ofIsoLeft ia.symm |>.ofIsoRight
          ((α_ _ _ _) ≪≫ ib.symm)⟩

end Image

end FusionFieldTheory.Extension
