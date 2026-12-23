/-
Rows of truncated modules carried along maps of spaces.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CornerProduct
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.MovedAction

/-!
# Images of rows

A map of spaces carries the row of cells to the row of their images: both are the values of the
cells, with constant paths.

## Main results

* `HigherFusion.IsOver.comp_map`, `HigherFusion.IsRow.comp_map_arrow`,
  `HigherFusion.IsRow.comp_map_witness`.
-/

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open HigherFusion.SplitColimits (imageCell homSpaceMap_app_arrowAt compSpaceMap_witnessAt
  witnessAt_congr)
open Canon (MultiSimplex)

noncomputable section

namespace HigherFusion

variable {X Y : NUpleSimplicialSpace.{0} 3} {S : (MultiSimplex 2)ᵒᵖ ⥤ Type}
  {μ : S ⋙ discrete ⟶ (truncation 2 1).obj X} (F : X ⟶ Y)

/-- A map carries the objects of a cell to those of its image. -/
theorem IsOver.comp_map {a b : ℕ} {o : Fin (a + 1) → X.Obj} {o' : Fin (a + 1) → Y.Obj}
    {w : S.obj (op (biIndex a b))} (hw : IsOver μ o w) (ho : ∀ v, objMap F (o v) = o' v) :
    IsOver (μ ≫ (truncation 2 1).map F) o' w := fun v => by
  rw [← ho v]
  refine Eq.trans ?_ (congrArg ((((truncation 2 1).map F).app (op (biIndex 0 b))).app (op ⦋0⦌))
    (hw v))
  refine (congrArg ((nestedMap Y 0 b).app (op ⦋0⦌)) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (F.naturality _) (op ⦋0⦌)) (o v)).symm).trans ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (F.naturality _) (op ⦋0⦌)) _).symm

/-- A map carries an object, at the index of arrows, to its image. -/
theorem app_objZero {Z Z' : NUpleSimplicialSpace.{0} 2} (f : Z ⟶ Z') (A : Z.Obj) :
    (f.app (op (arrowIndex 0))).app (op ⦋0⦌) (Z.objZero A) = Z'.objZero (objMap f A) :=
  SplitColimits.zeroSliceMap_objZero f A

/-- The value at a cell over three objects has constant paths. -/
theorem valueAt_compsSpan {x y z : X.Obj} {b : ℕ} (w : S.obj (op (biIndex 2 b)))
    (hw : IsOver μ ![x, y, z] w)
    (h : ∀ j, cellEnd X j (K := op (arrowIndex b)) (cubeValue μ w) =
      objVertex X (![x, y, z] j) (op (arrowIndex b))) :
    (compsSpan x y z).valueAt μ w hw = witnessAt (cubeValue μ w) h :=
  congrArg SSet.yonedaEquiv (hoPullback.lift_congr _ (SSet.yonedaEquiv.injective
    ((SSet.yonedaEquiv_const _).trans (Equiv.apply_symm_apply _ _).symm)) rfl)

variable {ν : S ⋙ discrete ⟶ (truncation 2 1).obj Y}

/-- **A map that carries the value at a cell to that of another carries the arrow over it.** -/
theorem IsRow.image_arrow {x y : X.Obj} {x' y' : Y.Obj} (hx : objMap F x = x')
    (hy : objMap F y = y') {u : S.obj (op (biIndex 1 0))} {A : (X.homSpace x y).Obj}
    (hA : IsRow μ (arrowsSpan x y) u A) (hu : IsOver ν ![x', y'] u)
    (e : cubeValue ν u = (F.app (op (cubeIndex 1 0 (zeroIndex 1)))).app (op ⦋0⦌) (cubeValue μ u)) :
    IsRow ν (arrowsSpan x' y') u (objMap (homSpaceMapOfEq F hx hy) A) := by
  subst hx hy
  rw [homSpaceMapOfEq_rfl]
  refine isRow_of_objZero_eq hu ?_
  have h := cellEnd_cubeValue μ (arrowsSpan x y) u hA.1
  have h' := cellEnd_cubeValue ν (arrowsSpan (objMap F x) (objMap F y)) u hu
  refine Eq.trans ?_ (valueAt_arrowsSpan ν u hu h').symm
  refine (app_objZero (homSpaceMap F x y) A).symm.trans ?_
  refine (congrArg (((homSpaceMap F x y).app _).app (op ⦋0⦌))
    ((hA.objZero_eq hA.1).trans (valueAt_arrowsSpan μ u hA.1 h))).trans ?_
  exact (homSpaceMap_app_arrowAt F _ h fun j =>
    (congrArg (cellEnd Y j) e.symm).trans (h' j)).trans (arrowAt_congr e.symm _ _)

/-- **The image of an arrow that is a row is a row.** -/
theorem IsRow.comp_map_arrow {x y : X.Obj} {u : S.obj (op (biIndex 1 0))}
    {A : (X.homSpace x y).Obj} (hA : IsRow μ (arrowsSpan x y) u A) :
    IsRow (μ ≫ (truncation 2 1).map F) (arrowsSpan (objMap F x) (objMap F y)) u
      (objMap (homSpaceMap F x y) A) :=
  homSpaceMapOfEq_rfl F x y ▸ hA.image_arrow F rfl rfl
    (hA.1.comp_map F fun v => by fin_cases v <;> rfl) (CornerCells.cubeValue_comp_map F u)

/-- **A map that carries the value at a cell to that of another carries the witness over it.** -/
theorem IsRow.image_witness {x y z : X.Obj} {u : S.obj (op (biIndex 2 0))}
    {p : (X.compSpace x y z).Obj} (hp : IsRow μ (compsSpan x y z) u p)
    (hu : IsOver ν ![objMap F x, objMap F y, objMap F z] u)
    (e : cubeValue ν u = (F.app (op (cubeIndex 2 0 (zeroIndex 1)))).app (op ⦋0⦌) (cubeValue μ u)) :
    IsRow ν (compsSpan (objMap F x) (objMap F y) (objMap F z)) u
      (objMap (compSpaceMap F x y z) p) := by
  refine isRow_of_objZero_eq hu ?_
  have h := cellEnd_cubeValue μ (compsSpan x y z) u hp.1
  have h' := cellEnd_cubeValue ν (compsSpan (objMap F x) (objMap F y) (objMap F z)) u hu
  refine Eq.trans ?_ (valueAt_compsSpan u hu h').symm
  refine (app_objZero (compSpaceMap F x y z) p).symm.trans ?_
  refine (congrArg (((compSpaceMap F x y z).app _).app (op ⦋0⦌))
    ((hp.objZero_eq hp.1).trans (valueAt_compsSpan u hp.1 h))).trans ?_
  exact (compSpaceMap_witnessAt F _ h fun j =>
    (congrArg (cellEnd Y j) e.symm).trans (h' j)).trans (witnessAt_congr e.symm _ _)

/-- **The image of a witness that is a row is a row.** -/
theorem IsRow.comp_map_witness {x y z : X.Obj} {u : S.obj (op (biIndex 2 0))}
    {p : (X.compSpace x y z).Obj} (hp : IsRow μ (compsSpan x y z) u p) :
    IsRow (μ ≫ (truncation 2 1).map F) (compsSpan (objMap F x) (objMap F y) (objMap F z)) u
      (objMap (compSpaceMap F x y z) p) :=
  hp.image_witness F (hp.1.comp_map F fun v => by fin_cases v <;> rfl)
    (CornerCells.cubeValue_comp_map F u)

end HigherFusion

end
