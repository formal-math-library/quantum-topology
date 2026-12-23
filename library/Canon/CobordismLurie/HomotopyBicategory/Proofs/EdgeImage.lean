import Canon.CobordismLurie.HomotopyBicategory
import Canon.CobordismLurie.HomotopyBicategory.Proofs.CellsHypotheses
import Canon.CobordismLurie.HomotopyBicategory.Proofs.FibreSimplices

/-!
# The simplices of the cells under the simplices over objects

An object of the space of simplices over given objects, sent to the pinned space of the cells and
then to the cells, is the relabelled simplex under it. For two objects this is the 1-morphism under
an arrow.

## Main results

* `CobordismLurie.HomotopyBicategory.mapPoint_pinnedι_simplexToPinned`
* `CobordismLurie.HomotopyBicategory.edge_eq_arrowPoint`,
  `mapPoint_pinnedι_simplexToPinned_edge`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherCat.Bridge

namespace CobordismLurie.HomotopyBicategory

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 2))

/-- The simplex of the cells under the image of a simplex over objects is the relabelled
simplex. -/
theorem mapPoint_pinnedι_simplexToPinned {N : ℕ} (v : Fin (N + 1) → X.Obj)
    (w : NUpleSimplicialSpace.Obj (simplexSpace X v)) :
    mapPoint (pinnedι (X.cells 1))
        (((simplexToPinned X v).app (op ⦋0⦌)).app (op ⦋0⦌)
          (NUpleSimplicialSpace.objZero (simplexSpace X v) w)) =
      (cellsPointIso X ⦋N⦌).inv.app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) w) := by
  let r := toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))
  refine (congrArg (fun t : NUpleSimplicialSpace.zeroSlice (simplexSpace X v) ⟶
      (X.cells 1).obj (op ⦋N⦌) => (t.app (op ⦋0⦌)).app (op ⦋0⦌)
        (NUpleSimplicialSpace.objZero (simplexSpace X v) w))
    (simplexToPinned_comp_pinnedι X v)).trans ?_
  refine (congrArg ((((cellsRowsIso X).inv.app (op ⦋N⦌)).app (op ⦋0⦌)).app (op ⦋0⦌))
    (show _ = ((X.curry.obj (op ⦋N⦌)).map r.op).app (op ⦋0⦌)
        ((hoPullback.fst _ _).app (op ⦋0⦌) w) from
      congrArg (fun t : hoPullback ((vertexTuple X N).app (op (zeroIndex (n + 1))))
          ((objTuple X v).app (op (zeroIndex (n + 1)))) ⟶
          (X.curry.obj (op ⦋N⦌)).obj (op ((consFunctor n).obj (⦋0⦌, zeroIndex n))) =>
        t.app (op ⦋0⦌) w) (hoPullback.map_fst _ _ _ ((vertexTuple X N).naturality r.op).symm
          ((objTuple X v).naturality r.op).symm))).trans ?_
  have e : (X.curry.obj (op ⦋N⦌)).map r.op ≫ ((cellsRowsIso X).inv.app (op ⦋N⦌)).app (op ⦋0⦌) =
      (cellsPointIso X ⦋N⦌).inv := by
    refine (X.map_comp _ _).symm.trans (congrArg X.map (Quiver.Hom.unop_inj (funext fun i => ?_)))
    induction i using Fin.cases with
    | zero => rfl
    | succ j =>
      induction j using Fin.cases with
      | zero => exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
      | succ k => exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
  exact congrArg (fun t => t.app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) w)) e

/-- The component of an equality of multi-indices at a place. -/
theorem eqToHom_index_apply {m : ℕ} {K L : Fin m → SimplexCategory} (e : K = L) (i : Fin m) :
    (eqToHom e : K ⟶ L) i = eqToHom (congrFun e i) := by
  subst e
  rfl

variable {X} {hX : IsNFoldSegal X} {a b : HomotopyBicategory X hX}

/-- The underlying 1-morphism of a 1-morphism of the homotopy 2-category is the 1-morphism of
the cells under its arrow. -/
theorem edge_eq_arrowPoint (f : Hom a b) : edge f = arrowPoint (Hom.arrow f) := by
  refine congrArg (fun t : (cellIndexFunctor 1 (n + 2)).obj (⦋1⦌, ⦋0⦌) ⟶
      (consFunctor (n + 1)).obj (⦋1⦌, zeroIndex (n + 1)) =>
    (X.map t.op).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) (Hom.arrow f))) ?_
  funext i
  rw [eqToHom_index_apply]
  induction i using Fin.cases with
  | zero => rfl
  | succ j =>
    induction j using Fin.cases with
    | zero => rfl
    | succ k => exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _

/-- The underlying 1-morphism of a 1-morphism of the homotopy 2-category lies under its image in
the pinned space of the cells. -/
theorem mapPoint_pinnedι_simplexToPinned_edge (f : Hom a b) :
    mapPoint (pinnedι (X.cells 1))
        (((simplexToPinned X ![a.obj, b.obj]).app (op ⦋0⦌)).app (op ⦋0⦌)
          (NUpleSimplicialSpace.objZero (simplexSpace X ![a.obj, b.obj]) (Hom.arrow f))) =
      edge f :=
  (mapPoint_pinnedι_simplexToPinned X ![a.obj, b.obj] _).trans (edge_eq_arrowPoint f).symm

end CobordismLurie.HomotopyBicategory
