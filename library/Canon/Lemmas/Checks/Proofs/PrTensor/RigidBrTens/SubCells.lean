import Canon.Lemmas.Checks.Proofs.PrTensor.RigidBrTens.GridMaps
import Canon.Lemmas.Checks.Proofs.PrTensor.RigidBrTens.TriangleSquares
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.DataComposites
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.StrictMapComposites

/-!
# The cells of a subdiagram of strings of grids

The inclusion of a subdiagram of strings of grids carries the cells of a sub-4-category of `BrTens`
in the replaced grids of the subdiagram to the cells of `BrTens` in those of the diagram.

## Main definitions and results

* `DiagramProperty.subι`: the inclusion.
* `CellLabels4.liesOver_restrict`, `CellLabels4.Composites.liesOver_restrict`: it carries cells to
  cells and the triangles of composites to each other.
-/

universe u w

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel

open GridDiagram Canon
open PrTensor (topObj topOne topTwo topThree)

/-- The inclusion of a subdiagram. -/
def DiagramProperty.subι {J : Type*} [Category J] {F : J ⥤ Cat.{w, w}} (P : DiagramProperty F) :
    P.sub ⟶ F where
  app j := (P.holds j).ι.toCatHom
  naturality _ _ _ := rfl

namespace CellLabels4

variable {k : Type u} [Field k] {G : GridDiagram.{u + 1}} {S : PrTensor.SubBrTens k}
  {P : DiagramProperty G} {L : CellLabels4 (⊤ : PrTensor.SubBrTens k) G}

/-- The cells of the sub-4-category lie over those of `BrTens`. -/
theorem liesOver_restrict (hS : L.IsCutBy S P) :
    ((L.restrict hS).cells.map (constantPointMap P.sub)).LiesOver
      (L.cells.map G.constantPointMap)
      ((Functor.curry.map (replacedGridsMap P.subι)).app (Canon.SegalGamma.mk 1)) where
  obj A := replacedGridsMap_constantPointMap P.subι (k := MultiSimplex.zero 4)
    ((L.restrict hS).objCell A) (L.objCell (topObj A)) (coreNerve_map_objChain _ _ _)
  one C := replacedGridsMap_constantPointMap P.subι
    (k := (MultiSimplex.cons 3).obj (⦋1⦌, MultiSimplex.zero 3)) ((L.restrict hS).oneCell C).1
      (L.oneCell (topOne C)).1 (coreNerve_map_objChain _ _ _)
  two M := replacedGridsMap_constantPointMap P.subι
    (k := (MultiSimplex.cons 3).obj (⦋1⦌, (MultiSimplex.cons 2).obj (⦋1⦌, MultiSimplex.zero 2)))
      ((L.restrict hS).twoCell M).1.1 (L.twoCell (topTwo M)).1.1 (coreNerve_map_objChain _ _ _)
  three f := replacedGridsMap_constantPointMap P.subι
    (k := (MultiSimplex.cons 3).obj (⦋1⦌, (MultiSimplex.cons 2).obj (⦋1⦌,
      (MultiSimplex.cons 1).obj (⦋1⦌, MultiSimplex.zero 1)))) ((L.restrict hS).threeCell f).1.1.1
        (L.threeCell (topThree f)).1.1.1 (coreNerve_map_objChain _ _ _)
  four {_ _ _ _ _ _ f f'} η := replacedGridsMap_constantPointMap P.subι
    (k := (MultiSimplex.cons 3).obj (⦋1⦌, (MultiSimplex.cons 2).obj (⦋1⦌,
      (MultiSimplex.cons 1).obj (⦋1⦌, (MultiSimplex.cons 0).obj (⦋1⦌, MultiSimplex.zero 0)))))
        ((L.restrict hS).fourCell η).1.1.1.1
          (L.fourCell (F := topThree f) (F' := topThree f') η).1.1.1.1
            (coreNerve_map_arrowChain _ _ rfl _)

/-- The triangles of composites in the sub-4-category lie over those of `BrTens`. -/
theorem Composites.liesOver_restrict (C : L.Composites) (hS : L.IsCutBy S P) (hP : P.IsGridLocal) :
    ((C.restrict hS hP).cells.map (constantPointMap P.sub)).LiesOver
      (C.cells.map G.constantPointMap)
      ((Functor.curry.map (replacedGridsMap P.subι)).app (Canon.SegalGamma.mk 1)) :=
  fun {_ _ _ D D' D''} c ↦ replacedGridsMap_constantPointMap P.subι
    (k := (MultiSimplex.cons 3).obj (⦋2⦌, MultiSimplex.zero 3))
      ((C.restrict hS hP).oneCompCell c)
      (C.oneCompCell (C := topOne D) (D := topOne D') (E := topOne D'') c)
      (coreNerve_map_objChain _ _ _)

end CellLabels4

end BraidedDualizability.BrTensModel
