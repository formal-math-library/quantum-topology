import Canon.Bridge.Proofs.HigherCat.SegalSpace
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.GridPower
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Postcomp

/-!
# The lines of the powers by grids

At a fixed label and a fixed cell of the first two directions, the powers by grids, as the grid
varies, are spaces of maps out of a fixed diagram read at the indices `(0, s, r)`: exchanging the
representable of the grid with the corepresented diagram of the cell.  So the lines of the grids
are complete Segal spaces.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.gridCellsIso`: the cells over the grids as spaces of maps.
* `FusionFieldTheory.CosliceTwo.isCompleteSegalSpace_gridLine`: the lines of the grids.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HigherCat
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

attribute [local instance] Functor.functorCategoryMonoidalClosed

/-- The diagram corepresented by a label and a cell of the first two directions. -/
abbrev cellCorep (m : ℕ) (x : Fin 2 → SimplexCategory) : Canon.GammaSpace.{0} 3 :=
  mapSpace.corep
    ((Bridge.toCanonGamma.obj (m : SegalGamma), op ((appendZeroFunctor 2 1).obj x)) :
      Canon.SegalGamma × (Fin 3 → SimplexCategory)ᵒᵖ)

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ) (x : Fin 2 → SimplexCategory)

/-- The cells of one label and one index over the grids are spaces of maps out of the diagram
they corepresent, read at the indices of the grids. -/
def gridCellsIso :
    gridIndex.op ⋙ Canon.GammaSpace.homSpaces (cellCorep m x) Z ≅
      gridPower Z ⋙ (evaluation _ _).obj (m : SegalGamma) ⋙ (evaluation _ _).obj (op x) :=
  NatIso.ofComponents
    (fun q ↦ mapSpace.isoOfIso (β_ (cellCorep m x) (gridShape.obj q.unop)) Z ≪≫
      (mapSpace.diagramExpIso (gridShape.obj q.unop) (cellCorep m x) Z).symm ≪≫
        mapSpace.evalCorep _ (Canon.diagramExp (gridShape.obj q.unop) Z))
    fun {q q'} u ↦ by
      change mapSpace.precomp (cellCorep m x ◁ gridShape.map u.unop) Z ≫
          mapSpace.precomp (β_ (cellCorep m x) (gridShape.obj q'.unop)).inv Z ≫ _ ≫ _ =
        (mapSpace.precomp (β_ (cellCorep m x) (gridShape.obj q.unop)).inv Z ≫ _ ≫ _) ≫
          ((pre (gridShape.map u.unop)).app Z).app _
      refine ((reassoc_of% (mapSpace.precomp_comp _ _ Z).symm) _).trans ?_
      rw [← BraidedCategory.braiding_inv_naturality_left, mapSpace.precomp_comp]
      simp only [Category.assoc, Iso.symm_hom]
      refine congrArg (_ ≫ ·) ?_
      refine (Iso.eq_inv_comp _).2 ?_
      refine ((reassoc_of% (mapSpace.diagramExpIso_postcomp (gridShape.map u.unop)
        (cellCorep m x) Z).symm) _).trans ?_
      rw [Iso.hom_inv_id_assoc]
      rfl

/-- The direction of the grid index along an entry of the pair. -/
abbrev gridDirection : Fin 2 → Fin 3 :=
  ![2, 1]

/-- The lines of the grids are lines of the indices `(0, s, r)`. -/
def sliceGridIndexIso (i : Fin 2) (k : Fin 2 → SimplexCategory) :
    sliceFunctor i k ⋙ gridIndex ≅ sliceFunctor (gridDirection i) (gridIndex.obj k) :=
  eqToIso (Functor.pi_ext _ _ fun j ↦ by fin_cases i <;> fin_cases j <;> rfl)

variable {Z}

/-- **The lines of the grids are complete Segal spaces.** -/
theorem isCompleteSegalSpace_gridLine (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z) (i : Fin 2) (k : Fin 2 → SimplexCategory) :
    IsCompleteSegalSpace ((sliceFunctor i k).op ⋙ gridPower Z ⋙
      (evaluation _ _).obj (m : SegalGamma) ⋙ (evaluation _ _).obj (op x)) :=
  (Bridge.isCompleteSegalSpace_of_canon
    (Canon.GammaSpace.isCompleteSegalSpace_direction_homSpaces hZ hZ' (cellCorep m x)
      (gridDirection i) (gridIndex.obj k))).of_iso
    (Functor.isoWhiskerRight (NatIso.op (sliceGridIndexIso i k))
        (Canon.GammaSpace.homSpaces (cellCorep m x) Z) ≪≫
      Functor.isoWhiskerLeft (sliceFunctor i k).op (gridCellsIso Z m x))

end FusionFieldTheory.CosliceTwo
