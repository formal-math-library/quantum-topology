import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.CellsLink
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.DiagonalInvariance

/-!
# Adjoints over a diagonal from the trailing shape

For a map of ambient diagrams and a map back, such as restrictions along maps of shapes, adjoints
over the diagonal for the cells in `k` directions of the algebras of the trailing shape give them
for the cells in `k + r` directions.

## Main results

* `HigherCat.Bridge.hasDiagonalAdjoints_of_trailing`
-/

universe u

open CategoryTheory Simplicial Opposite
open Canon (MultiSimplex)
open Canon.SymmetricMonoidalQuasicategory (gridDiagramMap ambientShapeMap trailingShape
  isMoritaFamily_push_ambientShapeMap)

namespace HigherCat.Bridge

variable {S S' : Canon.SymmetricMonoidalQuasicategory.{u}} {j k r : ℕ} (hk : 1 ≤ k)
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn 1))
  (hgood' : Canon.HasGoodEnRelativeTensorProducts (S'.underlyingEn 1))
  (β : S.diagram ⟶ S'.diagram) (γ : S'.diagram ⟶ S.diagram)
  (hβ : ∀ ⦃p : Canon.SegalGamma⦄ ⦃v : MultiSimplex (k + r + 1)⦄ ⦃q : SimplexCategory⦄
    (s : Canon.NerveSection (Canon.moritaProjection v q) ((S.gridDiagram (k + r)).obj p)),
      Canon.IsMoritaFamily (S.gridDiagram (k + r)) s →
        Canon.IsMoritaFamily (S'.gridDiagram (k + r))
          (s.push ((gridDiagramMap S S' β (k + r)).app p)))
  (hγ : ∀ ⦃p : Canon.SegalGamma⦄ ⦃v : MultiSimplex (k + r + 1)⦄ ⦃q : SimplexCategory⦄
    (s : Canon.NerveSection (Canon.moritaProjection v q) ((S'.gridDiagram (k + r)).obj p)),
      Canon.IsMoritaFamily (S'.gridDiagram (k + r)) s →
        Canon.IsMoritaFamily (S.gridDiagram (k + r))
          (s.push ((gridDiagramMap S' S γ (k + r)).app p)))

include hgood hgood' in
/-- Adjoints over the diagonal in `k` directions of the algebras of the trailing shape give them
in `k + r` directions. -/
theorem hasDiagonalAdjoints_of_trailing (hj₀ : 0 < j) (hj : j < k) (p : SegalGamma)
    (H : HasDiagonalAdjoints
      ((gammaCellsMap j (Canon.moritaSpaceMap
        (gridDiagramMap (S.shapeAlgebras _) (S'.shapeAlgebras _)
          (ambientShapeMap β (trailingShape r)) k)
        (isMoritaFamily_push_ambientShapeMap β k r hk hgood hgood' hβ))).app p)
      ((gammaCellsMap j (Canon.moritaSpaceMap
        (gridDiagramMap (S'.shapeAlgebras _) (S.shapeAlgebras _)
          (ambientShapeMap γ (trailingShape r)) k)
        (isMoritaFamily_push_ambientShapeMap γ k r hk hgood' hgood hγ))).app p)) :
    HasDiagonalAdjoints
      ((gammaCellsMap j (Canon.moritaSpaceMap (gridDiagramMap S S' β (k + r)) hβ)).app p)
      ((gammaCellsMap j (Canon.moritaSpaceMap (gridDiagramMap S' S γ (k + r)) hγ)).app p) := by
  have hT := isNUpleSegal_moritaGamma (S.shapeAlgebras (trailingShape r)) hk
    (S.hasGoodEnRelativeTensorProducts_shapeAlgebras hgood _ k) p
  have hcol := fun b => hT.isSegalSpace_cells_column hj₀ (by omega : j < k + 1) b
  have hrow := fun a => hT.isSegalSpace_cells_row (by omega : j < k + 1) a
  have hP := isPinned_pinned hrow hcol
  have hb := congrArg (fun t => NatTrans.app t p)
    (trailingCellsIso_naturality k r hk hgood hj β hgood' hβ)
  have hc := congrArg (fun t => NatTrans.app t p)
    (trailingCellsIso_naturality k r hk hgood' hj γ hgood hγ)
  exact HasDiagonalAdjoints.of_iso ((trailingCellsIso k S r hk hgood hj).app p).symm
    ((trailingCellsIso k S' r hk hgood' hj).app p).symm
    ((CommSq.mk hb).vert_inv (g := (trailingCellsIso k S r hk hgood hj).app p)
      (h := (trailingCellsIso k S' r hk hgood' hj).app p)).w
    ((CommSq.mk hc).vert_inv (g := (trailingCellsIso k S' r hk hgood' hj).app p)
      (h := (trailingCellsIso k S r hk hgood hj).app p)).w hP H

end HigherCat.Bridge
