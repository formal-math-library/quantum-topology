import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.CellsLink

/-!
# Identities between maps of cells of the trailing shape

Two maps of ambient diagrams whose maps of cells in `k + r` directions compose to the identity,
such as restrictions along the fold and a copy of a glued shape, do so on the cells in `k`
directions of the algebras of the trailing shape.

## Main results

* `HigherCat.Bridge.gammaCellsMap_trailing_comp_eq_id`
-/

universe u

open CategoryTheory Simplicial
open Canon (MultiSimplex)
open Canon.SymmetricMonoidalQuasicategory (gridDiagramMap ambientShapeMap trailingShape
  isMoritaFamily_push_ambientShapeMap)

namespace HigherCat.Bridge

variable {S S' : Canon.SymmetricMonoidalQuasicategory.{u}} {j k r : ℕ} (hk : 1 ≤ k) (hj : j < k)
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

include hj hgood hgood' in
/-- Maps of cells composing to the identity in `k + r` directions do so on the trailing shape. -/
theorem gammaCellsMap_trailing_comp_eq_id
    (h : gammaCellsMap j (Canon.moritaSpaceMap (gridDiagramMap S' S γ (k + r)) hγ) ≫
      gammaCellsMap j (Canon.moritaSpaceMap (gridDiagramMap S S' β (k + r)) hβ) = 𝟙 _) :
    gammaCellsMap j (Canon.moritaSpaceMap
        (gridDiagramMap (S'.shapeAlgebras _) (S.shapeAlgebras _)
          (ambientShapeMap γ (trailingShape r)) k)
        (isMoritaFamily_push_ambientShapeMap γ k r hk hgood' hgood hγ)) ≫
      gammaCellsMap j (Canon.moritaSpaceMap
        (gridDiagramMap (S.shapeAlgebras _) (S'.shapeAlgebras _)
          (ambientShapeMap β (trailingShape r)) k)
        (isMoritaFamily_push_ambientShapeMap β k r hk hgood hgood' hβ)) =
      𝟙 (moritaCells (S'.shapeAlgebras (trailingShape r)) k j) := by
  refine (cancel_mono (trailingCellsIso k S' r hk hgood' hj).hom).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (trailingCellsIso_naturality k r hk hgood hj β hgood' hβ)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (trailingCellsIso_naturality k r hk hgood' hj γ hgood hγ)).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
  exact (Category.comp_id _).trans (Category.id_comp _).symm

end HigherCat.Bridge
