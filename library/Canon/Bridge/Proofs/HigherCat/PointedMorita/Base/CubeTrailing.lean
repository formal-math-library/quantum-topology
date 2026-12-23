import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.CellsLinkAdjoints
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.CubeGlue

/-!
# Adjoints over the fold from the trailing shape

For a monomorphism of shapes, adjoints over the restriction along the fold for the cells in two
directions of the algebras of the trailing shape give them for the spaces of composite algebras
in `2 + r` directions.

## Main results

* `HigherCat.Bridge.hasDiagonalAdjoints_glueSndSpace_of_trailing`
-/

universe u

open CategoryTheory Simplicial Opposite
open Canon (MultiSimplex glueFold glueInr)
open Canon.SymmetricMonoidalQuasicategory (gridDiagramMap ambientShapeMap trailingShape
  isMoritaFamily_push_ambientShapeMap)

namespace HigherCat.Bridge

variable (S : Canon.SymmetricMonoidalQuasicategory.{u}) {ρ : ℕ} {X X' : SSet.{0}}
  (p : X ⟶ nerve (MultiSimplex ρ)ᵒᵖ) (r : X' ⟶ X)
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn 1))

/-- Adjoints over a diagonal for the cells of maps of `Γ`-spaces at `⟨1⟩` are ones for the maps of
their values. -/
theorem hasDiagonalAdjoints_cellsMap_valueMap {j N : ℕ} {A B : Canon.GammaSpace.{u} N}
    {g : A ⟶ B} {h : B ⟶ A}
    (H : HasDiagonalAdjoints ((gammaCellsMap j g).app (1 : ℕ)) ((gammaCellsMap j h).app (1 : ℕ))) :
    HasDiagonalAdjoints (cellsMap j (valueMap g)) (cellsMap j (valueMap h)) :=
  H

/-- Adjoints over the fold in two directions of the algebras of the trailing shape give them in
`2 + e` directions. -/
theorem hasDiagonalAdjoints_glueSndSpace_of_trailing (e : ℕ)
    (H : HasDiagonalAdjoints
      ((gammaCellsMap 1 (Canon.moritaSpaceMap
        (gridDiagramMap ((S.shapeAlgebras (glueFold r ≫ p)).shapeAlgebras _)
          ((S.shapeAlgebras p).shapeAlgebras _)
          (ambientShapeMap (S.shapeRestrict (glueFold r ≫ p) (glueInr r)) (trailingShape e)) 2)
        (isMoritaFamily_push_ambientShapeMap _ 2 e (by omega)
          (S.hasGoodEnRelativeTensorProducts_shapeAlgebras hgood _ 1)
          (S.hasGoodEnRelativeTensorProducts_shapeAlgebras hgood _ 1)
          (S.isMoritaFamily_push_shapeRestrict hgood (by omega) (glueInr r))))).app (1 : ℕ))
      ((gammaCellsMap 1 (Canon.moritaSpaceMap
        (gridDiagramMap ((S.shapeAlgebras p).shapeAlgebras _)
          ((S.shapeAlgebras (glueFold r ≫ p)).shapeAlgebras _)
          (ambientShapeMap (S.shapeRestrict p (glueFold r)) (trailingShape e)) 2)
        (isMoritaFamily_push_ambientShapeMap _ 2 e (by omega)
          (S.hasGoodEnRelativeTensorProducts_shapeAlgebras hgood _ 1)
          (S.hasGoodEnRelativeTensorProducts_shapeAlgebras hgood _ 1)
          (S.isMoritaFamily_push_shapeRestrict hgood (by omega) (glueFold r))))).app (1 : ℕ))) :
    HasDiagonalAdjoints
      (cellsMap 1 (glueSndSpace S (2 + e) p hgood (by omega) r))
      (cellsMap 1 (foldSection S (2 + e) p hgood (by omega) r)) := by
  have key := hasDiagonalAdjoints_of_trailing (k := 2) (r := e) (j := 1) (by omega)
    ((S.hasGoodEnRelativeTensorProducts_shapeAlgebras hgood (glueFold r ≫ p) 1))
    ((S.hasGoodEnRelativeTensorProducts_shapeAlgebras hgood p 1))
    (S.shapeRestrict (glueFold r ≫ p) (glueInr r)) (S.shapeRestrict p (glueFold r))
    (S.isMoritaFamily_push_shapeRestrict hgood (by omega) (glueInr r))
    (S.isMoritaFamily_push_shapeRestrict hgood (by omega) (glueFold r)) (by omega) (by omega)
    (1 : ℕ) H
  exact hasDiagonalAdjoints_cellsMap_valueMap key

end HigherCat.Bridge
