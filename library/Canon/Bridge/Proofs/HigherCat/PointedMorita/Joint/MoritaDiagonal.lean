import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.Gluing
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.TrailingGlue
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.ChainRealisation
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.CubeTrailing
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.CellsDiagram
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.DiagonalAdjoints
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.DiagonalMirrorMorita

/-!
# Adjoints over the fold of a glued shape

Two copies of a shape glued along a part, with their fold, copy and exchange, give maps of the
Segal diagrams of cells in two directions of the trailing shape.  With reversals on their grounds,
duals of points and left adjoints of edges with duals at their ends, these have adjoints over the
diagonal, hence so do the spaces of composite algebras of the glued shape over those of the shape.

## Main definitions and results

* `HigherCat.Bridge.glueTrailing`, `foldTrailing`, `sndTrailing`, `swapTrailing`
* `HigherCat.Bridge.hasDiagonalAdjoints_glueSndSpace_of_reversal`
-/

universe u

open CategoryTheory Simplicial Opposite
open Canon (MultiSimplex glueFold glueInr glueSwap)
open Canon.SymmetricMonoidalQuasicategory (gridDiagramMap ambientShapeMap trailingShape
  isMoritaFamily_push_ambientShapeMap)

namespace HigherCat.Bridge

open GammaFibred PointedMorita

variable (S : Canon.SymmetricMonoidalQuasicategory.{u}) {ρ : ℕ} {X X' : SSet.{0}}
  (p : X ⟶ nerve (MultiSimplex ρ)ᵒᵖ) (r : X' ⟶ X)
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn 1)) (e : ℕ)

/-- Algebras of a shape with values in those of the trailing shape. -/
noncomputable abbrev trailingAlgebras {Y : SSet.{0}} (q : Y ⟶ nerve (MultiSimplex ρ)ᵒᵖ) :
    Canon.SymmetricMonoidalQuasicategory.{u} :=
  (S.shapeAlgebras q).shapeAlgebras (trailingShape e)

include hgood in
/-- Relative tensor products of these algebras are good. -/
theorem hasGoodEnRelativeTensorProducts_trailingAlgebras {Y : SSet.{0}}
    (q : Y ⟶ nerve (MultiSimplex ρ)ᵒᵖ) (n : ℕ) :
    Canon.HasGoodEnRelativeTensorProducts ((trailingAlgebras S e q).underlyingEn n) :=
  (S.shapeAlgebras q).hasGoodEnRelativeTensorProducts_shapeAlgebras
    (S.hasGoodEnRelativeTensorProducts_shapeAlgebras hgood q 1) _ n

include hgood in
/-- The cells in two directions of these algebras form a Segal diagram. -/
theorem isSegalDiagram_trailing {Y : SSet.{0}} (q : Y ⟶ nerve (MultiSimplex ρ)ᵒᵖ) :
    IsSegalDiagram (moritaCells (trailingAlgebras S e q) 2 1) :=
  isSegalDiagram_moritaCells _ (by omega)
    (hasGoodEnRelativeTensorProducts_trailingAlgebras S hgood e q 2) (by omega) (by omega)

/-- The map of cells of restriction along a map of shapes. -/
noncomputable abbrev glueTrailing {Y Y' : SSet.{0}} (q : Y ⟶ nerve (MultiSimplex ρ)ᵒᵖ)
    (φ : Y' ⟶ Y) :
    moritaCells (trailingAlgebras S e q) 2 1 ⟶ moritaCells (trailingAlgebras S e (φ ≫ q)) 2 1 :=
  gammaCellsMap 1 (Canon.moritaSpaceMap
    (gridDiagramMap ((S.shapeAlgebras q).shapeAlgebras _)
      ((S.shapeAlgebras (φ ≫ q)).shapeAlgebras _)
      (ambientShapeMap (S.shapeRestrict q φ) (trailingShape e)) 2)
    (isMoritaFamily_push_ambientShapeMap _ 2 e (by omega)
      (S.hasGoodEnRelativeTensorProducts_shapeAlgebras hgood _ 1)
      (S.hasGoodEnRelativeTensorProducts_shapeAlgebras hgood _ 1)
      (S.isMoritaFamily_push_shapeRestrict hgood (by omega) φ)))

/-- The cells of the doubling. -/
noncomputable abbrev foldTrailing :
    moritaCells (trailingAlgebras S e p) 2 1 ⟶
      moritaCells (trailingAlgebras S e (glueFold r ≫ p)) 2 1 :=
  glueTrailing S hgood e p (glueFold r)

/-- The cells of the second side. -/
noncomputable abbrev sndTrailing :
    moritaCells (trailingAlgebras S e (glueFold r ≫ p)) 2 1 ⟶
      moritaCells (trailingAlgebras S e p) 2 1 :=
  glueTrailing S hgood e (glueFold r ≫ p) (glueInr r)

/-- The cells of the exchange of the sides. -/
noncomputable abbrev swapTrailing :
    moritaCells (trailingAlgebras S e (glueFold r ≫ p)) 2 1 ⟶
      moritaCells (trailingAlgebras S e (glueFold r ≫ p)) 2 1 :=
  glueTrailing S hgood e (glueFold r ≫ p) (glueSwap r)

/-- The second side of the doubling is the identity on cells. -/
theorem foldTrailing_comp_sndTrailing :
    foldTrailing S p r hgood e ≫ sndTrailing S p r hgood e = 𝟙 _ :=
  gammaCellsMap_trailing_comp_eq_id (k := 2) (r := e) (j := 1) (by omega) (by omega)
    (S.hasGoodEnRelativeTensorProducts_shapeAlgebras hgood (glueFold r ≫ p) 1)
    (S.hasGoodEnRelativeTensorProducts_shapeAlgebras hgood p 1)
    (S.shapeRestrict (glueFold r ≫ p) (glueInr r)) (S.shapeRestrict p (glueFold r))
    (S.isMoritaFamily_push_shapeRestrict hgood (by omega) (glueInr r))
    (S.isMoritaFamily_push_shapeRestrict hgood (by omega) (glueFold r))
    (NatTrans.ext (funext fun j => NatTrans.ext (funext fun a => NatTrans.ext (funext fun b =>
      NatTrans.congr_app (S.glueFoldMap_glueSnd (2 + e) r p hgood (by omega)) _))))

/-- Exchanging twice is the identity on cells. -/
theorem swapTrailing_comp_swapTrailing :
    swapTrailing S p r hgood e ≫ swapTrailing S p r hgood e = 𝟙 _ :=
  gammaCellsMap_trailing_comp_eq_id (k := 2) (r := e) (j := 1) (by omega) (by omega)
    (S.hasGoodEnRelativeTensorProducts_shapeAlgebras hgood (glueFold r ≫ p) 1)
    (S.hasGoodEnRelativeTensorProducts_shapeAlgebras hgood (glueFold r ≫ p) 1)
    (S.shapeRestrict (glueFold r ≫ p) (glueSwap r)) (S.shapeRestrict (glueFold r ≫ p) (glueSwap r))
    (S.isMoritaFamily_push_shapeRestrict hgood (by omega) (glueSwap r))
    (S.isMoritaFamily_push_shapeRestrict hgood (by omega) (glueSwap r))
    (NatTrans.ext (funext fun j => NatTrans.ext (funext fun a => NatTrans.ext (funext fun b =>
      NatTrans.congr_app (S.glueSwapMap_glueSwapMap (2 + e) r p hgood (by omega)) _))))

/-- Adjoints over the fold of the glued shape from reversals on the grounds of its cells. -/
theorem hasDiagonalAdjoints_glueSndSpace_of_reversal
    {R : (gammaGround (isSegalDiagram_trailing S hgood e (glueFold r ≫ p))).Reversal}
    {R' : (gammaGround (isSegalDiagram_trailing S hgood e p)).Reversal}
    (hRφ : R.IsMap R' (gammaGroundMap _ _ (sndTrailing S p r hgood e)))
    (hRδ : R'.IsMap R (gammaGroundMap _ _ (foldTrailing S p r hgood e)))
    (hRτ : R.IsMap R (gammaGroundMap _ _ (swapTrailing S p r hgood e)))
    (hP : ∀ z, R.IsPoint (groundFamily (isSegalDiagram_trailing S hgood e (glueFold r ≫ p))
      (n := 1) z))
    (hdata : ∀ O, R.IsPoint O → ∃ L : (gammaGround
      (isSegalDiagram_trailing S hgood e (glueFold r ≫ p))).Duals O,
        L.σB = R.σ.ob O ∧ L.duals.e = R.cap O)
    (hF : (gammaGround
      (isSegalDiagram_trailing S hgood e (glueFold r ≫ p))).HasLeftAdjointChains) :
    HasDiagonalAdjoints (cellsMap 1 (glueSndSpace S (2 + e) p hgood (by omega) r))
      (cellsMap 1 (foldSection S (2 + e) p hgood (by omega) r)) := by
  refine hasDiagonalAdjoints_glueSndSpace_of_trailing S p r hgood e ?_
  refine hasDiagonalAdjoints_moritaCells_of_hasLeftAdjointsOverDiagonal (n := 2) (j := 1)
    (by omega) _ _ _ _ (1 : ℕ) ?_
  exact hasLeftAdjointsOverDiagonal_of_reversal _ _ (hasDescent _)
    (foldTrailing_comp_sndTrailing S p r hgood e) (swapTrailing_comp_swapTrailing S p r hgood e)
    hRφ hRδ hRτ hP hdata hF

end HigherCat.Bridge
