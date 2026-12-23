import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.GroundSigma
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.PointDuals
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.PointPairs
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.LeftAdjointChains
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.MoritaDiagonal
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.PointReversal

/-!
# Adjoints over the folds of glued shapes

The caps and cups of the points of cells give reversals of the grounds of trailing algebras,
kept by restrictions along maps of shapes, with duals of points; hence adjoints for the two
directions of algebras over the folds of glued shapes.

## Main results

* `HigherCat.Bridge.isMap_pointPairs`, `HigherCat.Bridge.hasDiagonalAdjoints_glueSndSpace`
-/

universe u

open CategoryTheory Simplicial Opposite
open Canon (MultiSimplex glueFold glueInr glueSwap)
open Canon.SymmetricMonoidalQuasicategory (gridDiagramMap ambientShapeMap trailingShape
  isMoritaFamily_push_ambientShapeMap)

namespace HigherCat.Bridge

open GammaFibred PointedMorita

/-- Maps of ambients keep the reversals. -/
theorem isMap_pointPairs {S S' : Canon.SymmetricMonoidalQuasicategory.{u}} {n : ℕ}
    (η : S.diagram ⟶ S'.diagram)
    (h : ∀ ⦃p : Canon.SegalGamma⦄ ⦃v : Canon.MultiSimplex (n + 1)⦄ ⦃q : SimplexCategory⦄
      (s : Canon.NerveSection (Canon.moritaProjection v q) ((S.gridDiagram n).obj p)),
        Canon.IsMoritaFamily (S.gridDiagram n) s →
          Canon.IsMoritaFamily (S'.gridDiagram n) (s.push ((gridDiagramMap S S' η n).app p)))
    (hn : 1 ≤ n) (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn n))
    (hgood' : Canon.HasGoodEnRelativeTensorProducts (S'.underlyingEn n)) {j : ℕ} (hj₀ : 0 < j)
    (hj : j < n) :
    (pointPairs S hn hgood hj₀ hj).reversal.IsMap (pointPairs S' hn hgood' hj₀ hj).reversal
      (gammaGroundMap (isSegalDiagram_moritaCells S hn hgood hj₀ (Nat.lt_succ_of_lt hj))
        (isSegalDiagram_moritaCells S' hn hgood' hj₀ (Nat.lt_succ_of_lt hj))
        (gammaCellsMap j (Canon.moritaSpaceMap (gridDiagramMap S S' η n) h))) :=
  PointPairs.isMap_reversal _ _ _
    (fun x => congrArg (fun F : SquareData.Hom _ _ => F.ob x)
      (gammaGroundMap_groundSigma hn hgood hj₀ hj η hgood' h))
    (fun ha z => pointPairs_mor_cap η h hn hgood hgood' hj₀ hj ha z)

variable (S : Canon.SymmetricMonoidalQuasicategory.{u}) {ρ : ℕ} {X X' : SSet.{0}}
  (p : X ⟶ nerve (MultiSimplex ρ)ᵒᵖ) (r : X' ⟶ X)
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn 1)) (e : ℕ)

/-- The caps and cups of points of the cells of trailing algebras. -/
noncomputable abbrev trailingPairs {Y : SSet.{0}} (q : Y ⟶ nerve (MultiSimplex ρ)ᵒᵖ) :=
  pointPairs (trailingAlgebras S e q) (n := 2) (by omega)
    (hasGoodEnRelativeTensorProducts_trailingAlgebras S hgood e q 2) (j := 1) (by omega) (by omega)

/-- Restriction along maps of shapes keeps the reversals. -/
theorem isMap_trailingPairs {Y Y' : SSet.{0}} (q : Y ⟶ nerve (MultiSimplex ρ)ᵒᵖ) (φ : Y' ⟶ Y) :
    (trailingPairs S hgood e q).reversal.IsMap (trailingPairs S hgood e (φ ≫ q)).reversal
      (gammaGroundMap (isSegalDiagram_trailing S hgood e q)
        (isSegalDiagram_trailing S hgood e (φ ≫ q)) (glueTrailing S hgood e q φ)) :=
  isMap_pointPairs (n := 2) (j := 1) (ambientShapeMap (S.shapeRestrict q φ) (trailingShape e)) _
    (by omega) _ _ (by omega) (by omega)

/-- Adjoints over the folds of glued shapes. -/
theorem hasDiagonalAdjoints_glueSndSpace :
    HasDiagonalAdjoints (cellsMap 1 (glueSndSpace S (2 + e) p hgood (by omega) r))
      (cellsMap 1 (foldSection S (2 + e) p hgood (by omega) r)) :=
  hasDiagonalAdjoints_glueSndSpace_of_reversal S p r hgood e
    (R := (trailingPairs S hgood e (glueFold r ≫ p)).reversal)
    (R' := (trailingPairs S hgood e p).reversal)
    (isMap_trailingPairs S hgood e (glueFold r ≫ p) (glueInr r))
    (isMap_trailingPairs S hgood e p (glueFold r))
    (isMap_trailingPairs S hgood e (glueFold r ≫ p) (glueSwap r))
    (fun z => ⟨le_rfl, z, rfl⟩)
    (fun O hO => exists_duals_of_pointPairs (trailingAlgebras S e (glueFold r ≫ p))
      (hasGoodEnRelativeTensorProducts_trailingAlgebras S hgood e (glueFold r ≫ p) 2)
      (trailingPairs S hgood e (glueFold r ≫ p))
      (fun z => pointPairs_cap (trailingAlgebras S e (glueFold r ≫ p)) _ _ _ _ _ z)
      (fun z => pointPairs_cup (trailingAlgebras S e (glueFold r ≫ p)) _ _ _ _ _ z) O hO)
    (hasLeftAdjointChains_gammaGround _)

end HigherCat.Bridge
