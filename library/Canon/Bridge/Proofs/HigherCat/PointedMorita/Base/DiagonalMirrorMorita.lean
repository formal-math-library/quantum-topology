import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.DiagonalMirror
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.Reversal
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.ReversalNatural

/-!
# Adjoints on both sides for cells of composite algebras

Maps of spaces of composite algebras induced by maps of diagrams commute with reading backwards,
so for them left adjoints over the diagonal give adjoints on both sides.

## Main results

* `HigherCat.Bridge.hasDiagonalAdjoints_moritaCells_of_hasLeftAdjointsOverDiagonal`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

open Canon.SymmetricMonoidalQuasicategory (gridDiagramMap) in
/-- **Left adjoints over the diagonal suffice for cells of composite algebras**, for maps induced
by maps of diagrams. -/
theorem hasDiagonalAdjoints_moritaCells_of_hasLeftAdjointsOverDiagonal {j n : ℕ}
    {S S' : Canon.SymmetricMonoidalQuasicategory.{u}} (hj : j < n + 1)
    (θ : S'.diagram ⟶ S.diagram) (θ' : S.diagram ⟶ S'.diagram)
    (h : ∀ ⦃p : Canon.SegalGamma⦄ ⦃v : Canon.MultiSimplex (n + 1)⦄ ⦃q : SimplexCategory⦄
      (t : Canon.NerveSection (Canon.moritaProjection v q) ((S'.gridDiagram n).obj p)),
        Canon.IsMoritaFamily (S'.gridDiagram n) t →
          Canon.IsMoritaFamily (S.gridDiagram n) (t.push ((gridDiagramMap S' S θ n).app p)))
    (h' : ∀ ⦃p : Canon.SegalGamma⦄ ⦃v : Canon.MultiSimplex (n + 1)⦄ ⦃q : SimplexCategory⦄
      (t : Canon.NerveSection (Canon.moritaProjection v q) ((S.gridDiagram n).obj p)),
        Canon.IsMoritaFamily (S.gridDiagram n) t →
          Canon.IsMoritaFamily (S'.gridDiagram n) (t.push ((gridDiagramMap S S' θ' n).app p)))
    (p : SegalGamma)
    (H : HasLeftAdjointsOverDiagonal
      ((gammaCellsMap j (Canon.moritaSpaceMap (gridDiagramMap S' S θ n) h)).app p)
      ((gammaCellsMap j (Canon.moritaSpaceMap (gridDiagramMap S S' θ' n) h')).app p)) :
    HasDiagonalAdjoints ((gammaCellsMap j (Canon.moritaSpaceMap (gridDiagramMap S' S θ n) h)).app p)
      ((gammaCellsMap j (Canon.moritaSpaceMap (gridDiagramMap S S' θ' n) h')).app p) :=
  H.hasDiagonalAdjoints ((revMoritaCells S' hj).app p) ((revMoritaCells S hj).app p)
    (NatTrans.congr_app (revMoritaCells_naturality θ hj h) p)
    (NatTrans.congr_app (revMoritaCells_naturality θ' hj h') p)

end HigherCat.Bridge
