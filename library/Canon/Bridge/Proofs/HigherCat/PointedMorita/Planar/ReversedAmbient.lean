import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.CurveAmbient
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.ReversedHomotopy

/-!
# The homotopy from the reversed curve to the reversal commutes with maps of ambients

A map of diagrams over finite pointed sets which keeps families of composite algebras commutes
with the homotopy between the map of the reversed curve and the reversal of its direction.

## Main results

* `Canon.Planar.reversedHomotopy_ambient`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

noncomputable section

namespace Canon.Planar

open SymmetricMonoidalQuasicategory

variable {S S' : SymmetricMonoidalQuasicategory.{u}} {m : ℕ} {p : SegalGamma}
  {v : MultiSimplex (m + 1)}

/-- The homotopy to the reversal commutes with a map of spaces of composite algebras. -/
theorem reversedHomotopy_ambient (η : S.diagram ⟶ S'.diagram)
    (h : ∀ ⦃j : SegalGamma⦄ ⦃v : MultiSimplex (m + 1)⦄ ⦃q : SimplexCategory⦄
      (s : NerveSection (moritaProjection v q) ((S.gridDiagram m).obj j)),
        IsMoritaFamily (S.gridDiagram m) s →
          IsMoritaFamily (S'.gridDiagram m) (s.push ((gridDiagramMap S S' η m).app j)))
    (y : Fin m) (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn m))
    (hgood' : HasGoodEnRelativeTensorProducts (S'.underlyingEn m))
    (hv : ∀ i : Fin m, (v i.castSucc).len ≤ 1) (hy : (v y.castSucc).len = 0)
    (a : v y.castSucc ⟶ ⦋0⦌) :
    (moritaSpaceMap (gridDiagramMap S S' η m) h).app (p, op v) ▷ SSet.stdSimplex.obj ⦋1⦌ ≫
        (reversedHomotopy p y hgood' hv hy a).h =
      (reversedHomotopy p y hgood hv hy a).h ≫
        (moritaSpaceMap (gridDiagramMap S S' η m) h).app (p, op v) :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext (homotopyFamily_push η _ _ _ x.1.1 _ _ _)

end Canon.Planar
