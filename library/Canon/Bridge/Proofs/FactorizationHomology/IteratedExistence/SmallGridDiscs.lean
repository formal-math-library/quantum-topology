import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.DiscsToCubes
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.Restriction
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.PointComparison

/-!
# Small grids of discs among families of balls

Where an algebra over little discs restricts to an iterated algebra, a section over families of
cubes and balls that extends it reads on small grids of discs as this iterated algebra.

## Main results

* `FactorizationHomology.Iterated.isEquivalentTo_pullback_toGrid`
-/

universe u

open CategoryTheory Opposite Simplicial
open Canon (SegalGamma NerveSection EnAlgebra DiscAlgebra SmallGrid GridDiscs LittleDiscs
  SymmetricMonoidalQuasicategory)
open Canon.DiscAlgebra (labelledSection)

noncomputable section

namespace FactorizationHomology.Iterated

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}}

/-- On small grids of discs an iterated algebra is every extension of an algebra over little
discs that restricts to it. -/
theorem isEquivalentTo_pullback_toGrid {D : DiscAlgebra n S}
    {B : EnAlgebra ((S.gridDiagram n).obj (SegalGamma.mk 1))} (hres : D.RestrictsTo B)
    {G : NerveSection (partToGamma n) S.diagram}
    {t : NerveSection (discsToPart n ≫ partToGamma n) S.diagram}
    (ht : ∀ {m} (x : (LittleDiscs.nerve n).obj m), t.app x ≍ D.toSection.app x)
    (htG : t.IsEquivalentTo (G.pullback (discsToPart n)).app)
    (sb : NerveSection (nerveMap (SmallGrid.toBase n) ≫ nerveMap (SegalGamma.ofSimplices n))
      S.diagram)
    (hsb : ∀ {m} (x : (nerve (SmallGrid n)).obj m),
      sb.app x ≍ G.app ((discsToPart n).app m ((GridDiscs.toLittleDiscs n).ofNerve.app m
        ((nerveMap (SmallGrid.toGrid n)).app m x)))) :
    ((labelledSection B.1).pullback (nerveMap (SmallGrid.toBase n))).IsEquivalentTo sb.app := by
  have hF := fun i ↦ S.isQuasicategory i
  let ψ := nerveMap (SmallGrid.toGrid n) ≫ (GridDiscs.toLittleDiscs n).ofNerve
  let cD : NerveSection (nerveMap (SmallGrid.toBase n) ≫ nerveMap (SegalGamma.ofSimplices n))
      S.diagram := D.toSection.pullback ψ
  have h : cD.IsEquivalentTo sb.app := by
    refine NerveSection.IsEquivalentTo.congr
      (p := ψ ≫ discsToPart n ≫ partToGamma n) ?_ (fun x ↦ ht (ψ.app _ x))
      (fun x ↦ (hsb x).symm) (htG.pullback ψ)
    exact (congrArg (ψ ≫ ·) (discsToPart_partToGamma (n := n))).trans rfl
  have hB : cD.IsEquivalentTo
      ((labelledSection B.1).pullback (nerveMap (SmallGrid.toBase n))).app := by
    obtain ⟨K, h₀, h₁, hK⟩ := hres.pullback (nerveMap (SmallGrid.toGrid n))
    exact ⟨K, fun c ↦ h₀ c, fun c ↦ h₁ c, hK⟩
  exact (hB.symm hF).trans hF h

end FactorizationHomology.Iterated
