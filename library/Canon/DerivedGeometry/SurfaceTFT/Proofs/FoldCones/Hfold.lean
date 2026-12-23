import Canon.DerivedGeometry.SurfaceTFT.Proofs.CircleValue.Classification
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.ForwardFold
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.Normalise
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldCones.FoldEdges
import Canon.DerivedGeometry.SurfaceTFT.Proofs.ModuleStable
import Canon.DerivedGeometry.SurfaceTFT.Proofs.TensorColimits.Assembly

/-!
# Products over the base go to coCartesian edges of modules

Let a map from correspondences of tuples of perfect stacks over `S` to presentable
infinity-categories pull forward sheaves.  Its algebra of units classifies the sheaves on `S`, so
every module over it is stable; granting a model of the cone of the fold of each product over `S`,
the forward edges of products over `S` are therefore coCartesian in modules.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 6.

## Main results

* `FieldTheoryResults.SurfaceTFT.sendsProductsToCoCartesian_of_isBarModel`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple
open MonoidalCategory CartesianMonoidalCategory InfinityCat.SemiInertOver
open CobordismGeneral.FirstVertex CobordismGeneral.Localisation InfinityCat.SpanDescent
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

variable {k : Type u} [CommRing k] {S : Prestack k} (hS : IsPerfectQC S)
  (Φ : correspondences S ⟶ PrLTensor.{u, u + 1})
  (hΦ : Φ ≫ PrLTensor.proj = correspondencesProj S)
  (hpure : ∀ e : (correspondences S) _⦋1⦌,
    NFin.IsInertEdge ((correspondencesProj S).app _ e) →
    (∀ {x y : SpanShape.{u + 1} 1} (h : x ≤ y), x.last = y.last →
      IsIso (e.1.1.1.map (homOfLE h))) →
    (∀ {x y : SpanShape.{u + 1} 1} (h : x ≤ y) (i : Fin (e.1.1.1.obj x).index.card)
      (j : Fin (e.1.1.1.obj y).index.card) (hij : (e.1.1.1.map (homOfLE h)).index i = some j),
      IsIso ((e.1.1.1.map (homOfLE h)).map i j hij)) →
    IsCoCartesianEdge PrLTensor.proj.{u, u + 1} (Φ.app _ e))
  {Φ₀ : correspondences S ⟶ CatInfty.{u + 1}}
  (hΦ₀ : NatEquiv (firstVertex (correspondences S) ≫ Φ₀)
    (diagram (spanDiagramsOver.sectionsFunctor (sheaves S) PointedTuple.toFinPtd)
      fun _ => spanDiagrams.quasicategory_sectionsFunctor quasicategory_sheaves _))
  (hΦF : AreNaturallyEquivalent (Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) Φ₀)

include hΦ₀ hΦF in
/-- **Products over the base go to coCartesian edges of modules when the folds of products have
models.** -/
theorem sendsProductsToCoCartesian_of_isBarModel
    (hmodel : ∀ {A B P : PerfectOver S} (φA : P ⟶ A) (φB : P ⟶ B),
      IsProductOver φA.hom φB.hom →
      ∀ he : CommutativeModuleSimplex.chain (foldModule hS Φ hΦ hpure φA φB) =
        SSet.yonedaEquiv.symm foldChain.{u + 2},
      ∃ (A' M N T : SSet.{u + 1}) (p : A' ⟶ NDelta.{u + 1} 1) (r : M ⟶ A') (l : N ⟶ A')
        (Q : pullback r l ⟶ T), IsBarModel (nerveMap foldBarCone ≫
          CommutativeModuleSimplex.toNerve (foldModule hS Φ hΦ hpure φA φB) he) p r l Q) :
    SendsProductsToCoCartesian hS Φ hΦ hpure := by
  refine sendsProductsToCoCartesian_of_foldMap hS Φ hΦ hpure fun φA φB hprod => ?_
  have : IsSymmetricMonoidal PrLTensor.proj.{u, u + 1} :=
    PrLTensor.isSymmetricMonoidal_proj hasUniversalBilinearMaps.{u, u + 1} hasUniversalObject.{u}
  obtain ⟨v, -, -, c₀, hc₀, -⟩ := exists_forwardAlgebraComparison hS Φ hΦ hpure hΦ₀ hΦF
  obtain ⟨A', M, N, T, p, r, l, Q, hQ⟩ :=
    hmodel φA φB hprod (chain_foldModule hS Φ hΦ hpure φA φB)
  exact isCoCartesianEdge_of_isBarModel isCompatibleWithColimitsOfShape_nDelta_prLTensor
    (isStableCategory_moduleCategory_of_classifying hc₀) _
    (chain_foldModule hS Φ hΦ hpure φA φB) hQ

end FieldTheoryResults.SurfaceTFT

end
