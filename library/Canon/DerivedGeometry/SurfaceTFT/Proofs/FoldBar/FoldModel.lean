import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.BarOrigin
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldCones.Hfold

/-!
# Products over the base go to coCartesian edges of modules

The exterior product of the pullbacks to a product `P` of two stacks `A` and `B` over `S` is a
model of the cone of the bar construction below the fold of `P`.  So a map from correspondences of
tuples of perfect stacks over `S` to presentable infinity-categories that pulls sheaves forward
sends products over `S` to coCartesian edges of modules over the sheaves on `S`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Theorem 4.7.

## Main results

* `FieldTheoryResults.SurfaceTFT.exists_isBarModel_foldModule`
* `FieldTheoryResults.SurfaceTFT.sendsProductsToCoCartesian`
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
  {A B P : PerfectOver S} (φA : P ⟶ A) (φB : P ⟶ B)

include hΦ₀ hΦF in
/-- **The exterior product on a product over the base models the cone of its fold.** -/
theorem exists_isBarModel_foldModule (hprod : IsProductOver φA.hom φB.hom)
    (he : CommutativeModuleSimplex.chain (foldModule hS Φ hΦ hpure φA φB) =
      SSet.yonedaEquiv.symm foldChain.{u + 2}) :
    ∃ (A' M N T : SSet.{u + 1}) (p : A' ⟶ NDelta.{u + 1} 1) (r : M ⟶ A') (l : N ⟶ A')
      (Q : pullback r l ⟶ T), IsBarModel (nerveMap foldBarCone ≫
        CommutativeModuleSimplex.toNerve (foldModule hS Φ hΦ hpure φA φB) he) p r l Q := by
  obtain ⟨Q, hQ, hT⟩ := exists_productTensor hS hprod
  obtain ⟨R, hR, hapex, hcompat⟩ := exists_foldRetraction hS φA φB hQ
  have hf := isClassifyingEquivalence_barClassifier hS φA φB
  obtain ⟨a, b, ha, hb, hh⟩ := exists_barEnds hS φA φB hf.2.1
  exact ⟨_, _, _, _, _, _, _, Q, isBarModel_of_strictModel hS Φ hΦ hpure hΦ₀ hΦF φA φB he hT hf hR
    hapex hcompat ha hb hh⟩

include hΦ₀ hΦF in
/-- **Products over the base go to coCartesian edges of modules**: sheaves on a product are the
tensor product of the sheaves on the factors over those on the base. -/
theorem sendsProductsToCoCartesian : SendsProductsToCoCartesian hS Φ hΦ hpure :=
  sendsProductsToCoCartesian_of_isBarModel hS Φ hΦ hpure hΦ₀ hΦF fun φA φB hprod he =>
    exists_isBarModel_foldModule hS Φ hΦ hpure hΦ₀ hΦF φA φB hprod he

end FieldTheoryResults.SurfaceTFT

end
