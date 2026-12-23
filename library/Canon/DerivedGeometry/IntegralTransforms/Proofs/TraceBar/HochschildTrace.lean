import Canon.DerivedGeometry.IntegralTransforms.Proofs.TraceBar.Folding
import Canon.Lemmas.InfinityCat.ModuleCategory.AlgebraOfMap

/-!
# The trace of sheaves on a perfect stack over a base

Let `P` be a product over `S` of two copies of a perfect stack `X`, and `R` the product over `P` of
two stacks `A` and `B` that are equivalent to `X` by the diagonal.  The trace of the algebra of
sheaves on `X` in the modules over the sheaves on `S` is given by the sheaves on `R`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 5.

## Main results

* `FurtherNotions.TraceBar.isHochschildTrace_cone`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple
open MonoidalCategory CartesianMonoidalCategory
open CobordismGeneral.FirstVertex CobordismGeneral.Localisation InfinityCat.SpanDescent
open FurtherNotions.BimoduleTuples IntegralTransform.Surface FurtherTheory
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT FieldTheoryResults.SurfaceTFT

noncomputable section

namespace FurtherNotions.TraceBar

variable {k : Type u} [CommRing k] {S : Prestack k} {X P : PerfectOver S} {δ : X ⟶ P}
  {φ₁ φ₂ : P ⟶ X} (h₁ : δ ≫ φ₁ = 𝟙 X) (h₂ : δ ≫ φ₂ = 𝟙 X) (hS : IsPerfectQC S)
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
  (hP : IsPerfectQC P.obj.left) {A B R : PerfectOver P.obj.left} {φA : R ⟶ A} {φB : R ⟶ B}

include h₁ h₂ hΦ₀ hΦF in
/-- **The trace of the sheaves on `X` is given by the sheaves on `R`.** -/
theorem isHochschildTrace_cone (hprod : IsProductOver φ₁.hom φ₂.hom)
    (hR : IsProductOver φA.hom φB.hom) (c : overDiagonal δ ⟶ R)
    (ha : equivalencesOverBase P (c ≫ φA)) (hb : equivalencesOverBase P (c ≫ φB)) :
    IsHochschildTrace (baseProj hS Φ hΦ hpure)
      (underlyingAssociative _ (constantAlgebra hS Φ hΦ hpure X))
      (cone hS Φ hΦ hpure hP φA φB) where
  isSymmetricMonoidal := isSymmetricMonoidal_baseProj hS Φ hΦ hpure hasTransports_prLTensor.{u}
  isOperadMap := isOperadMap_underlyingAssociative _
  exists_folding := exists_folding h₁ h₂ hP hS Φ hΦ hpure hΦ₀ hΦF hprod _ _ c rfl rfl ha hb
  exists_legs := ⟨conePositions, cone_proj hS Φ hΦ hpure hP φA φB, rfl,
    conePositions_map_edge_ne_none⟩
  isColimitOver := isColimitOver_cone hS Φ hΦ hpure hΦ₀ hΦF hP φA φB hR

end FurtherNotions.TraceBar

end
