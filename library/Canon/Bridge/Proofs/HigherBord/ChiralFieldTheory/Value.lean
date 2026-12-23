import Canon.Lemmas.FactorizationHomology.ChiralFunctorUnderlying
import Canon.Bridge.Proofs.FactorizationHomology.Agree.Main
import Canon.Bridge.Proofs.FactorizationHomology.CubesDiscs.CubeSide
import Canon.Bridge.Proofs.FactorizationHomology.GridValues.ChiralValueOf
import Canon.Bridge.Proofs.InfinityCat.Rectification.Zigzag

/-!
# The algebra over little discs of chiral homology and its values at bordisms

Topological chiral homology as a functor on families of pieces has an algebra over little discs,
and every composite algebra read by a cell that is the chiral homology of a framed bordism for
this algebra is formed by the values of the functor at the pieces of the bordism.

## Main results

* `HigherBord.exists_discAlgebra_isChiralValue`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat InfinityCat
open InfinityCat.Rectification (symmetricMonoidal gammaToRelative gammaSections gammaIndex
  alongToTotal elementsToTotal rlp_elementsToTotal)
open FactorizationHomology (FrFam FrOp CubeCollage cubeFamilies IsChiralHomologyFunctor)

noncomputable section

namespace HigherBord

variable {n : ℕ} {V C : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {p : C ⟶ NDelta.{u + 1} n}
  {t : C ⟶ V}

/-- An algebra over little discs reading the values of chiral homology at framed bordisms. -/
theorem exists_discAlgebra_isChiralValue (hq : IsGood q) (ht : IsCutPullback q p t)
    {𝔸 : (cubeFamilies.{u + 1} n : SSet.{u + 1}) ⟶ V} {F : FrOp.{u + 1} n ⟶ V}
    (hF : (IsSymMonFunctor (FrOp.proj n) q F ∧
        ∃ F₁ : (underlying (FrOp.proj.{u + 1} n) : SSet.{u + 1}) ⟶ (underlying q : SSet.{u + 1}),
          F₁ ≫ (underlying q).ι = (underlying (FrOp.proj n)).ι ≫ F ∧
            IsChiralHomologyFunctor q ((cubeFamilies n).ι ≫ F) F₁))
    (hA : AreNaturallyEquivalentOver q ((cubeFamilies n).ι ≫ F) 𝔸) :
    ∃ D : Canon.DiscAlgebra n (symmetricMonoidal hq.isSymmetricMonoidal),
      ∀ (K : Fin (n + 1) → SimplexCategory)
        (x : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op fun d : Fin n => K d.castSucc)) _⦋0⦌)
        (c : (((symmetricMonoidal hq.isSymmetricMonoidal).moritaGamma n).obj
          (Canon.SegalGamma.mk 1, op K)) _⦋0⦌)
        (𝒜 : NDelta.over.{u + 1} ((initFunctor n).obj K) ⟶ C)
        (L : NDelta.over.{u + 1} ((initFunctor n).obj K) ⟶
          (gammaSections q n).obj (1 : ℕ)),
        D.IsChiralHomologyOfBordism K
          ((((framedComparison n).app (1 : ℕ)).app (op fun d : Fin n => K d.castSucc)).app
            (op ⦋0⦌) x) c →
        DeltaAlg.IsComposite p ((initFunctor n).obj K) 𝒜 →
        L ≫ gammaSections.proj q n (1 : ℕ) =
          NDelta.overProj.{u + 1} ((initFunctor n).obj K) →
        AreNaturallyEquivalentOver q (𝒜 ≫ t)
          (L ≫ alongToTotal q ((gammaIndex.{u + 1} n).obj (1 : ℕ))) →
        AreNaturallyEquivalentOver
          (HigherCat.Bridge.diagramBase
            (((symmetricMonoidal hq.isSymmetricMonoidal).gridDiagram n).obj
              (Canon.SegalGamma.mk 1)))
          (L ≫ (gammaToRelative q n).app (1 : ℕ) ≫ Canon.RelativeNerve.mapNat
            ((gridDiagramIso hq.isSymmetricMonoidal n).hom.app (Canon.SegalGamma.mk 1)))
          ((HigherCat.Bridge.overChainIso ((initFunctor n).obj K)).hom ≫
            (Canon.RelativeNerve.sectionEquiv (c.1.atVertex 0 0)).1) →
        PBordFrGamma.IsChiralHomologyBimodule (K := fun d => K d.castSucc) q p t 𝔸 F n x 𝒜 := by
  have hF' := FactorizationHomology.isSymMonFunctor_and_isChiralHomologyFunctor_iff.1 hF
  have hm := hq.isSymmetricMonoidal
  obtain ⟨Fl, hl⟩ := SSet.exists_hom_of_rlp (rlp_elementsToTotal hm.isCoCartesianFibration) F
  exact ⟨Canon.LittleDiscs.algebraOfLift hm hF.1 hl,
    fun K x c 𝒜 L hD hcomp hL hV hS => isChiralValue_of_isChiralHomologyOfBordism hq ht hF hA hl
      (fun M => Canon.DiscsAndOpens.isChiralHomologyExtension_sectionOfFrOpLift M
        (ContinuousLinearMap.id ℝ _) Function.injective_id hm hF.1 hl fun G =>
        (CubeCollage.isColimitCocone_cubesCocone_iff_sectionOfLift hm hF.1 hl G).1 (hF'.2.2.2 G))
      K x c 𝒜 L hD hcomp hL hV hS⟩

end HigherBord
