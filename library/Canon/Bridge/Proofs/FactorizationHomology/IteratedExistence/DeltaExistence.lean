import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.BoxSections
import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.DeltaAlgebraSection
import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.SmallGridBalls
import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.SmallGridDiscs
import Canon.Bridge.Proofs.FactorizationHomology.Properties.Assembly
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.Existence

/-!
# Algebras with compatible multiplications are iterated algebras

For `n ≥ 1` an algebra with `n` compatible multiplications comes from an algebra over little
discs, so it is the iterated algebra of an algebra over the little cubes.

## Main results

* `FactorizationHomology.Iterated.exists_isIteratedAlgebraOf_of_isDeltaAlg`
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat
open InfinityCat.Rectification (segalNerve elements elementsBase elementsToTotal sectionOfLift
  upSimplex)
open Canon (MultiSimplex SegalGamma NerveSection EnAlgebra SmallGrid GridDiscs LittleDiscs
  SymmetricMonoidalQuasicategory)
open Canon.DiscAlgebra (labelledSection)

noncomputable section

namespace FactorizationHomology.Iterated

variable {n : ℕ}

/-- A section with one numbering of the cells, moved from an equivalence with the other. -/
theorem isEquivalentTo_reindex_inv {S : SymmetricMonoidalQuasicategory.{u}}
    {X : SSet.{0}} {b : X ⟶ nerve (MultiSimplex n)ᵒᵖ}
    {sb : NerveSection (b ≫ nerveMap (SegalGamma.ofSimplices n)) S.diagram}
    {sc : NerveSection (b ≫ nerveMap (cutGamma n)) S.diagram}
    (h : (sb.reindex (cutGammaIso n).hom).IsEquivalentTo sc.app) :
    sb.IsEquivalentTo (sc.reindex (cutGammaIso n).inv).app := by
  obtain ⟨K, h₀, h₁, hK⟩ := h.reindex (cutGammaIso n).inv
  exact ⟨K, fun x ↦ (h₀ x).trans (congrArg (fun k ↦ NerveSection.app k x)
    (NerveSection.reindex_reindex (cutGammaIso n) sb)), h₁, hK⟩

/-- Small grids of cubes are their grids of boxes as numbers of cubes. -/
theorem smallToBox_boxPart (hn : 0 < n) {m : SimplexCategoryᵒᵖ}
    (x : (nerve (SmallGrid n)).obj m) :
    (boxPart n ≫ cubesToPart n).app m ((nerveMap (smallToBox hn)).app m x) =
      (smallCubes hn).app m x :=
  Subtype.ext (toFrOp_boxPart _)

variable {V C : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {p : C ⟶ NDelta.{u + 1} n} {t : C ⟶ V}

/-- For `n ≥ 1` every algebra with `n` compatible multiplications is the iterated algebra of an
algebra over the little cubes. -/
theorem exists_isIteratedAlgebraOf_of_isDeltaAlg
    (hq : IsGood q) (ht : IsCutPullback q p t) (hn : 0 < n)
    {A : NDelta.{u + 1} n ⟶ C} (hA : IsDeltaAlg (𝟙 (NDelta.{u + 1} n)) p A) :
    ∃ 𝔸, IsIteratedAlgebraOf q p t 𝔸 A := by
  have hsm := hq.isSymmetricMonoidal
  have : SSet.InnerFibration (show V ⟶ nerve FinPtd.{u + 1} from q) :=
    hsm.isCoCartesianFibration.1
  have : SSet.Quasicategory V :=
    SSet.quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u + 1} from q)
  let S := Rectification.symmetricMonoidal hsm
  have hS : ∀ i, SSet.Quasicategory (S.diagram.obj i) := fun i ↦ S.isQuasicategory i
  obtain ⟨gA, hgA, B, hgAt, hB⟩ := exists_enAlgebra_of_isDeltaAlg hsm ht hA
  obtain ⟨D, hD⟩ := EnAlgebra.exists_restrictsTo hn B
  obtain ⟨gD, hgD, s, hs, hsG, hproj⟩ := exists_partMap_of_discAlgebra hsm D
  have hg₀ : (SSet.uliftFunctor.map (cubesToPart n) ≫ gD ≫ elementsToTotal q) ≫ q =
      SSet.uliftFunctor.map ((CubeCollage.cubesPart n).ι ≫ (CubeCollage.toGamma n).toNerve) ≫
        segalNerve := by
    rw [← cubesToPart_partToGamma, Functor.map_comp, Category.assoc, Category.assoc,
      Category.assoc]
    exact congrArg (_ ≫ ·) ((congrArg (gD ≫ ·)
      (Rectification.elementsToTotal_comp (I := FinPtd.{u + 1}) (p := q))).trans hgD)
  obtain ⟨F, hF, hr⟩ := CubeCollage.exists_isChiralHomologyFunctor_of_map hq _ hg₀ hproj
  refine ⟨(cubeFamilies n).ι ≫ F, hn, hsm, ht, hF.2.choose_spec.2.2.1, hA, ?_⟩
  let φ := boxPart n ≫ cubesToPart n
  have hgb : (SSet.uliftFunctor.map φ ≫ gD) ≫ elementsBase q =
      SSet.uliftFunctor.map (cutCells n) ≫ segalNerve := by
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hgD).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ segalNerve)
        ((Functor.map_comp _ _ _).symm.trans
          (congrArg SSet.uliftFunctor.map boxPart_cutCells)))))
  have hb : AreNaturallyEquivalentOver q
      ((SSet.uliftFunctor.map φ ≫ gD) ≫ elementsToTotal q)
      (boxCubes n ≫ (cubeFamilies n).ι ≫ F) := by
    have e := (hr.symm_of_nerve).precomp_of_quasicategory (SSet.uliftFunctor.map (boxPart n))
    have e₁ : SSet.uliftFunctor.map (boxPart n) ≫ SSet.uliftFunctor.map (cubesToPart n) ≫ gD ≫
        elementsToTotal q = (SSet.uliftFunctor.map φ ≫ gD) ≫ elementsToTotal q := by
      rw [Functor.map_comp, Category.assoc, Category.assoc]
    have e₂ : SSet.uliftFunctor.map (boxPart n) ≫ SSet.uliftFunctor.map (CubeCollage.cubesPart n).ι
        ≫ CubeCollage.upToFrOp n ≫ F = boxCubes n ≫ (cubeFamilies n).ι ≫ F := by
      rw [← boxPart_cubesToFamilies, Category.assoc, ← Category.assoc _ _ F,
        ← CubeCollage.cubesToFamilies_ι, Category.assoc]
    rwa [e₁, e₂] at e
  let G := sectionOfLift (partToGamma n) gD hgD
  obtain ⟨sb, hsb, -⟩ := NerveSection.exists_heq_of_eq
    (p' := nerveMap (SmallGrid.toBase n) ≫ nerveMap (SegalGamma.ofSimplices n))
    ((congrArg ((nerveMap (SmallGrid.toGrid n) ≫ (GridDiscs.toLittleDiscs n).ofNerve) ≫ ·)
      (discsToPart_partToGamma (n := n))).trans rfl)
    ((G.pullback (discsToPart n)).pullback
      (nerveMap (SmallGrid.toGrid n) ≫ (GridDiscs.toLittleDiscs n).ofNerve))
  let sc : NerveSection (nerveMap (SmallGrid.toBase n) ≫ nerveMap (cutGamma n)) S.diagram :=
    (sectionOfLift (cutCells n) (SSet.uliftFunctor.map φ ≫ gD) hgb).pullback
      (nerveMap (smallToBox hn))
  have hsc : (sb.reindex (cutGammaIso n).hom).IsEquivalentTo sc.app :=
    isEquivalentTo_smallCubes hn hS G
      (fun _ hx ↦ isEquivalenceEdge_sectionOfLift_of_isEquivalenceEdge hsm hgD hx) sb sc hsb
      fun x ↦ (sectionOfLift_heq φ boxPart_cutCells hgD hgb
        ((nerveMap (smallToBox hn)).app _ x)).trans
          (NerveSection.app_congr_heq G (smallToBox_boxPart hn x))
  have hsmall : ((NerveSection.reindex (b := nerveMap (BoxGrid.toBase n)) (cutGammaIso n).inv
        (sectionOfLift (cutCells n) (SSet.uliftFunctor.map φ ≫ gD) hgb)).pullback
          (nerveMap (smallToBox hn))).IsEquivalentTo
      fun {_} x ↦ ((NerveSection.reindex (b := nerveMap (𝟭 (MultiSimplex n)ᵒᵖ)) (cutGammaIso n).inv
        (sectionOfLift (nerveMap (cutGamma n)) gA hgA)).pullback
          (nerveMap (SmallGrid.toBase n))).app x := by
    obtain ⟨K, h₀, h₁, hK⟩ := ((isEquivalentTo_pullback_toGrid hD hs hsG sb hsb).trans hS
      (isEquivalentTo_reindex_inv hsc)).symm hS
    exact ⟨K, h₀, fun x ↦ (h₁ x).trans (congrArg
      (fun k ↦ NerveSection.app k ((nerveMap (SmallGrid.toBase n)).app _ x)) hB.symm), hK⟩
  have e := (areNaturallyEquivalentOver_boxCubes hsm hn hF.2.choose_spec.2.2.1 hgA hgb hb hsmall
    ).precomp_of_quasicategory (gridMap.{u + 1} n)
  have eL : nerveMap ((Grid.toOver : CubeGrid.{u + 1} n ⥤ _) ⋙ (Over.forget _).op) ≫ A ≫ t =
      gridMap n ≫ SSet.uliftFunctor.map (nerveMap (BoxGrid.toBase n)) ≫ gA ≫
        elementsToTotal q := by
    refine Eq.trans (congrArg (· ≫ A ≫ t)
      (show _ = (gridMap n ≫ SSet.uliftFunctor.map (nerveMap (BoxGrid.toBase n))) ≫ toNDelta n
        from rfl)) ?_
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hgAt.symm).trans (Category.assoc _ _ _))
  have eR : CubeGrid.toCubeFamilies n ≫ (cubeFamilies n).ι ≫ F =
      gridMap n ≫ boxCubes n ≫ (cubeFamilies n).ι ≫ F :=
    (congrArg (· ≫ (cubeFamilies n).ι ≫ F) (gridMap_boxCubes n).symm).trans (Category.assoc _ _ _)
  exact eL.symm ▸ eR.symm ▸ e

end FactorizationHomology.Iterated
