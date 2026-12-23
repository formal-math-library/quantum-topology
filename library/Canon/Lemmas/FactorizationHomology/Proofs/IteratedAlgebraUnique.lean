import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.BoxComparison
import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.DeltaAlgebraSection
import Canon.Lemmas.InfinityCat.EquivalentOverPullback
import Canon.Lemmas.Links3.Proofs.InfinityCat.EnAlgebraMap

/-!
# The iterated algebra of an algebra over the little cubes

For `n ≥ 1` every algebra over the little `n`-cubes has an iterated algebra, and equivalent
algebras over the little cubes have equivalent iterated algebras.

## Main results

* `FactorizationHomology.exists_isIteratedAlgebraOf`
* `FactorizationHomology.IsIteratedAlgebraOf.areNaturallyEquivalentOver`
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat
open InfinityCat.Rectification (segalNerve elements elementsBase elementsToTotal sectionOfLift)
open Canon (MultiSimplex SegalGamma NerveSection EnAlgebra SmallGrid)
open Canon.DiscAlgebra (labelledSection)
open Published3.Links.EnAlgebras (chainIso)

noncomputable section

namespace FactorizationHomology

open Iterated

variable {n : ℕ} {V C : SSet.{u}} {q : V ⟶ NFin.{u}} {p : C ⟶ NDelta.{u} n} {t : C ⟶ V}
  {𝔸 𝔸' : (cubeFamilies.{u} n : SSet.{u}) ⟶ V} {A A' : NDelta.{u} n ⟶ C}

/-- Lifts on multi-simplices that agree on small grids agree. -/
theorem areNaturallyEquivalentOver_of_smallGrid (hq : IsSymmetricMonoidal q)
    {g g' : SSet.uliftFunctor.{u, 0}.obj (nerve (MultiSimplex n)ᵒᵖ) ⟶ elements q}
    (hg : g ≫ elementsBase q = SSet.uliftFunctor.map (nerveMap (cutGamma n)) ≫ segalNerve)
    (hg' : g' ≫ elementsBase q = SSet.uliftFunctor.map (nerveMap (cutGamma n)) ≫ segalNerve)
    (h : AreNaturallyEquivalentOver q
      (SSet.uliftFunctor.map (nerveMap (SmallGrid.toBase n)) ≫ g ≫ elementsToTotal q)
      (SSet.uliftFunctor.map (nerveMap (SmallGrid.toBase n)) ≫ g' ≫ elementsToTotal q)) :
    AreNaturallyEquivalentOver q (g ≫ elementsToTotal q) (g' ≫ elementsToTotal q) := by
  let S := Rectification.symmetricMonoidal hq
  have hb : ∀ {g : SSet.uliftFunctor.{u, 0}.obj (nerve (MultiSimplex n)ᵒᵖ) ⟶ elements q},
      g ≫ elementsBase q = SSet.uliftFunctor.map (nerveMap (cutGamma n)) ≫ segalNerve →
      (SSet.uliftFunctor.map (nerveMap (SmallGrid.toBase n)) ≫ g) ≫ elementsBase q =
        SSet.uliftFunctor.map (nerveMap (SmallGrid.toBase n) ≫ nerveMap (cutGamma n)) ≫
          segalNerve := fun hg => by
    rw [Category.assoc, hg]
    rfl
  have e := (Rectification.isEquivalentTo_sectionOfLift_iff hq (hb hg) (hb hg')).2
    (by simpa only [Category.assoc] using h)
  obtain ⟨K, h₀, h₁, hK⟩ := e.reindex (b := nerveMap (SmallGrid.toBase n)) (cutGammaIso n).inv
  have e₂ := isEquivalentTo_of_smallGrid (S := S)
    (a := NerveSection.reindex (b := nerveMap (𝟭 (MultiSimplex n)ᵒᵖ)) (cutGammaIso n).inv
      (sectionOfLift (nerveMap (cutGamma n)) g hg))
    (a' := NerveSection.reindex (b := nerveMap (𝟭 (MultiSimplex n)ᵒᵖ)) (cutGammaIso n).inv
      (sectionOfLift (nerveMap (cutGamma n)) g' hg')) ⟨K, h₀, h₁, hK⟩
  obtain ⟨L, l₀, l₁, hL⟩ := e₂.reindex (b := nerveMap (𝟭 (MultiSimplex n)ᵒᵖ)) (cutGammaIso n).hom
  refine (Rectification.isEquivalentTo_sectionOfLift_iff hq hg hg').1
    ⟨L, fun x => (l₀ x).trans ?_, fun x => (l₁ x).trans ?_, hL⟩ <;>
  exact congrArg (fun k => NerveSection.app k x)
    (NerveSection.reindex_reindex (b := nerveMap (𝟭 (MultiSimplex n)ᵒᵖ)) (cutGammaIso n).symm _)

/-- **Uniqueness**: equivalent algebras over the little cubes have equivalent iterated algebras. -/
theorem IsIteratedAlgebraOf.areNaturallyEquivalentOver (h : IsIteratedAlgebraOf q p t 𝔸 A)
    (h' : IsIteratedAlgebraOf q p t 𝔸' A') (e : AreNaturallyEquivalentOver q 𝔸 𝔸') :
    AreNaturallyEquivalentOver p A A' := by
  obtain ⟨hn, hq, ht, -, hA, hr⟩ := h
  obtain ⟨-, -, -, -, hA', hr'⟩ := h'
  have : SSet.InnerFibration (show V ⟶ nerve FinPtd.{u} from q) := hq.isCoCartesianFibration.1
  have : SSet.Quasicategory V :=
    SSet.quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u} from q)
  obtain ⟨g, hg, -, hgt, -⟩ := exists_enAlgebra_of_isDeltaAlg hq ht hA
  obtain ⟨g', hg', -, hgt', -⟩ := exists_enAlgebra_of_isDeltaAlg hq ht hA'
  have k := (hr.trans_of_nerve (e.precomp_of_quasicategory _)).trans_of_nerve hr'.symm_of_nerve
  have k₁ := (k.precomp_of_quasicategory (boxMap n)).precomp_of_quasicategory
    (SSet.uliftFunctor.{u, 0}.map (nerveMap (smallToBox hn)))
  have k₂ := areNaturallyEquivalentOver_of_smallGrid hq hg hg' (by
    rw [hgt, hgt']
    exact k₁)
  rw [hgt, hgt'] at k₂
  exact .of_isPullback ht (hA.1.trans hA'.1.symm) (k₂.precomp_of_quasicategory (chainIso n).hom)

/-- **Existence**: for `n ≥ 1` every algebra over the little `n`-cubes has an iterated algebra. -/
theorem exists_isIteratedAlgebraOf (hn : 0 < n) (hq : IsSymmetricMonoidal q)
    (ht : IsCutPullback q p t) (h : IsSymMonFunctor (cubeFamilies.proj n) q 𝔸) :
    ∃ A, IsIteratedAlgebraOf q p t 𝔸 A := by
  let S := Rectification.symmetricMonoidal hq
  have hF : ∀ i, SSet.Quasicategory (S.diagram.obj i) := fun i => S.isQuasicategory i
  have : SSet.InnerFibration (show V ⟶ nerve FinPtd.{u} from q) := hq.isCoCartesianFibration.1
  have : SSet.Quasicategory V :=
    SSet.quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u} from q)
  obtain ⟨g, hgt⟩ := Rectification.exists_liftTotal hq (boxCubes n ≫ 𝔸)
  have hg : g ≫ elementsBase q = SSet.uliftFunctor.map (cutCells n) ≫ segalNerve := by
    rw [Rectification.lift_elementsBase hgt, Category.assoc, h.1, boxCubes_proj]
  have hs : ∀ {X Y : BoxGrid n} (f : X ⟶ Y), MultiSimplex.IsInert f.1 →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
        ((show NerveSection (nerveMap (boxCells n)) S.diagram from
          NerveSection.reindex (b := nerveMap (BoxGrid.toBase n)) (cutGammaIso n).inv
            (sectionOfLift (cutCells n) g hg)).arrowValue f)) := fun f hf =>
    SSet.isEquivalenceEdge_mk'_app ((Rectification.isEquivalenceEdge_sectionOfLift_iff hq hg _).2
      (by
        rw [hgt]
        exact h.2 _ (isCoCartesianEdge_boxCubes f hf))) _
  obtain ⟨B, hB⟩ := exists_algebra_of_section hs
  obtain ⟨gA, hgA, eA⟩ := Rectification.exists_lift_isEquivalentTo hq (nerveMap (cutGamma n))
    (NerveSection.reindex (b := nerveMap (𝟭 (MultiSimplex n)ᵒᵖ)) (cutGammaIso n).hom
      (labelledSection B.1))
  have hA₀ : ((chainIso n).hom ≫ gA ≫ elementsToTotal q) ≫ q = 𝟙 _ ≫ NDelta.cut n := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (gA ≫ ·) (Rectification.elementsToTotal_comp (I := FinPtd.{u}) (p := q))).trans
        hgA))).trans ?_)
    rfl
  refine ⟨ht.lift _ _ hA₀, hn, hq, ht, h, ⟨ht.lift_snd _ _ _, fun e _ he => ?_⟩, ?_⟩
  · let x := ((chainIso n).hom.app _ e).down
    refine .of_isPullback ht ((congrArg (IsCoCartesianEdge q) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (ht.lift_fst _ _ hA₀) _) e)).mpr
        ((Rectification.isEquivalenceEdge_sectionOfLift_iff hq hgA x).1
          (eA.isEquivalenceEdge_app hF x (SSet.isEquivalenceEdge_mk'_app
            (SSet.isEquivalenceEdge_mk'_app (B.2 x (isStronglyCocartesian_id _)
              ((DeltaN.isInert_iff_multiSimplex _).1 he)) _) _))))
  · have hgA' : (SSet.uliftFunctor.map (nerveMap (BoxGrid.toBase n)) ≫ gA) ≫ elementsBase q =
        SSet.uliftFunctor.map (cutCells n) ≫ segalNerve := by
      rw [Category.assoc, hgA]
      rfl
    obtain ⟨K, h₀, h₁, hK⟩ := hB.reindex (b := nerveMap (BoxGrid.toBase n)) (cutGammaIso n).hom
    let s : NerveSection (cutCells n) S.diagram :=
      (NerveSection.reindex (b := nerveMap (𝟭 (MultiSimplex n)ᵒᵖ)) (cutGammaIso n).hom
        (labelledSection B.1)).pullback (nerveMap (BoxGrid.toBase n))
    have k₁ : (sectionOfLift (cutCells n) g hg).IsEquivalentTo s.app :=
      ⟨K, fun x => (h₀ x).trans (congrArg (fun k => NerveSection.app k x)
        (NerveSection.reindex_reindex (b := nerveMap (BoxGrid.toBase n)) (cutGammaIso n).symm _)),
        h₁, hK⟩
    have k₂ : (sectionOfLift (cutCells n) _ hgA').IsEquivalentTo s.app :=
      eA.pullback (nerveMap (BoxGrid.toBase n))
    have e₁ : (sectionOfLift (cutCells n) g hg).IsEquivalentTo
        (sectionOfLift (cutCells n) _ hgA').app := k₁.trans hF (t := s) (k₂.symm hF)
    have e₂ := (Rectification.isEquivalentTo_sectionOfLift_iff hq hg hgA').1 e₁
    rw [hgt] at e₂
    have eR : CubeGrid.toCubeFamilies n ≫ 𝔸 = gridMap n ≫ boxCubes n ≫ 𝔸 :=
      (congrArg (· ≫ 𝔸) (gridMap_boxCubes n).symm).trans (Category.assoc _ _ _)
    exact (congrArg₂ (AreNaturallyEquivalentOver q) (congrArg (_ ≫ ·) (ht.lift_fst _ _ hA₀))
      eR).mpr (e₂.symm_of_nerve.precomp_of_quasicategory (gridMap.{u} n))

end FactorizationHomology
