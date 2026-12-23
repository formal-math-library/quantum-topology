import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.Edges
import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.Renumber
import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.Sections
import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.Transfer
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentOverNerve
import Canon.Bridge.Proofs.InfinityCat.Rectification.SectionEdges
import Canon.Bridge.Proofs.InfinityCat.Rectification.SectionMap
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Sections

/-!
# Lifts on grids of boxes that agree on small grids

A map on grids of boxes that inverts the inert arrows, as algebras over the little cubes do, is
determined up to natural equivalence by its restriction to small grids.

## Main results

* `FactorizationHomology.Iterated.areNaturallyEquivalentOver_boxCubes`
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat
open InfinityCat.Rectification (segalNerve elements elementsBase elementsToTotal sectionOfLift)
open Canon (MultiSimplex SegalGamma NerveSection SmallGrid)
open Canon.DiscAlgebra (labelledSection)

noncomputable section

namespace FactorizationHomology.Iterated

variable {n : ℕ}

/-- Sections on grids of boxes and on multi-simplices that agree on small grids agree on all
grids of boxes, if the first inverts the arrows over inert maps. -/
theorem isEquivalentTo_pullback_toBase {S : Canon.SymmetricMonoidalQuasicategory.{u}} (hn : 0 < n)
    (sb : NerveSection (nerveMap (BoxGrid.toBase n ⋙ cutGamma n)) S.diagram)
    (sA : NerveSection (nerveMap (cutGamma n)) S.diagram)
    (hs : ∀ {X Y : BoxGrid n} (f : X ⟶ Y), MultiSimplex.IsInert f.1 →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (sb.arrowValue f)))
    (hsmall : ((NerveSection.reindex (b := nerveMap (BoxGrid.toBase n)) (cutGammaIso n).inv
        sb).pullback (nerveMap (smallToBox hn))).IsEquivalentTo
      fun {_} x ↦ ((NerveSection.reindex (b := nerveMap (𝟭 (MultiSimplex n)ᵒᵖ))
        (cutGammaIso n).inv sA).pullback (nerveMap (SmallGrid.toBase n))).app x) :
    sb.IsEquivalentTo fun {_} x ↦ (sA.pullback (nerveMap (BoxGrid.toBase n))).app x := by
  have hs' : ∀ {X Y : BoxGrid n} (f : X ⟶ Y), MultiSimplex.IsInert f.1 →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
        ((show NerveSection (nerveMap (boxCells n)) S.diagram from
          NerveSection.reindex (b := nerveMap (BoxGrid.toBase n)) (cutGammaIso n).inv
            sb).arrowValue f)) :=
    fun f hf => SSet.isEquivalenceEdge_mk'_app (hs f hf) _
  obtain ⟨B, hB⟩ := exists_algebra_of_section hs'
  let a' : NerveSection (nerveMap (SegalGamma.ofSimplices n)) S.diagram :=
    NerveSection.reindex (b := nerveMap (𝟭 (MultiSimplex n)ᵒᵖ)) (cutGammaIso n).inv sA
  let b : NerveSection (nerveMap (boxCells n)) S.diagram :=
    a'.pullback (nerveMap (BoxGrid.toBase n))
  let b₀ : NerveSection (nerveMap (boxCells n)) S.diagram :=
    (labelledSection B.1).pullback (nerveMap (BoxGrid.toBase n))
  have e₀ : NerveSection.IsEquivalentTo
      (show NerveSection (nerveMap (boxCells n)) S.diagram from
        NerveSection.reindex (b := nerveMap (BoxGrid.toBase n)) (cutGammaIso n).inv sb) b.app :=
    isEquivalentTo_pullback_of_smallGrid hn (a := labelledSection B.1) (a' := a') (b₀ := b₀)
      (b := b) (fun _ => rfl) (fun _ => rfl) hB hsmall
  obtain ⟨K, h₀, h₁, hK⟩ := e₀.reindex (b := nerveMap (BoxGrid.toBase n)) (cutGammaIso n).hom
  refine ⟨K, fun x => (h₀ x).trans ?_, fun x => (h₁ x).trans ?_, hK⟩
  · exact congrArg (fun k => NerveSection.app k x)
      (NerveSection.reindex_reindex (b := nerveMap (BoxGrid.toBase n)) (cutGammaIso n).symm sb)
  · exact congrArg (fun k => NerveSection.app k ((nerveMap (BoxGrid.toBase n)).app _ x))
      (NerveSection.reindex_reindex (b := nerveMap (𝟭 (MultiSimplex n)ᵒᵖ))
        (cutGammaIso n).symm sA)

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- A lift on multi-simplices and an algebra over the little cubes that agree on small grids
agree on all grids of boxes. -/
theorem areNaturallyEquivalentOver_boxCubes (hq : IsSymmetricMonoidal q) (hn : 0 < n)
    {𝔸 : (cubeFamilies.{u} n : SSet.{u}) ⟶ V} (h : IsSymMonFunctor (cubeFamilies.proj n) q 𝔸)
    {gA : SSet.uliftFunctor.{u, 0}.obj (nerve (MultiSimplex n)ᵒᵖ) ⟶ elements q}
    (hgA : gA ≫ elementsBase q = SSet.uliftFunctor.map (nerveMap (cutGamma n)) ≫ segalNerve)
    {gb : SSet.uliftFunctor.{u, 0}.obj (nerve (BoxGrid n)) ⟶ elements q}
    (hgb : gb ≫ elementsBase q = SSet.uliftFunctor.map (cutCells n) ≫ segalNerve)
    (hb : AreNaturallyEquivalentOver q (gb ≫ elementsToTotal q) (boxCubes n ≫ 𝔸))
    (hsmall : ((NerveSection.reindex (b := nerveMap (BoxGrid.toBase n)) (cutGammaIso n).inv
        (sectionOfLift (cutCells n) gb hgb)).pullback (nerveMap (smallToBox hn))).IsEquivalentTo
      fun {_} x ↦ ((NerveSection.reindex (b := nerveMap (𝟭 (MultiSimplex n)ᵒᵖ)) (cutGammaIso n).inv
        (sectionOfLift (nerveMap (cutGamma n)) gA hgA)).pullback
          (nerveMap (SmallGrid.toBase n))).app x) :
    AreNaturallyEquivalentOver q
      (SSet.uliftFunctor.map (nerveMap (BoxGrid.toBase n)) ≫ gA ≫ elementsToTotal q)
      (boxCubes n ≫ 𝔸) := by
  let S := Rectification.symmetricMonoidal hq
  have hF : ∀ i, SSet.Quasicategory (S.diagram.obj i) := fun i => S.isQuasicategory i
  have : SSet.InnerFibration (show V ⟶ nerve FinPtd.{u} from q) := hq.isCoCartesianFibration.1
  have : SSet.Quasicategory V :=
    SSet.quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u} from q)
  obtain ⟨g, hgt⟩ := Rectification.exists_liftTotal hq (boxCubes n ≫ 𝔸)
  have hg : g ≫ elementsBase q = SSet.uliftFunctor.map (cutCells n) ≫ segalNerve := by
    rw [Rectification.lift_elementsBase hgt, Category.assoc, h.1, boxCubes_proj]
  have hgg : (sectionOfLift (cutCells n) gb hgb).IsEquivalentTo
      (sectionOfLift (cutCells n) g hg).app :=
    (Rectification.isEquivalentTo_sectionOfLift_iff hq hgb hg).2 (hgt.symm ▸ hb)
  have hs : ∀ {X Y : BoxGrid n} (f : X ⟶ Y), MultiSimplex.IsInert f.1 →
      SSet.IsEquivalenceEdge_o
        (SSet.Edge.mk' ((sectionOfLift (cutCells n) gb hgb).arrowValue f)) := fun f hf =>
    hgg.isEquivalenceEdge_app hF _
      ((Rectification.isEquivalenceEdge_sectionOfLift_iff hq hg _).2 (by
        rw [hgt]
        exact h.2 _ (isCoCartesianEdge_boxCubes f hf)))
  have hb' : (SSet.uliftFunctor.map (nerveMap (BoxGrid.toBase n)) ≫ gA) ≫ elementsBase q =
      SSet.uliftFunctor.map (cutCells n) ≫ segalNerve := by
    rw [Category.assoc, hgA]
    rfl
  have e₁ : (sectionOfLift (cutCells n) gb hgb).IsEquivalentTo (sectionOfLift (cutCells n)
      (SSet.uliftFunctor.map (nerveMap (BoxGrid.toBase n)) ≫ gA) hb').app := by
    obtain ⟨K, h₀, h₁, hK⟩ := isEquivalentTo_pullback_toBase (S := S) hn
      (sectionOfLift (cutCells n) gb hgb)
      (sectionOfLift (nerveMap (cutGamma n)) gA hgA) hs hsmall
    exact ⟨K, h₀, h₁, hK⟩
  have e₂ := (Rectification.isEquivalentTo_sectionOfLift_iff hq hgb hb').1 e₁
  rw [Category.assoc] at e₂
  exact e₂.symm_of_nerve.trans_of_nerve hb

end FactorizationHomology.Iterated
