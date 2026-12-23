import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.Edges
import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.Renumber
import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.Sections
import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.Transfer
import Canon.Bridge.Proofs.InfinityCat.Powers.Fibrations
import Canon.Bridge.Proofs.InfinityCat.Rectification.SectionEdges
import Canon.Bridge.Proofs.InfinityCat.Rectification.SectionMap
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Sections
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# Algebras with compatible multiplications as sections on multi-simplices

An algebra with compatible multiplications in the pullback along the cut functor lifts to a
section of the straightened diagram on multi-simplices, which is an iterated algebra.

## Main results

* `FactorizationHomology.Iterated.exists_enAlgebra_of_isDeltaAlg`
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat
open InfinityCat.Rectification (segalNerve elements elementsBase elementsToTotal sectionOfLift)
open Canon (MultiSimplex SegalGamma NerveSection EnAlgebra)
open Canon.DiscAlgebra (labelledSection)

noncomputable section

namespace FactorizationHomology.Iterated

variable {n : ℕ}

/-- The chains of multi-simplices as chains of `Δⁿ`. -/
def toNDelta (n : ℕ) :
    SSet.uliftFunctor.{u, 0}.obj (nerve (MultiSimplex n)ᵒᵖ) ⟶ NDelta.{u} n where
  app _ := ↾fun x => x.down ⋙
    ({ obj := fun a => DeltaN.of.{u} a, map := fun f => f } : MultiSimplex n ⥤ DeltaN.{u} n).op
  naturality _ _ _ := rfl

theorem toNDelta_cut (n : ℕ) :
    toNDelta.{u} n ≫ NDelta.cut n = SSet.uliftFunctor.map (nerveMap (cutGamma n)) ≫ segalNerve :=
  rfl

/-- Every section over tuples of edges is the reading of a section on multi-simplices, which
inverts the edges that it inverts. -/
theorem exists_labelledSection_eq {S : Canon.SymmetricMonoidalQuasicategory.{u}}
    (a : NerveSection (nerveMap (SegalGamma.ofSimplices n)) S.diagram) :
    ∃ s, labelledSection s = a ∧ ∀ e,
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (a.app (m := op ⦋1⦌) e)) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) e)) :=
  ⟨(NerveSection.toComp (q := nerveMap (𝟭 (MultiSimplex n)ᵒᵖ))
      (G₀ := SegalGamma.ofSimplices n) a).push (inv (S.oneLabel n)),
    NerveSection.ext (funext fun m ↦ funext fun x ↦ ConcreteCategory.congr_hom (NatTrans.congr_app
      (NatTrans.congr_app (IsIso.inv_hom_id (S.oneLabel n)) _) m) (a.app x)),
    fun _ h ↦ SSet.isEquivalenceEdge_mk'_app h _⟩

variable {V C : SSet.{u}} {q : V ⟶ NFin.{u}} {p : C ⟶ NDelta.{u} n} {t : C ⟶ V}

/-- An algebra with compatible multiplications is the lift of an iterated algebra. -/
theorem exists_enAlgebra_of_isDeltaAlg (hq : IsSymmetricMonoidal q) (ht : IsCutPullback q p t)
    {A : NDelta.{u} n ⟶ C} (hA : IsDeltaAlg (𝟙 (NDelta.{u} n)) p A) :
    ∃ (g : SSet.uliftFunctor.{u, 0}.obj (nerve (MultiSimplex n)ᵒᵖ) ⟶ elements q)
      (hg : g ≫ elementsBase q =
        SSet.uliftFunctor.map (nerveMap (cutGamma n)) ≫ segalNerve)
      (B : EnAlgebra (((Rectification.symmetricMonoidal hq).gridDiagram n).obj (SegalGamma.mk 1))),
      g ≫ elementsToTotal q = toNDelta n ≫ A ≫ t ∧
        NerveSection.reindex (b := nerveMap (𝟭 (MultiSimplex n)ᵒᵖ)) (cutGammaIso n).inv
          (sectionOfLift (nerveMap (cutGamma n)) g hg) = labelledSection B.1 := by
  let S := Rectification.symmetricMonoidal hq
  obtain ⟨g, hgt⟩ := Rectification.exists_liftTotal hq (toNDelta n ≫ A ≫ t)
  have hg : g ≫ elementsBase q = SSet.uliftFunctor.map (nerveMap (cutGamma n)) ≫ segalNerve := by
    rw [Rectification.lift_elementsBase hgt, Category.assoc, Category.assoc, ht.w,
      ← Category.assoc A, hA.1, Category.id_comp, toNDelta_cut]
  let a : NerveSection (nerveMap (SegalGamma.ofSimplices n)) S.diagram :=
    NerveSection.reindex (b := nerveMap (𝟭 (MultiSimplex n)ᵒᵖ)) (cutGammaIso n).inv
      (sectionOfLift (nerveMap (cutGamma n)) g hg)
  obtain ⟨s, hs, hedge⟩ := exists_labelledSection_eq a
  have hin : s.PreservesCocartesian (MultiSimplex.inert n) := fun e _ he ↦ by
    refine hedge e (SSet.isEquivalenceEdge_mk'_app
      ((Rectification.isEquivalenceEdge_sectionOfLift_iff hq hg e).2 ?_) _)
    rw [hgt]
    exact (hA.2 ((toNDelta n).app _ ⟨e⟩) (isCoCartesianEdge_id _)
      ((DeltaN.isInert_iff_multiSimplex _).2 he)).app_of_isPullback ht hq.isCoCartesianFibration
  exact ⟨g, hg, ⟨s, hin⟩, hgt, hs.symm⟩

end FactorizationHomology.Iterated
