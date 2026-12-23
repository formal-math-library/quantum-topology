import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.PartEdges
import Canon.Bridge.Proofs.InfinityCat.EquivalenceExtension.Extension
import Canon.Bridge.Proofs.InfinityCat.Rectification.SectionMap
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.MappingSimplexFinalUlift

/-!
# From little discs to little cubes

An algebra over little discs is, up to equivalence, the restriction of a map on the families of
single cubes and balls, which sends the projections of cubes to coCartesian edges.

## Main results

* `FactorizationHomology.Iterated.exists_partMap_of_discAlgebra`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat
open InfinityCat.Rectification (segalNerve elements elementsBase elementsToTotal sectionOfLift
  upSimplex)
open Canon (LittleDiscs SegalGamma NerveSection DiscAlgebra)

universe u

noncomputable section

namespace SSet

/-- An equivalence stays one in a larger universe. -/
theorem isEquivalenceEdge_uliftFunctor {X : SSet.{0}} {e : X _⦋1⦌}
    (h : IsEquivalenceEdge_o (Edge.mk' e)) :
    IsEquivalenceEdge_o (Edge.mk' (X := uliftFunctor.{u, 0}.obj X) ⟨e⟩) := by
  obtain ⟨J⟩ := h
  exact ⟨{ inv := Edge.mk ⟨J.inv.edge⟩ (congrArg ULift.up J.inv.src_eq)
            (congrArg ULift.up J.inv.tgt_eq)
           homInvId := Edge.CompStruct.mk ⟨J.homInvId.simplex⟩ (congrArg ULift.up J.homInvId.d₂)
            (congrArg ULift.up J.homInvId.d₀) (congrArg ULift.up J.homInvId.d₁)
           invHomId := Edge.CompStruct.mk ⟨J.invHomId.simplex⟩ (congrArg ULift.up J.invHomId.d₂)
            (congrArg ULift.up J.invHomId.d₀) (congrArg ULift.up J.invHomId.d₁) }⟩

end SSet

namespace Canon.NerveSection

variable {I : Type} [SmallCategory I] {X : SSet.{0}} {p p' : X ⟶ nerve I} {F : I ⥤ SSet.{u}}

/-- A section read over an equal map has the same values and inverts the same edges. -/
theorem exists_heq_of_eq (h : p = p') (s : NerveSection p F) :
    ∃ t : NerveSection p' F, (∀ {m} (x : X.obj m), t.app x ≍ s.app x) ∧
      ∀ x : X _⦋1⦌, SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) x)) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app (m := op ⦋1⦌) x)) := by
  subst h
  exact ⟨s, fun _ ↦ HEq.rfl, fun _ hx ↦ hx⟩

end Canon.NerveSection

namespace FactorizationHomology.Iterated

variable {n : ℕ} {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- A lift inverts the equivalences of its source. -/
theorem isEquivalenceEdge_sectionOfLift_of_isEquivalenceEdge (hq : IsSymmetricMonoidal q)
    {g : SSet.uliftFunctor.{u, 0}.obj (ballsPart n : SSet.{0}) ⟶ elements q}
    (hg : g ≫ elementsBase q = SSet.uliftFunctor.map (partToGamma n) ≫ segalNerve)
    {x : (ballsPart n : SSet.{0}) _⦋1⦌} (hx : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' x)) :
    SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' ((sectionOfLift (partToGamma n) g hg).app (m := op ⦋1⦌) x)) := by
  refine (Rectification.isEquivalenceEdge_sectionOfLift_iff hq hg x).2 ?_
  have : SSet.InnerFibration (show V ⟶ nerve FinPtd.{u} from q) := hq.isCoCartesianFibration.1
  exact isCoCartesianEdge_of_isEquivalenceEdge (q := q) hq.isCoCartesianFibration.1
    (SSet.isEquivalenceEdge_mk'_app (SSet.isEquivalenceEdge_uliftFunctor hx)
      (g ≫ elementsToTotal q))

/-- An algebra over little discs is, up to equivalence, the restriction of a lift on the families
of single cubes and balls, which sends the projections of cubes to coCartesian edges. -/
theorem exists_partMap_of_discAlgebra (hq : IsSymmetricMonoidal q)
    (D : DiscAlgebra n (Rectification.symmetricMonoidal hq)) :
    ∃ (g : SSet.uliftFunctor.{u, 0}.obj (ballsPart n : SSet.{0}) ⟶ elements q)
      (hg : g ≫ elementsBase q = SSet.uliftFunctor.map (partToGamma n) ≫ segalNerve)
      (t : NerveSection (discsToPart n ≫ partToGamma n)
        (Rectification.symmetricMonoidal hq).diagram),
      (∀ {m} (x : (LittleDiscs.nerve n).obj m), t.app x ≍ D.toSection.app x) ∧
      t.IsEquivalentTo ((sectionOfLift (partToGamma n) g hg).pullback (discsToPart n)).app ∧
      ∀ {k m : ℕ} {e : Fin m → Fin k} (he : Function.Injective e),
        IsCoCartesianEdge q ((SSet.uliftFunctor.map (cubesToPart n) ≫ g ≫ elementsToTotal q).app _
          (upSimplex (CubeCollage.projEdge n he))) := by
  let S := Rectification.symmetricMonoidal hq
  have hF : ∀ c, SSet.Quasicategory (S.diagram.obj c) := fun c ↦ S.isQuasicategory c
  obtain ⟨t, ht, htedge⟩ :=
    NerveSection.exists_heq_of_eq discsToPart_partToGamma.symm D.toSection
  obtain ⟨G, hG⟩ := NerveSection.exists_isEquivalentTo_pullback (partToGamma n)
    isHomEquivalence_discsToPart isEssentiallySurjective_discsToPart t
  obtain ⟨g, hg, hgG⟩ := Rectification.exists_lift_isEquivalentTo hq (partToGamma n) G
  have htg : t.IsEquivalentTo
      ((sectionOfLift (partToGamma n) g hg).pullback (discsToPart n)).app :=
    hG.trans hF ((hgG.symm hF).pullback (discsToPart n))
  refine ⟨g, hg, t, ht, htg, fun he ↦ ?_⟩
  refine (Rectification.isEquivalenceEdge_sectionOfLift_iff hq hg
    ((cubesToPart n).app _ (CubeCollage.projEdge n he))).1 ?_
  refine isEquivalenceEdge_partProj_cubes he _ hF
    (fun x hx ↦ isEquivalenceEdge_sectionOfLift_of_isEquivalenceEdge hq hg hx) fun x hx ↦ ?_
  exact (htg.symm hF).isEquivalenceEdge_app hF x (htedge x (D.inert x hx))

end FactorizationHomology.Iterated
