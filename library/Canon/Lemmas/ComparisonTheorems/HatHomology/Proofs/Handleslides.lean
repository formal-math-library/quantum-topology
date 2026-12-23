/-
Lemmas only: handleslides of marked diagrams give partners.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.IsotopyPartners
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.ThinSlide

/-!
# Handleslides and partners

A handleslide between admissible diagrams with marks off the circles is made of isotopies and one
thin slide, up to the interchange of the families.  Each gives partners, so the two diagrams are
partners of each other.

## Main results

* `ComparisonTheorems.HatHomology.arePartners_of_isHandleslide`: handleslides of marked diagrams.
-/

open Set FloerAnalysis

namespace ComparisonTheorems.HatHomology

/-- **Filtered marked diagrams that differ by a handleslide are partners of each other.** -/
theorem arePartners_of_isHandleslide {P Q : BP.MarkedDiagram} (hP : BP.IsFiltered P)
    (hQ : BP.IsFiltered Q)
    (h : PointedDiagram.IsHandleslide P.1 (P.2 : Set P.1.Surface) Q.1 (Q.2 : Set Q.1.Surface)) :
    ArePartners P Q :=
  have hoff : ∀ {P : BP.MarkedDiagram}, BP.IsFiltered P →
      ∀ p ∈ P.2, ∀ i, p ∉ range (P.1.lower i) ∪ range (P.1.upper i) := fun hP _ hp i hm =>
    BP.notMem_circleSet_of_vanishesOnPeriodic hP.2 hp
      (hm.imp (fun h => mem_iUnion.2 ⟨i, h⟩) fun h => mem_iUnion.2 ⟨i, h⟩)
  (rel_of_isHandleslide isMoveRelation_areAdmissiblePartners
    (isMoveRelation_areAdmissiblePartners.of_isIsotopic isStepInvariant_areAdmissiblePartners)
    isThinSlideInvariant_areAdmissiblePartners (hoff hP) (hoff hQ) hP.1 hQ.1 h).arePartners

end ComparisonTheorems.HatHomology
