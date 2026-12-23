/-
Lemmas only: the moves of filtered marked diagrams give partners.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Chains.Numbered
import Canon.Lemmas.ComparisonTheorems.HatHomology.Chains.Vanishing
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.Handleslides
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.ModelPartners
import Canon.Lemmas.FloerAnalysis.Stab.Proofs.StabilisationRelation

/-!
# Moves and partners

Marked diagrams are filtered when they are admissible and the sum over the marks vanishes on the
periodic domains.  Filtered diagrams with as many marks as basepoints that differ by a move are
partners for each other.  A stabilisation is reached from the model at a point of the region of a
basepoint by diffeomorphisms and pairs of handleslides (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, Theorem 10.1).

## Main results

* `ComparisonTheorems.HatHomology.arePartners_of_isStabilisation`: stabilisations.
* `ComparisonTheorems.HatHomology.arePartners_of_isMove`: all moves.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.BP FloerAnalysis.Stab PointedDiagram
open FarFloer.Signs (toBasedDiagram)
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.HatHomology

/-- A move of a filtered diagram with as many marks as basepoints to an admissible diagram leads to
a filtered one with as many marks as basepoints. -/
private theorem isFiltered_of_isMove {P Q : BP.MarkedDiagram}
    (hP : IsFiltered P ∧ P.2.card = P.1.k) (hQ : Q.1.IsAdmissible)
    (h : IsMove P.1 (P.2 : Set P.1.Surface) Q.1 (Q.2 : Set Q.1.Surface)) :
    IsFiltered Q ∧ Q.2.card = Q.1.k :=
  ⟨⟨hQ, vanishesOnPeriodic_of_moveStep h hP.1.2⟩, card_eq_of_moveSteps hP.2 (.single h)⟩

/-- Diffeomorphic filtered diagrams are partners of each other. -/
theorem arePartners_of_areDiffeomorphic {P Q : BP.MarkedDiagram} (hP : IsFiltered P)
    (hQ : IsFiltered Q)
    (h : AreDiffeomorphic P.1 (P.2 : Set P.1.Surface) Q.1 (Q.2 : Set Q.1.Surface)) :
    ArePartners P Q := by
  obtain ⟨e, he, hz⟩ := h
  exact hasPartners_of_isPointedDiffeomorphism (P := ⟨toBasedDiagram P.1, P.2⟩)
    (Q := ⟨toBasedDiagram Q.1, Q.2⟩) e hP.1 hQ.1 he
    (Finset.coe_injective ((Finset.coe_map _ _).trans hz))
    fun _ hp => notMem_circleSet_of_vanishesOnPeriodic hP.2 hp

/-- **Every stabilisation** of a filtered diagram with as many marks as basepoints is a partner of
it. -/
theorem arePartners_of_isStabilisation {P Q : BP.MarkedDiagram} (hk : P.2.card = P.1.k)
    (hP : IsFiltered P)
    (h : IsStabilisation P.1 (P.2 : Set P.1.Surface) Q.1 (Q.2 : Set Q.1.Surface)) :
    ArePartners P Q :=
  FollowsSlides.of_isStabilisation (R := ArePartners)
    (Good := fun P => IsFiltered P ∧ P.2.card = P.1.k)
    { isAdmissible := fun hP => hP.1.1
      notMem := fun hP => hP.1.notMem_range
      of_stabilisation := fun hP hS =>
        isFiltered_of_isMove hP (hS.isAdmissible hP.1.1) (.inr (.inr (.inr (.inl hS))))
      of_handleslide := fun hP hQ _ hS => isFiltered_of_isMove hP hQ (.inr (.inr (.inl hS)))
      symm := ArePartners.symm
      trans := ArePartners.trans
      diffeomorphic := fun hP hQ h => arePartners_of_areDiffeomorphic hP.1 hQ.1 h
      handleslide := fun hP hQ h => arePartners_of_isHandleslide hP.1 hQ.1 h } ⟨hP, hk⟩
    (fun _ hc hdis _ hzd hreg hz₁ _ => hasPartners_model (hc := hc) (hdis := hdis) hP.1 hreg hz₁
      hzd (fun _ hp => notMem_circleSet_of_vanishesOnPeriodic hP.2 hp) hk) h

/-- **All moves** between filtered diagrams with as many marks as basepoints give partners. -/
theorem arePartners_of_isMove {P Q : BP.MarkedDiagram} (hk : P.2.card = P.1.k)
    (hP : IsFiltered P) (hQ : IsFiltered Q)
    (h : IsMove P.1 (P.2 : Set P.1.Surface) Q.1 (Q.2 : Set Q.1.Surface)) : ArePartners P Q := by
  have hkQ : Q.2.card = Q.1.k := card_eq_of_moveSteps hk (.single h)
  rcases h with h | h | h | h | h
  · exact arePartners_of_areDiffeomorphic hP hQ h
  · exact arePartners_of_isIsotopic hP hQ h
  · exact arePartners_of_isHandleslide hP hQ h
  · exact arePartners_of_isStabilisation hk hP h
  · exact (arePartners_of_isStabilisation hkQ hQ h).symm

end ComparisonTheorems.HatHomology

end
