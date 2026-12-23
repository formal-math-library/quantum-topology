/-
Relabellings and second moves of a switched pair.
-/
import Canon.Bridge.Proofs.BarNatan.CarriedCrossing.PairTwin
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.MovieSegments
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.Relabel
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.SecondMove
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.StepMatrices

/-!
# Relabellings and second moves are pair twins

Relabellings that commute with twins have pair twin maps, and so have a second move that adds a
switched pair to twins without switched crossings, and its retraction.

## Main results

* `LinkHomology.Twin.isPairTwinMap_relabel`;
* `LinkHomology.Twin.IsTwoStep.isPairTwinMap`, `LinkHomology.Twin.IsTwoStep.isPairTwinMap_retract`.
-/

noncomputable section

namespace Canon.LinkHomology.Twin

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Finset
open VirtualTangleDiagram (ofLinkDiagram)

variable {D D' E E' : LinkDiagram}

/-- Relabellings that commute with twins have pair twin maps. -/
theorem isPairTwinMap_relabel (τ : Twin D D') (τ' : Twin E E') (M : D.Relabelling E)
    (M' : D'.Relabelling E') (hc : ∀ c, τ'.crossing (M.crossing c) = M'.crossing (τ.crossing c))
    (harc : τ'.arc = τ.arc.map M.crossing.toEmbedding)
    (hodd : ∀ c ∈ τ.arc, τ'.odd (M.crossing c) = τ.odd c)
    (hp : ∀ p, τ'.point (M.point p) = M'.point (τ.point p))
    {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
    {hE : (ofLinkDiagram E).IsPlanar} {hE' : (ofLinkDiagram E').IsPlanar} :
    IsPairTwinMap τ τ' ℤ (MovieStep.relabelEntry ℤ hD hE M : allStates ℤ hD ⟶ allStates ℤ hE)
      (MovieStep.relabelEntry ℤ hD' hE' M') := by
  classical
  have himage : ∀ B, τ'.switchedHeight (B.image M.crossing) = τ.switchedHeight B := fun B => by
    rw [switchedHeight, switchedHeight, harc, Finset.map_eq_image, Finset.filter_image]
    simp only [Equiv.coe_toEmbedding, M.isPositive_eq]
    rw [← Finset.image_inter _ _ M.crossing.injective,
      card_image_of_injective _ M.crossing.injective,
      card_image_of_injective _ M.crossing.injective]
  have hstate : ∀ B, τ'.state (B.image M.crossing) = (τ.state B).image M'.crossing := fun B => by
    simp only [state_apply, harc, Finset.map_eq_image, Equiv.coe_toEmbedding,
      ← image_symmDiff _ _ M.crossing.injective, Finset.image_image]
    exact Finset.image_congr fun c _ => hc c
  refine .of_isTwinMap (isTwinMap_relabel τ τ' M M' hc harc hodd hp)
    (MovieStep.hasMatrix_relabel M).1 (MovieStep.hasMatrix_relabel M').1 ?_
    (fun B C h => if_neg fun e : C = B.image M.crossing => h (by rw [e, himage])) fun B C h =>
      if_neg fun e => h (by rw [τ'.state.injective (e.trans (hstate B).symm), himage])
  rw [harc, Finset.map_eq_image, Finset.filter_image]
  simp only [Equiv.coe_toEmbedding, M.isPositive_eq]
  rw [card_image_of_injective _ M.crossing.injective, numNegative_eq_of_relabelling M]

namespace IsTwoStep

variable {τ : Twin D D'} {τ' : Twin E E'} {M : ReidemeisterTwoData D E}
  {M' : ReidemeisterTwoData D' E'} (h : IsTwoStep τ τ' M M') (hτ : τ.arc = ∅)
  {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  {hE : (ofLinkDiagram E).IsPlanar} {hE' : (ofLinkDiagram E').IsPlanar}
include h hτ

/-- Without switched crossings before, both states over a state are balanced. -/
theorem switchedHeight_insert (B : Finset (Fin D.numCrossings)) {x : Fin E.numCrossings}
    (hx : x = M.crossingA ∨ x = M.crossingB) :
    τ'.switchedHeight (insert x (B.image M.old)) = τ.switchedHeight B := by
  have hbal : τ.IsBalanced B := by simp [IsBalanced, hτ]
  rw [switchedHeight_eq_zero.2 hbal,
    switchedHeight_eq_zero.2 ((h.isBalanced_insert_iff B hx).2 hbal)]

/-- The negative crossings off the pair are those of the diagram without it. -/
theorem numNegative_sub :
    (E.numNegative : ℤ) - (τ'.arc.filter fun c => E.isPositive c = false).card =
      D.numNegative - (τ.arc.filter fun c => D.isPositive c = false).card := by
  have harc : τ'.arc = {M.crossingA, M.crossingB} := by simp [h.arc_eq, hτ]
  have hpair : (τ'.arc.filter fun c => E.isPositive c = false).card = 1 := by
    have hsign : E.isPositive M.crossingB = !E.isPositive M.crossingA :=
      E.isPositive_of_isBigon M.isBigon
    cases hA : E.isPositive M.crossingA <;>
      simp [harc, Finset.filter_insert, Finset.filter_singleton, hsign, hA]
  rw [hτ, hpair, M.numCrossings_signs.2]
  simp

/-- The maps of twin second moves that add the pair are pair twins. -/
theorem isPairTwinMap :
    IsPairTwinMap τ τ' ℤ (M.formalEntry ℤ hD hE : allStates ℤ hD ⟶ allStates ℤ hE)
      (M'.formalEntry ℤ hD' hE') :=
  .of_isTwinMap h.isTwinMap (M.hasMatrix_move hD hE).1 (M'.hasMatrix_move hD' hE').1
    (h.numNegative_sub hτ)
    (fun B C hne => by
      refine (if_neg ?_).trans (if_neg ?_) <;> rintro rfl
      exacts [hne (h.switchedHeight_insert hτ B (.inr rfl)),
        hne (h.switchedHeight_insert hτ B (.inl rfl))])
    fun B C hne => by
      refine (if_neg fun e => hne ?_).trans (if_neg fun e => hne ?_)
      · rw [τ'.state.injective (e.trans (h.state_straight B).symm)]
        exact h.switchedHeight_insert hτ B (.inr rfl)
      · rw [τ'.state.injective (e.trans (h.state_small B).symm)]
        exact h.switchedHeight_insert hτ B (.inl rfl)

/-- The retractions of twin second moves that remove the pair are pair twins. -/
theorem isPairTwinMap_retract :
    IsPairTwinMap τ' τ ℤ (M.retractEntry ℤ hD hE : allStates ℤ hE ⟶ allStates ℤ hD)
      (M'.retractEntry ℤ hD' hE') :=
  .of_isTwinMap h.isTwinMap_retract (M.hasMatrix_unmove hD hE).1
    (M'.hasMatrix_unmove hD' hE').1 (h.numNegative_sub hτ).symm
    (fun C B hne => by
      refine (if_neg ?_).trans (if_neg ?_) <;> rintro rfl
      exacts [hne (h.switchedHeight_insert hτ B (.inr rfl)).symm,
        hne (h.switchedHeight_insert hτ B (.inl rfl)).symm])
    fun C B hne => by
      refine (if_neg fun e => hne ?_).trans (if_neg fun e => hne ?_)
      · rw [τ'.state.injective (e.trans (h.state_straight B).symm)]
        exact (h.switchedHeight_insert hτ B (.inr rfl)).symm
      · rw [τ'.state.injective (e.trans (h.state_small B).symm)]
        exact (h.switchedHeight_insert hτ B (.inl rfl)).symm

end IsTwoStep

end Canon.LinkHomology.Twin

end
