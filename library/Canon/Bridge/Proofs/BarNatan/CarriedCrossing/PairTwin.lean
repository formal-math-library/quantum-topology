/-
Twin maps for a pair of switched crossings.
-/
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.Twin

/-!
# Twins along a switched pair

In an exchange of two parallels and in the opposite exchange one pair of crossings is switched.
Two maps between such twins are pair twins if the one does not lower the height on the switched
crossings, the other does not raise it, read in the places of the first, and on balanced states
they agree up to one sign and the gauges.  Pair twins compose, and between diagrams without
switched crossings they are equal up to sign.

## Main definitions

* `LinkHomology.Twin.switchedHeight`, `LinkHomology.Twin.IsPairTwinMap`.

## Main results

* `LinkHomology.Twin.IsPairTwinMap.comp`;
* `LinkHomology.Twin.IsPairTwinMap.of_isTwinMap`;
* `LinkHomology.Twin.IsPairTwinMap.eq_or_eq_neg`.
-/

noncomputable section

namespace Canon.LinkHomology.Twin

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Finset
open VirtualTangleDiagram (ofLinkDiagram)

variable {D D' E E' H H' : LinkDiagram} {τ : Twin D D'} {τ' : Twin E E'} {τ'' : Twin H H'}

/-- The number of `1`-smoothed switched crossings, less that of negative ones: zero exactly on the
balanced states. -/
def switchedHeight (τ : Twin D D') (B : Finset (Fin D.numCrossings)) : ℤ :=
  ((B ∩ τ.arc).card : ℤ) - (τ.arc.filter fun c => D.isPositive c = false).card

theorem switchedHeight_eq_zero {B : Finset (Fin D.numCrossings)} :
    τ.switchedHeight B = 0 ↔ τ.IsBalanced B := by
  rw [switchedHeight, IsBalanced, sub_eq_zero, Nat.cast_inj]

variable {k : Type*} [CommRing k] {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar} {hE : (ofLinkDiagram E).IsPlanar}
  {hE' : (ofLinkDiagram E').IsPlanar} {hH : (ofLinkDiagram H).IsPlanar}
  {hH' : (ofLinkDiagram H').IsPlanar}

/-- The matrices `F` and `F'` are pair twins: `F` does not lower the height on the switched
crossings, `F'` does not raise it, and between balanced states they agree up to sign and gauge. -/
structure IsPairTwinMap (τ : Twin D D') (τ' : Twin E E') (k : Type*) [CommRing k]
    {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
    {hE : (ofLinkDiagram E).IsPlanar} {hE' : (ofLinkDiagram E').IsPlanar}
    (F : allStates k hD ⟶ allStates k hE) (F' : allStates k hD' ⟶ allStates k hE') : Prop where
  /-- The first map does not lower the height. -/
  eq_zero : ∀ B C, τ'.switchedHeight C < τ.switchedHeight B → F B C = 0
  /-- The second does not raise it. -/
  eq_zero' : ∀ B C, τ.switchedHeight B < τ'.switchedHeight C →
    F' (τ.state B) (τ'.state C) = 0
  /-- Between balanced states they agree. -/
  agrees : ∃ ε : ℤˣ, ∀ B C, τ.IsBalanced B → τ'.IsBalanced C →
    (τ.cylinder k (hD := hD) (hD' := hD') B ≫ F' (τ.state B) (τ'.state C) :
        StateHom k hD hE' B (τ'.state C)) =
      (((ε : ℤ) : k) * τ.sign τ' k B C) •
        (F B C ≫ τ'.cylinder k (hD := hE) (hD' := hE') C : StateHom k hD hE' B (τ'.state C))

/-- Pair twins compose. -/
theorem IsPairTwinMap.comp {F : allStates k hD ⟶ allStates k hE}
    {F' : allStates k hD' ⟶ allStates k hE'} {G : allStates k hE ⟶ allStates k hH}
    {G' : allStates k hE' ⟶ allStates k hH'} (hF : IsPairTwinMap τ τ' k F F')
    (hG : IsPairTwinMap τ' τ'' k G G') : IsPairTwinMap τ τ'' k (F ≫ G) (F' ≫ G') := by
  classical
  obtain ⟨ε, hε⟩ := hF.agrees
  obtain ⟨η, hη⟩ := hG.agrees
  refine ⟨fun B C h => ?_, fun B C h => ?_, ε * η, fun B C hB hC => ?_⟩
  · refine (Mat_.comp_apply F G B C).trans (Finset.sum_eq_zero fun A _ => ?_)
    by_cases hA : τ'.switchedHeight A < τ.switchedHeight B
    · rw [hF.eq_zero B A hA]; exact Limits.zero_comp
    · rw [hG.eq_zero A C (h.trans_le (not_lt.1 hA))]; exact Limits.comp_zero
  · refine (Mat_.comp_apply F' G' _ _).trans (Finset.sum_eq_zero fun A' _ => ?_)
    obtain ⟨A, rfl⟩ := τ'.state.surjective A'
    by_cases hA : τ.switchedHeight B < τ'.switchedHeight A
    · rw [hF.eq_zero' B A hA]; exact Limits.zero_comp
    · rw [hG.eq_zero' A C ((not_lt.1 hA).trans_lt h)]; exact Limits.comp_zero
  have e : (F ≫ G) B C = (∑ A : Finset (Fin E.numCrossings),
      (F B A ≫ G A C : StateHom k hD hH B C)) := Mat_.comp_apply F G B C
  have e' : (F' ≫ G') (τ.state B) (τ''.state C) = (∑ A : Finset (Fin E'.numCrossings),
      (F' (τ.state B) A ≫ G' A (τ''.state C) :
        StateHom k hD' hH' (τ.state B) (τ''.state C))) := Mat_.comp_apply F' G' _ _
  rw [e, e', ← Equiv.sum_comp τ'.state, Preadditive.comp_sum, Preadditive.sum_comp,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hb := switchedHeight_eq_zero.2 hB
  have hc := switchedHeight_eq_zero.2 hC
  rcases lt_trichotomy (τ'.switchedHeight A) 0 with hA | hA | hA
  · rw [hF.eq_zero B A (hb ▸ hA), hG.eq_zero' A C (hc ▸ hA)]
    simp
  · have hA' := switchedHeight_eq_zero.1 hA
    rw [← Category.assoc, hε B A hB hA', Linear.smul_comp, Category.assoc, hη A C hA' hC,
      Linear.comp_smul, smul_smul, Category.assoc, ← sign_mul_sign (τ' := τ') B A C]
    congr 1
    push_cast
    exact mul_mul_mul_comm _ _ _ _
  · rw [hF.eq_zero' B A (hb ▸ hA), hG.eq_zero A C (hc ▸ hA)]
    simp

/-- A balanced state and its twin have one degree. -/
theorem IsBalanced.stateDegree_state {B : Finset (Fin D.numCrossings)} (h : τ.IsBalanced B) :
    (ofLinkDiagram D').stateDegree (τ.state B) = (ofLinkDiagram D).stateDegree B := by
  show ((τ.state B).card : ℤ) - D'.numNegative = (B.card : ℤ) - D.numNegative
  have hcard : (τ.state B).card = (B \ τ.arc).card + (τ.arc \ B).card := by
    rw [state_apply, Finset.card_map,
      show symmDiff B τ.arc = (B \ τ.arc) ∪ (τ.arc \ B) from symmDiff_def B τ.arc,
      Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have hneg : D'.numNegative =
      ((univ.filter fun c => D.isPositive c = false) \ τ.arc).card +
        (τ.arc.filter fun c => D.isPositive c = true).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun c h₁ h₂ =>
      (Finset.mem_sdiff.1 h₁).2 (Finset.mem_filter.1 h₂).1)]
    refine (Finset.card_equiv τ.crossing fun c => ?_).symm
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      τ.isPositive_crossing]
    by_cases hc : c ∈ τ.arc <;> simp [hc]
  have hsplit : D.numNegative =
      ((univ.filter fun c => D.isPositive c = false) \ τ.arc).card +
        (τ.arc.filter fun c => D.isPositive c = false).card := by
    rw [show D.numNegative = (univ.filter fun c => D.isPositive c = false).card from rfl,
      ← Finset.card_sdiff_add_card_inter (univ.filter fun c => D.isPositive c = false) τ.arc]
    congr 2
    ext c
    simp [and_comm]
  have hB : (B ∩ τ.arc).card = (τ.arc.filter fun c => D.isPositive c = false).card := h
  have hpos := Finset.card_filter_add_card_filter_not (s := τ.arc) fun c => D.isPositive c = false
  simp only [Bool.not_eq_false] at hpos
  have eB := Finset.card_sdiff_add_card_inter B τ.arc
  have eA := Finset.card_sdiff_add_card_inter τ.arc B
  rw [Finset.inter_comm τ.arc B] at eA
  omega

/-- Twins that keep the height on the switched crossings, between diagrams with as many negative
crossings off them, are pair twins. -/
theorem IsPairTwinMap.of_isTwinMap {F : allStates k hD ⟶ allStates k hE}
    {F' : allStates k hD' ⟶ allStates k hE'} (h : IsTwinMap τ τ' k F F')
    (hF : IsDegreeZero k hD hE F) (hF' : IsDegreeZero k hD' hE' F')
    (hn : (E.numNegative : ℤ) - (τ'.arc.filter fun c => E.isPositive c = false).card =
      D.numNegative - (τ.arc.filter fun c => D.isPositive c = false).card)
    (hh : ∀ B C, τ'.switchedHeight C ≠ τ.switchedHeight B → F B C = 0)
    (hh' : ∀ B C, τ'.switchedHeight C ≠ τ.switchedHeight B →
      F' (τ.state B) (τ'.state C) = 0) : IsPairTwinMap τ τ' k F F' := by
  obtain ⟨ε, hε⟩ := h.agrees
  refine ⟨fun B C hlt => hh B C hlt.ne, fun B C hlt => hh' B C hlt.ne', ε, fun B C hB hC => ?_⟩
  by_cases hd : (ofLinkDiagram E).stateDegree C = (ofLinkDiagram D).stateDegree B
  · refine hε B C hB ?_
    have hd' : (C.card : ℤ) - E.numNegative = (B.card : ℤ) - D.numNegative := hd
    have eB := Finset.card_sdiff_add_card_inter B τ.arc
    have eC := Finset.card_sdiff_add_card_inter C τ'.arc
    have hB' : (B ∩ τ.arc).card = _ := hB
    have hC' : (C ∩ τ'.arc).card = _ := hC
    simp only [restHeight]
    omega
  · have h₀ : F' (τ.state B) (τ'.state C) = 0 := hF' (τ.state B) (τ'.state C) fun e => hd <| by
      rw [← hC.stateDegree_state, ← hB.stateDegree_state]
      exact e.trans (add_zero _)
    rw [h₀, hF B C fun e => hd (e.trans (add_zero _))]
    simp

/-- Chain maps with pair twin entries between diagrams without switched crossings are equal up to
sign. -/
theorem IsPairTwinMap.eq_or_eq_neg {F F' : allStates k hD ⟶ allStates k hE}
    (h : IsPairTwinMap (Twin.refl D) (Twin.refl E) k F F') (hF : IsDegreeZero k hD hE F)
    (hF' : IsDegreeZero k hD hE F')
    (hn : (ofLinkDiagram E).numNegative = (ofLinkDiagram D).numNegative)
    {φ φ' : (ofLinkDiagram D).bracket k hD ⟶ (ofLinkDiagram E).bracket k hE}
    (hφ : ∀ r B C, chainEntry k hD hE φ r B C = F (layerState B) (layerState C))
    (hφ' : ∀ r B C, chainEntry k hD hE φ' r B C = F' (layerState B) (layerState C)) :
    φ' = φ ∨ φ' = -φ := by
  have hbal : ∀ {A : LinkDiagram} (B : Finset (Fin A.numCrossings)), (Twin.refl A).IsBalanced B :=
    fun B => by simp [IsBalanced, Twin.refl, Finset.inter_empty]
  have key : ∀ {G : allStates k hD ⟶ allStates k hE}, IsDegreeZero k hD hE G →
      ∀ (B : Finset (Fin D.numCrossings)) (C : Finset (Fin E.numCrossings)),
        C.card ≠ B.card → G B C = 0 := fun hG B C hne => hG B C fun e => by
    have e' : (C.card : ℤ) - (ofLinkDiagram E).numNegative =
        (B.card : ℤ) - (ofLinkDiagram D).numNegative + 0 := e
    omega
  obtain ⟨ε, hε⟩ := h.agrees
  refine (IsTwinMap.mk (fun B C hlt => key hF B C ?_) (fun B C hlt => key hF' B C ?_)
    (fun B C _ _ hC => absurd (hbal C) hC) ⟨ε, fun B C hB _ => hε B C hB (hbal C)⟩ :
      IsTwinMap (Twin.refl D) (Twin.refl E) k F F').eq_or_eq_neg hn hφ hφ'
  all_goals
    simp only [restHeight, Twin.arc', Twin.refl, Finset.map_empty, Finset.sdiff_empty] at hlt
    exact hlt.ne

end Canon.LinkHomology.Twin

end
