/-
Third moves with a switched apex are pair twins.
-/
import Canon.Bridge.Proofs.BarNatan.CarriedCrossing.ApexStep

/-!
# Third moves with a switched apex are pair twins

Where a third move keeps the smoothing of its apex its entries pass through one middle state, and
so do those of the switched move of the other configuration, through the state with the same
smoothings: back to it, with a sign, and forth.  The signs differ exactly where the apex is turned,
as the gauges do.  So the two moves have pair twin maps.

## Main results

* `LinkHomology.Twin.IsApexStep.cylinder_comp_mirrorKeptEntry`;
* `LinkHomology.Twin.IsApexStep.exists_isPairTwinMap`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory
open VirtualTangleDiagram (ofLinkDiagram)

namespace ReidemeisterThreeData

variable {D D' : LinkDiagram} (M : ReidemeisterThreeData D D')

/-- The middle state is its own. -/
theorem middle_middle (P : Finset (Fin D.numCrossings)) : M.middle (M.middle P) = M.middle P := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  by_cases hc : M.crossingC ∈ P
  · have e : M.middle P = P := if_pos hc
    rw [e, e]
  · ext x
    simp only [middle, if_neg hc, Finset.mem_insert, Finset.mem_erase]
    simp [hac.symm, hc]
    tauto

/-- States with the `0`-smoothing at `c` that agree away from `a` and `b` have one middle state. -/
theorem middle_eq_middle {S P : Finset (Fin D.numCrossings)} (hS : M.crossingC ∉ S)
    (hP : M.crossingC ∉ P)
    (h : ∀ x, x ≠ M.crossingA → x ≠ M.crossingB → (x ∈ S ↔ x ∈ P)) : M.middle S = M.middle P := by
  ext x
  simp only [middle, if_neg hS, if_neg hP, Finset.mem_insert, Finset.mem_erase]
  by_cases ha : x = M.crossingA
  · simp [ha]
  by_cases hb : x = M.crossingB
  · simp [hb]
  simp [ha, hb, h x ha hb]

/-- A state linked on the left to a middle state has that middle state. -/
theorem middle_eq_of_leftLink {S P : Finset (Fin D.numCrossings)}
    (h : M.leftLink (M.middle P) S ≠ none) : M.middle S = M.middle P := by
  by_cases hc : M.crossingC ∈ M.middle P
  · have e : S = M.middle P := by
      rw [leftLink] at h
      split_ifs at h with h₁ h₂
      exacts [h₁, absurd hc h₂.1, absurd rfl h]
    exact e ▸ M.middle_middle P
  · refine (M.middle_eq_middle ?_ hc fun x => M.mem_of_leftLink h).trans (M.middle_middle P)
    exact fun hS => hc ((M.mem_of_leftLink h M.crossing_ne.2.1.symm
      M.crossing_ne.2.2.symm).1 hS)

/-- Where the kept entry is not zero the source and the target have one middle state. -/
theorem middle_eq_of_rightLink {S P : Finset (Fin D.numCrossings)}
    (h : M.rightLink (M.middle S) (P.image M.samePlace) ≠ none) : M.middle S = M.middle P := by
  obtain ⟨hag, hcc⟩ := M.agreeOutside_of_rightLink h
  replace hcc := M.samePlace_injective.mem_finset_image.symm.trans hcc
  by_cases hc : M.crossingC ∈ S
  · have e : M.middle S = S := if_pos hc
    rw [e] at h ⊢
    simp only [rightLink, if_pos hc] at h
    split_ifs at h with h₁
    · rw [Finset.image_injective M.samePlace_injective h₁]
      exact e.symm
    · exact absurd rfl h
  · refine M.middle_eq_middle hc (fun hP => hc (hcc.1 hP)) fun x ha hb => ?_
    by_cases hxc : x = M.crossingC
    · subst hxc; exact hcc.symm
    · refine ((M.samePlace_injective.mem_finset_image.symm.trans (hag x ?_))).symm
      exact fun k e => by
        fin_cases k
        exacts [ha e.symm, hb e.symm, hxc e.symm]

end ReidemeisterThreeData

namespace Twin.IsApexStep

variable {D D' E E' : LinkDiagram} {τ : Twin D E} {τ' : Twin D' E'}
  {M : ReidemeisterThreeData D D'} {M₂ : ReidemeisterThreeData E.mirror E'.mirror}
  (h : IsApexStep τ τ' M M₂) (k : Type*) [CommRing k]
  {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  {hE : (ofLinkDiagram E).IsPlanar} {hE' : (ofLinkDiagram E').IsPlanar}
include h

omit h in
/-- Read in the mirror images, the middle state before the switched move is that of the move. -/
theorem inverseMiddle_state {o : Fin D.numCrossings → Bool} {o' : Fin D'.numCrossings → Bool}
    (ht : IsThreeStep (τ.mirrorRight o) (τ'.mirrorRight o') M M₂)
    (P : Finset (Fin D.numCrossings)) :
    M₂.inverseMiddle ((τ'.state (P.image M.samePlace))ᶜ : Finset (Fin E'.numCrossings)) =
      ((τ.state (M.middle P))ᶜ : Finset (Fin E.numCrossings)) := by
  have hC' : (τ'.mirrorRight o').state (P.image M.samePlace) =
      ((τ'.state (P.image M.samePlace))ᶜ : Finset (Fin E'.numCrossings)) := mirrorRight_state _
  have hX' : (τ.mirrorRight o).state (M.middle P) =
      ((τ.state (M.middle P))ᶜ : Finset (Fin E.numCrossings)) := mirrorRight_state _
  exact (congrArg M₂.inverseMiddle (hC'.symm.trans (ht.state_image P))).trans
    ((M₂.inverseMiddle_image _).trans ((ht.state_middle P).symm.trans hX'))

omit h in
/-- So the middle state of the switched move stands for that of the move. -/
theorem mirrorSlidMiddle_state {o : Fin D.numCrossings → Bool} {o' : Fin D'.numCrossings → Bool}
    (ht : IsThreeStep (τ.mirrorRight o) (τ'.mirrorRight o') M M₂)
    (P : Finset (Fin D.numCrossings)) :
    M₂.mirrorSlidMiddle (τ'.state (P.image M.samePlace)) = τ.state (M.middle P) :=
  (congrArg (compl : Finset (Fin E.numCrossings) → _) (inverseMiddle_state ht P)).trans
    (compl_compl _)

/-- The kept entries of the switched move are those of the move, negated where the apex is
turned. -/
theorem cylinder_comp_mirrorKeptEntry (S : Finset (Fin D.numCrossings))
    (C : Finset (Fin D'.numCrossings)) :
    (τ.cylinder k S ≫ M₂.mirrorKeptEntry k hE hE' (τ.state S) (τ'.state C) :
        StateHom k hD hE' S (τ'.state C)) =
      (if M.crossingC ∈ S then (1 : k) else -1) •
        (M.keptEntry k hD hD' S C ≫ τ'.cylinder k C) := by
  obtain ⟨o, o', ht⟩ := h.threeStep
  obtain ⟨P, rfl⟩ := M.exists_image_samePlace C
  have hX : M.InSummand (M.middle P) := M.inSummand_middle P
  have hS' : (τ.mirrorRight o).state S = ((τ.state S)ᶜ : Finset (Fin E.numCrossings)) :=
    mirrorRight_state S
  have hC' : (τ'.mirrorRight o').state (P.image M.samePlace) =
      ((τ'.state (P.image M.samePlace))ᶜ : Finset (Fin E'.numCrossings)) := mirrorRight_state _
  have hX' : (τ.mirrorRight o).state (M.middle P) =
      ((τ.state (M.middle P))ᶜ : Finset (Fin E.numCrossings)) := mirrorRight_state _
  have hinv := inverseMiddle_state ht P
  have hmid := mirrorSlidMiddle_state ht P
  have hl := ht.carriedLink_leftLink hX S
  have hr := ht.carriedLink_rightLink hX (P.image M.samePlace)
  rw [hS', hX'] at hl
  rw [hC', hX'] at hr
  have h₁ := hl.of_mirrorRight.flip
  have h₂ := hr.of_mirrorRight
  have hsign : M₂.crossingC ∈ ((τ.state (M.middle P))ᶜ : Finset (Fin E.numCrossings)) ↔
      M.crossingC ∈ M.middle P := hX' ▸ (ht.mem_state_corners (M.middle P)).2.2
  rw [ReidemeisterThreeData.mirrorKeptEntry, hmid, hinv, mirrorEntry_eq_smul]
  have hval : ∀ {inst : Decidable (M₂.crossingC ∈ ((τ.state (M.middle P))ᶜ : Finset (Fin E.numCrossings)))},
      @ite k _ inst 1 (-1) = if M.crossingC ∈ M.middle P then 1 else -1 := by
    intro inst
    by_cases hc : M.crossingC ∈ M.middle P
    · rw [if_pos hc]; exact if_pos (hsign.2 hc)
    · rw [if_neg hc]; exact if_neg fun h' => hc (hsign.1 h')
  erw [hval]
  rw [Linear.smul_comp, smul_smul, Linear.comp_smul, ← Category.assoc,
    cylinder_comp_linkEntry (hD := hD) (hE := hD) (hD' := hE) (hE' := hE) h₁, Category.assoc,
    cylinder_comp_linkEntry (hD := hD) (hE := hD') (hD' := hE) (hE' := hE') h₂, ← Category.assoc,
    ReidemeisterThreeData.keptEntry, Linear.smul_comp, smul_smul]
  by_cases hne : M.leftLink (M.middle P) S = none
  · rw [hne]
    simp only [Option.map_none, linkEntry, Option.elim_none, Limits.zero_comp, smul_zero]
    by_cases hr' : M.rightLink (M.middle S) (P.image M.samePlace) = none
    · rw [hr']
      simp
    · rw [M.middle_eq_of_rightLink hr', hne]
      simp
  have hm : M.middle S = M.middle P := M.middle_eq_of_leftLink hne
  rw [hm, Category.assoc]
  refine congrArg (· • _) ?_
  have hsum := M₂.sum_leftLink (X := ((τ.mirrorRight o).state (M.middle P)))
    (ht.inSummand_state.2 hX) (A := (τ.mirrorRight o).state S) fun e =>
      hne ((ht.carriedLink_leftLink hX S).eq_none_iff.2 e)
  simp only [(τ.mirrorRight o).state.injective.eq_iff] at hsum
  rw [hS', hX'] at hsum
  have hcS : M.crossingC ∈ M.middle P ↔ M.crossingC ∈ S := hm ▸ M.mem_middle
    M.crossing_ne.2.1.symm M.crossing_ne.2.2.symm
  have hcase : S = M.middle P ∨
      M.crossingC ∉ S ∧ M.crossingA ∉ S ∧ S ≠ M.middle P := by
    by_cases e : S = M.middle P
    · exact .inl e
    have hswap : S = M.swapped (M.middle P) ∧ M.crossingC ∉ M.middle P := by
      rw [ReidemeisterThreeData.leftLink, if_neg e] at hne
      split_ifs at hne with h₂
      exacts [⟨h₂.2, h₂.1⟩, absurd rfl hne]
    refine .inr ⟨fun hc => hswap.2 (hcS.2 hc), ?_, e⟩
    rw [hswap.1]
    simp [ReidemeisterThreeData.swapped, M.crossing_ne.1]
  rcases hcase with e | ⟨hc, ha, e⟩
  · rw [if_pos e, add_zero] at hsum
    have hone : M.collapseSign k S = 1 := if_pos (e ▸ hX.imp id fun h => h.1)
    rw [hone, mul_one, if_congr hcS rfl rfl]
    exact (congrArg (_ * ·) (Even.neg_one_pow ⟨_, congrArg (· + _) hsum⟩)).trans (mul_one _)
  · rw [if_neg e] at hsum
    rw [if_neg fun h' => hc (hcS.1 h'), if_neg hc, ReidemeisterThreeData.collapseSign,
      if_neg (by simp [hc, ha])]
    exact congrArg (_ * ·)
      (Odd.neg_one_pow ⟨_, ((congrArg (· + _) hsum).trans (add_right_comm _ _ _)).trans
        (congrArg (· + 1) (two_mul _).symm)⟩)

/-- A state that is its middle state or differs from it at `a` and `b` has its gauge. -/
theorem gauge_eq_middle {Z : Finset (Fin D.numCrossings)}
    (e : Z = M.middle Z ∨ Z = M.swapped (M.middle Z)) : τ.gauge Z = τ.gauge (M.middle Z) := by
  rcases e with e | e
  · rw [← e]
  by_cases hc : M.crossingC ∈ Z
  · rw [show M.middle Z = Z from if_pos hc]
  have hc' : M.crossingC ∉ M.middle Z := fun h' =>
    hc ((M.mem_middle M.crossing_ne.2.1.symm M.crossing_ne.2.2.symm).1 h')
  obtain ⟨ha, hb⟩ := (M.inSummand_middle Z).resolve_left hc'
  conv_lhs => rw [e]
  exact h.gauge_swapped hc' ha hb

/-- A kept entry that is not zero joins states whose gauges differ by the smoothing of the
apex. -/
theorem gauge_keptEntry {S : Finset (Fin D.numCrossings)} {C : Finset (Fin D'.numCrossings)}
    (hne : M.keptEntry k hD hD' S C ≠ 0) :
    τ.gauge S + τ'.gauge C = bit (decide (M.crossingC ∈ S)) := by
  obtain ⟨hl, hr⟩ := M.keptEntry_ne_zero hne
  obtain ⟨P, rfl⟩ := M.exists_image_samePlace C
  have hm := M.middle_eq_of_rightLink hr
  have hcc : M.crossingC ∈ P ↔ M.crossingC ∈ S :=
    M.samePlace_injective.mem_finset_image.symm.trans (M.agreeOutside_of_rightLink hr).2
  rw [h.gauge_image, h.gauge_eq_middle (M.eq_middle_of_leftLink hl),
    h.gauge_eq_middle (M.eq_middle_of_rightLink (B := P) (hm ▸ hr)), hm, decide_eq_decide.2 hcc]
  rw [← add_assoc, (by decide : ∀ z : ZMod 2, z + z = 0) (τ.gauge (M.middle P)), zero_add]

/-- States that agree away from the triangle differ in height on the switched crossings as in the
smoothing of the apex. -/
theorem switchedHeight_eq {S : Finset (Fin D.numCrossings)} {C : Finset (Fin D'.numCrossings)}
    (hag : M.AgreeOutside S C) :
    τ'.switchedHeight C + (if M.crossingC ∈ S then 1 else 0) =
      τ.switchedHeight S + if M.samePlace M.crossingC ∈ C then 1 else 0 := by
  obtain ⟨hc, ha, hb, harc⟩ := h.switched
  have hne : ∀ x ∈ τ.arc, x ≠ M.crossingC → ∀ j, M.corner j ≠ x := fun x hx hxc j e => by
    fin_cases j
    exacts [ha (show M.corner 0 ∈ τ.arc from e.symm ▸ hx),
      hb (show M.corner 1 ∈ τ.arc from e.symm ▸ hx), hxc e.symm]
  have himage : τ.arc.image M.samePlace = τ'.arc := by
    ext y
    obtain ⟨x, rfl⟩ : ∃ x, M.samePlace x = y := ⟨Fin.cast M.numCrossings_eq.symm y, rfl⟩
    rw [M.samePlace_injective.mem_finset_image, harc]
  have hswap : ∀ x ∈ τ.arc, Equiv.swap (lastThreeCrossing M.three_le 0)
      (lastThreeCrossing M.three_le 1) x = x := fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (fun e => ha (show lastThreeCrossing M.three_le 0 ∈ τ.arc from e ▸ hx))
      fun e => hb (show lastThreeCrossing M.three_le 1 ∈ τ.arc from e ▸ hx)
  have hneg : (τ'.arc.filter fun c => D'.isPositive c = false).card =
      (τ.arc.filter fun c => D.isPositive c = false).card := by
    rw [← himage, Finset.filter_image, Finset.card_image_of_injective _ M.samePlace_injective]
    refine congrArg _ (Finset.filter_congr fun x hx => ?_)
    have e := M.isPositive_eq x
    rw [hswap x hx] at e
    exact Iff.of_eq (congrArg (· = false) e)
  have hinter : ((C ∩ τ'.arc).erase (M.samePlace M.crossingC)) =
      ((S ∩ τ.arc).erase M.crossingC).image M.samePlace := by
    ext y
    obtain ⟨x, rfl⟩ : ∃ x, M.samePlace x = y := ⟨Fin.cast M.numCrossings_eq.symm y, rfl⟩
    simp only [M.samePlace_injective.mem_finset_image, Finset.mem_erase, Finset.mem_inter, harc,
      M.samePlace_injective.ne_iff]
    by_cases hx : x ∈ τ.arc ∧ x ≠ M.crossingC
    · simp [hx.1, hx.2, hag x (hne x hx.1 hx.2)]
    · tauto
  have hcard := congrArg Finset.card hinter
  rw [Finset.card_image_of_injective _ M.samePlace_injective] at hcard
  have eS := Finset.card_erase_eq_ite (s := S ∩ τ.arc) (a := M.crossingC)
  have eC := Finset.card_erase_eq_ite (s := C ∩ τ'.arc) (a := M.samePlace M.crossingC)
  simp only [Finset.mem_inter, hc, (harc _).2 hc, and_true] at eS eC
  have pS : M.crossingC ∈ S → 0 < (S ∩ τ.arc).card := fun h' =>
    Finset.card_pos.2 ⟨_, Finset.mem_inter.2 ⟨h', hc⟩⟩
  have pC : M.samePlace M.crossingC ∈ C → 0 < (C ∩ τ'.arc).card := fun h' =>
    Finset.card_pos.2 ⟨_, Finset.mem_inter.2 ⟨h', (harc _).2 hc⟩⟩
  rw [eS, eC] at hcard
  simp only [switchedHeight, hneg]
  by_cases hS : M.crossingC ∈ S <;> by_cases hC : M.samePlace M.crossingC ∈ C <;>
    simp only [hS, hC, if_true, if_false] at hcard ⊢ <;>
    first
      | (have := pS hS; have := pC hC; omega)
      | (have := pS hS; omega)
      | (have := pC hC; omega)
      | omega

/-- States of the switched move that agree away from its triangle come from such states. -/
theorem agreeOutside_of_state {S : Finset (Fin D.numCrossings)} {C : Finset (Fin D'.numCrossings)}
    (hag : M₂.AgreeOutside (τ.state S) (τ'.state C)) : M.AgreeOutside S C := by
  obtain ⟨o, o', ht⟩ := h.threeStep
  obtain ⟨-, -, -, harc⟩ := h.switched
  intro x hx
  have hne : ∀ j, M₂.corner j ≠ τ.crossing x := fun j e => by
    fin_cases j
    · exact hx 1 ((τ.crossing.injective ((ht.crossing_crossingB).trans e))).symm.symm
    · exact hx 0 ((τ.crossing.injective ((ht.crossing_crossingA).trans e))).symm.symm
    · exact hx 2 ((τ.crossing.injective ((ht.crossing_crossingC).trans e))).symm.symm
  have e₁ : τ'.crossing (M.samePlace x) ∈ τ'.state C ↔ τ.crossing x ∈ τ.state S :=
    (iff_of_eq (congrArg (· ∈ τ'.state C) (ht.crossing_samePlace x))).trans (hag _ hne)
  rw [τ.crossing_mem_state_iff, τ'.crossing_mem_state_iff, harc] at e₁
  tauto

/-- The apex of the switched move is smoothed, read in the mirror images, as that of the move. -/
theorem crossingC_mem_compl_state (S : Finset (Fin D.numCrossings))
    (C : Finset (Fin D'.numCrossings)) :
    (M₂.crossingC ∈ ((τ.state S)ᶜ : Finset (Fin E.numCrossings)) ↔ M.crossingC ∈ S) ∧
      (M₂.samePlace M₂.crossingC ∈ ((τ'.state C)ᶜ : Finset (Fin E'.numCrossings)) ↔
        M.samePlace M.crossingC ∈ C) := by
  obtain ⟨o, o', ht⟩ := h.threeStep
  obtain ⟨P, rfl⟩ := M.exists_image_samePlace C
  refine ⟨mirrorRight_state (o := o) S ▸ (ht.mem_state_corners S).2.2, ?_⟩
  rw [← mirrorRight_state (τ := τ') (o := o'), ht.state_image,
    M.samePlace_injective.mem_finset_image]
  exact M₂.samePlace_injective.mem_finset_image.trans (ht.mem_state_corners P).2.2

/-- A kept entry of the switched move that is not zero joins states that agree away from the
triangle and at the apex. -/
theorem agrees_of_mirrorKeptEntry {S : Finset (Fin D.numCrossings)}
    {C : Finset (Fin D'.numCrossings)}
    (hne : M₂.mirrorKeptEntry k hE hE' (τ.state S) (τ'.state C) ≠ 0) :
    M.AgreeOutside S C ∧ (M.samePlace M.crossingC ∈ C ↔ M.crossingC ∈ S) := by
  obtain ⟨o, o', ht⟩ := h.threeStep
  obtain ⟨P, rfl⟩ := M.exists_image_samePlace C
  obtain ⟨hl, hr⟩ := M₂.mirrorKeptEntry_ne_zero hne
  have hX : M.InSummand (M.middle P) := M.inSummand_middle P
  rw [mirrorSlidMiddle_state ht P] at hl hr
  have hS' : (τ.mirrorRight o).state S = ((τ.state S)ᶜ : Finset (Fin E.numCrossings)) :=
    mirrorRight_state S
  have hX' : (τ.mirrorRight o).state (M.middle P) =
      ((τ.state (M.middle P))ᶜ : Finset (Fin E.numCrossings)) := mirrorRight_state _
  have hC' : (τ'.mirrorRight o').state (P.image M.samePlace) =
      ((τ'.state (P.image M.samePlace))ᶜ : Finset (Fin E'.numCrossings)) := mirrorRight_state _
  have el := ht.carriedLink_leftLink hX S
  have er := ht.carriedLink_rightLink hX (P.image M.samePlace)
  rw [hS', hX'] at el
  rw [hC', hX'] at er
  replace hl : M.leftLink (M.middle P) S ≠ none := fun e => hl (el.eq_none_iff.1 e)
  replace hr : M.rightLink (M.middle P) (P.image M.samePlace) ≠ none := fun e =>
    hr (er.eq_none_iff.1 e)
  exact M.agreeOutside_of_rightLink ((M.middle_eq_of_leftLink hl).symm ▸ hr)

/-- **Bar-Natan's maps of a third move with a switched apex and of its switched move can be chosen
to be pair twins**. -/
theorem exists_isPairTwinMap :
    ∃ (φ : (ofLinkDiagram D).bracket k hD ⟶ (ofLinkDiagram D').bracket k hD')
      (F : allStates k hD ⟶ allStates k hD')
      (φ₂ : (ofLinkDiagram E).bracket k hE ⟶ (ofLinkDiagram E').bracket k hE')
      (F₂ : allStates k hE ⟶ allStates k hE'),
      ((ReidemeisterMove.three M).IsFormalMoveMap k hD hD' φ ∧ IsHomogeneousMap 0 φ ∧
        IsDegreeZero k hD hD' F ∧
        ∀ r S S', chainEntry k hD hD' φ r S S' = F (layerState S) (layerState S')) ∧
      ((ReidemeisterMove.mirrorThree M₂).IsFormalMoveMap k hE hE' φ₂ ∧ IsHomogeneousMap 0 φ₂ ∧
        IsDegreeZero k hE hE' F₂ ∧
        ∀ r S S', chainEntry k hE hE' φ₂ r S S' = F₂ (layerState S) (layerState S')) ∧
      IsPairTwinMap τ τ' k F F₂ := by
  classical
  obtain ⟨φ, F, hF, hFe, hφ, hφh, hk⟩ := M.exists_kept_map k hD hD'
  obtain ⟨φ₂, F₂, hF₂, hFe₂, hφ₂, hφh₂, hk₂⟩ := M₂.exists_mirror_kept_map k hE hE'
  have kept : ∀ S C, τ'.switchedHeight C ≤ τ.switchedHeight S →
      F S C = M.keptEntry k hD hD' S C := fun S C hle => by
    refine hk S C ?_
    by_contra hn
    simp only [not_or, not_not] at hn
    have := h.switchedHeight_eq hn.2.2
    simp only [hn.1, hn.2.1, if_true, if_false] at this
    omega
  have kept₂ : ∀ S C, τ.switchedHeight S ≤ τ'.switchedHeight C →
      F₂ (τ.state S) (τ'.state C) = M₂.mirrorKeptEntry k hE hE' (τ.state S) (τ'.state C) :=
    fun S C hle => by
    obtain ⟨hS, hC⟩ := h.crossingC_mem_compl_state S C
    refine hk₂ _ _ ?_
    by_contra hn
    simp only [not_or, not_not] at hn
    have := h.switchedHeight_eq (h.agreeOutside_of_state hn.2.2)
    simp only [hS.1 hn.1, show M.samePlace M.crossingC ∉ C from fun e => hn.2.1 (hC.2 e), if_true,
      if_false] at this
    omega
  refine ⟨φ, F, φ₂, F₂, ⟨hφ, hφh, hF, hFe⟩, ⟨hφ₂, hφh₂, hF₂, hFe₂⟩,
    ⟨fun S C hlt => ?_, fun S C hlt => ?_, -1, fun S C hS hC => ?_⟩⟩
  · refine (kept S C hlt.le).trans (by_contra fun hne => ?_)
    obtain ⟨hag, hcc⟩ := M.agreeOutside_of_rightLink (M.keptEntry_ne_zero hne).2
    have := h.switchedHeight_eq hag
    simp only [hcc] at this
    omega
  · refine (kept₂ S C hlt.le).trans (by_contra fun hne => ?_)
    obtain ⟨hag, hcc⟩ := h.agrees_of_mirrorKeptEntry k hne
    have := h.switchedHeight_eq hag
    simp only [hcc] at this
    omega
  have e := (switchedHeight_eq_zero.2 hC).trans (switchedHeight_eq_zero.2 hS).symm
  rw [kept S C e.le, kept₂ S C e.ge, h.cylinder_comp_mirrorKeptEntry k (hD' := hD')]
  by_cases hz : M.keptEntry k hD hD' S C = 0
  · simp [hz]
  · refine congrArg (· • _) ?_
    rw [sign, h.gauge_keptEntry k hz]
    by_cases hc : M.crossingC ∈ S <;> simp [hc, bit]
    exact ((congrArg Neg.neg (pow_one (-1 : k))).trans (neg_neg 1)).symm

end Twin.IsApexStep

end Canon.LinkHomology

end
