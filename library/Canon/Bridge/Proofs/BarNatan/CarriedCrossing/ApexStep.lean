/-
Third moves whose apex is switched, and their gauges.
-/
import Canon.Bridge.Proofs.BarNatan.CarriedCrossing.MirrorRight
import Canon.Bridge.Proofs.BarNatan.CarriedCrossing.PairTwin
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.MirrorThirdTwin
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.SwitchedThirdMove

/-!
# Third moves with a switched apex

In a third move with a switched apex `c` the switched move is one of the other configuration: read
in the mirror image it is the twin move that switches the two other corners.  States in the same
places have gauges that differ by the smoothing of `c`, whose place on the arc changes parity, and
moving a `1` from `a` to `b` keeps the gauge.

## Main definitions

* `LinkHomology.Twin.IsApexStep`.

## Main results

* `LinkHomology.Twin.IsApexStep.gauge_image`, `LinkHomology.Twin.IsApexStep.gauge_swapped`;
* `LinkHomology.ReidemeisterThreeData.exists_isApexStep_exchanged`.
-/

noncomputable section

namespace Canon.LinkHomology.Twin

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory
open VirtualTangleDiagram (ofLinkDiagram)

variable {D D' E E' : LinkDiagram}

/-- A third move whose apex is switched and whose two other corners are not, with its switched
move in the other configuration. -/
structure IsApexStep (τ : Twin D E) (τ' : Twin D' E') (M : ReidemeisterThreeData D D')
    (M₂ : ReidemeisterThreeData E.mirror E'.mirror) : Prop where
  /-- Read in the mirror images the moves are twins, with `a` and `b` switched and `c` not. -/
  threeStep : ∃ o o', IsThreeStep (τ.mirrorRight o) (τ'.mirrorRight o') M M₂
  /-- The apex changes the parity of its place, the other switched crossings keep it. -/
  odd_eq : ∀ x ∈ τ.arc, τ'.odd (M.samePlace x) = (τ.odd x ^^ decide (x = M.crossingC))

namespace IsApexStep

variable {τ : Twin D E} {τ' : Twin D' E'} {M : ReidemeisterThreeData D D'}
  {M₂ : ReidemeisterThreeData E.mirror E'.mirror} (h : IsApexStep τ τ' M M₂)
include h

/-- The apex is switched, the two other corners are not, and switched crossings keep places. -/
theorem switched : M.crossingC ∈ τ.arc ∧ M.crossingA ∉ τ.arc ∧ M.crossingB ∉ τ.arc ∧
    ∀ x, M.samePlace x ∈ τ'.arc ↔ x ∈ τ.arc := by
  obtain ⟨o, o', ht⟩ := h.threeStep
  refine ⟨not_not.1 fun hc => ht.crossingC_notMem (Finset.mem_compl.2 hc),
    Finset.mem_compl.1 ht.crossingA_mem, Finset.mem_compl.1 ht.crossingB_mem, fun x => ?_⟩
  exact not_iff_not.1 (Finset.mem_compl.symm.trans ((ht.mem_arc_iff x).trans Finset.mem_compl))

/-- States in the same places have gauges that differ by the smoothing of the apex. -/
theorem gauge_image (X : Finset (Fin D.numCrossings)) :
    τ'.gauge (X.image M.samePlace) = τ.gauge X + bit (decide (M.crossingC ∈ X)) := by
  obtain ⟨o, o', ht⟩ := h.threeStep
  obtain ⟨hc, -, -, harc⟩ := h.switched
  have hlt : ∀ x y, M.samePlace x < M.samePlace y ↔ x < y := fun x y => Iff.rfl
  have hlt₂ : ∀ x y, τ'.crossing (M.samePlace x) < τ'.crossing (M.samePlace y) ↔
      τ.crossing x < τ.crossing y := fun x y => by
    have e : ∀ z, (τ'.crossing (M.samePlace z) : ℕ) = τ.crossing z := fun z =>
      congrArg Fin.val (ht.crossing_samePlace z)
    rw [Fin.lt_def, Fin.lt_def, e, e]
  have hsum : ∀ g : Fin D'.numCrossings → ZMod 2, ∑ y, g y = ∑ x, g (M.samePlace x) := fun g =>
    ((finCongr M.numCrossings_eq).sum_comp g).symm
  rw [gauge, gauge, switchGauge, switchGauge, hsum, hsum fun y => bit _, add_assoc]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ => (hsum _).trans
    (Finset.sum_congr rfl fun y _ => ?_)) ?_
  · simp only [pairTerm, hlt, hlt₂, harc, M.samePlace_injective.mem_finset_image]
  simp only [harc, M.samePlace_injective.mem_finset_image]
  rw [show bit (decide (M.crossingC ∈ X)) =
      ∑ x, if x = M.crossingC then bit (decide (x ∈ X)) else 0 by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ τ.arc
  · rw [h.odd_eq x hx]
    by_cases hxc : x = M.crossingC <;> by_cases hxX : x ∈ X <;> cases τ.odd x <;>
      simp_all [bit, (by decide : (1 : ZMod 2) + 1 = 0)]
  · have hne : x ≠ M.crossingC := fun e => hx (e ▸ hc)
    simp [hx, hne, bit]

/-- Moving the `1` from `a` to `b` keeps the gauge. -/
theorem gauge_swapped {S : Finset (Fin D.numCrossings)} (hc : M.crossingC ∉ S)
    (ha : M.crossingA ∈ S) (hb : M.crossingB ∉ S) : τ.gauge (M.swapped S) = τ.gauge S := by
  classical
  obtain ⟨o, o', ht⟩ := h.threeStep
  obtain ⟨hcarc, haarc, hbarc, -⟩ := h.switched
  have hab : M.crossingA < M.crossingB := M.corner_lt_corner (j := 0) (k := 1) (by decide)
  have hac : M.crossingA < M.crossingC := M.corner_lt_corner (j := 0) (k := 2) (by decide)
  have hbc : M.crossingB < M.crossingC := M.corner_lt_corner (j := 1) (k := 2) (by decide)
  have eA : (τ.crossing M.crossingA : ℕ) = M₂.crossingB := congrArg Fin.val ht.crossing_crossingA
  have eB : (τ.crossing M.crossingB : ℕ) = M₂.crossingA := congrArg Fin.val ht.crossing_crossingB
  have eC : (τ.crossing M.crossingC : ℕ) = M₂.crossingC := congrArg Fin.val ht.crossing_crossingC
  have hA₂ : (M₂.crossingA : ℕ) < M₂.crossingC :=
    M₂.corner_lt_corner (j := 0) (k := 2) (by decide)
  have hB₂ : (M₂.crossingB : ℕ) < M₂.crossingC :=
    M₂.corner_lt_corner (j := 1) (k := 2) (by decide)
  set e := Equiv.swap M.crossingA M.crossingB
  have hea : e M.crossingA = M.crossingB := Equiv.swap_apply_left _ _
  have heb : e M.crossingB = M.crossingA := Equiv.swap_apply_right _ _
  have he : ∀ {x}, x ≠ M.crossingA → x ≠ M.crossingB → e x = x := fun h h' =>
    Equiv.swap_apply_of_ne_of_ne h h'
  have hout : ∀ z, z ≠ M.crossingA → z ≠ M.crossingB → z ≠ M.crossingC →
      z < M.crossingA ∧ z < M.crossingB ∧ τ.crossing z < τ.crossing M.crossingA ∧
        τ.crossing z < τ.crossing M.crossingB := by
    intro z hza hzb hzc
    have hz : ∀ k, M.corner k ≠ z := fun k e => by
      fin_cases k
      exacts [hza e.symm, hzb e.symm, hzc e.symm]
    have hz₂ : ∀ k, M₂.corner k ≠ (τ.mirrorRight o).crossing z := fun k e => by
      fin_cases k
      exacts [hzb ((τ.mirrorRight o).crossing.injective (e.symm.trans ht.crossing_crossingB.symm)),
        hza ((τ.mirrorRight o).crossing.injective (e.symm.trans ht.crossing_crossingA.symm)),
        hzc ((τ.mirrorRight o).crossing.injective (e.symm.trans ht.crossing_crossingC.symm))]
    refine ⟨M.lt_corner hz 0, M.lt_corner hz 1, ?_, ?_⟩ <;> rw [Fin.lt_def]
    · rw [eA]; exact M₂.lt_corner hz₂ 1
    · rw [eB]; exact M₂.lt_corner hz₂ 0
  have hmem : ∀ x, e x ∈ M.swapped S ↔ x ∈ S := fun x => by
    by_cases h : x = M.crossingA
    · simp [h, hea, ha, ReidemeisterThreeData.swapped]
    by_cases h' : x = M.crossingB
    · simp [h', heb, hb, ReidemeisterThreeData.swapped, hab.ne]
    simp [he h h', ReidemeisterThreeData.swapped, h, h']
  have harc : ∀ x, e x ∈ τ.arc ↔ x ∈ τ.arc := fun x => by
    by_cases h : x = M.crossingA
    · simp [h, hea, haarc, hbarc]
    by_cases h' : x = M.crossingB
    · simp [h', heb, haarc, hbarc]
    rw [he h h']
  have hterm : ∀ x y, pairTerm τ.crossing τ.arc (M.swapped S) (e x) (e y) =
      pairTerm τ.crossing τ.arc S x y := by
    intro x y
    simp only [pairTerm, harc, hmem]
    by_cases hxa : x = M.crossingA
    · subst hxa
      by_cases hyb : y = M.crossingB
      · subst hyb; simp [hea, heb, hab, hab.not_gt, haarc, hbarc, ha, hb, pairGauge, bit]
      by_cases hya : y = M.crossingA
      · subst hya; simp [hea]
      by_cases hyc : y = M.crossingC
      · subst hyc
        simp [hea, he hac.ne' hbc.ne', hac, hbc, haarc, hcarc, ha, hc, pairGauge, bit, Fin.lt_def,
          eA, eB, eC, hA₂.not_gt, hB₂.not_gt]
      · obtain ⟨h₁, h₂, h₃, h₄⟩ := hout y hya hyb hyc
        simp [hea, he hya hyb, h₁.not_gt, h₂.not_gt]
    by_cases hxb : x = M.crossingB
    · subst hxb
      by_cases hya : y = M.crossingA
      · subst hya; simp [hea, heb, hab, hab.not_gt, haarc, hbarc, ha, hb, pairGauge, bit]
      by_cases hyb : y = M.crossingB
      · subst hyb; simp [heb]
      by_cases hyc : y = M.crossingC
      · subst hyc
        simp [heb, he hac.ne' hbc.ne', hac, hbc, hbarc, hcarc, hb, hc, pairGauge, bit]
      · obtain ⟨h₁, h₂, h₃, h₄⟩ := hout y hya hyb hyc
        simp [heb, he hya hyb, h₁.not_gt, h₂.not_gt]
    rw [he hxa hxb]
    by_cases hxc : x = M.crossingC
    · subst hxc
      by_cases hya : y = M.crossingA
      · subst hya; simp [hea, hac.not_gt, hbc.not_gt]
      by_cases hyb : y = M.crossingB
      · subst hyb; simp [heb, hac.not_gt, hbc.not_gt]
      rw [he hya hyb]
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hout x hxa hxb hxc
    by_cases hya : y = M.crossingA
    · subst hya; simp [hea, h₁, h₂, h₃.not_gt, h₄.not_gt]
    by_cases hyb : y = M.crossingB
    · subst hyb; simp [heb, h₁, h₂, h₃.not_gt, h₄.not_gt]
    rw [he hya hyb]
  have hodd : ∀ x, bit (decide (e x ∈ τ.arc) && decide (e x ∈ M.swapped S) && τ.odd (e x)) =
      bit (decide (x ∈ τ.arc) && decide (x ∈ S) && τ.odd x) := fun x => by
    simp only [harc, hmem]
    by_cases hx : x ∈ τ.arc
    · rw [he (fun e => haarc (e ▸ hx)) fun e => hbarc (e ▸ hx)]
    · simp [hx]
  rw [gauge, gauge, switchGauge, switchGauge]
  refine congrArg₂ (· + ·) ?_ ((Equiv.sum_comp e _).symm.trans
    (Finset.sum_congr rfl fun x _ => hodd x))
  exact (Equiv.sum_comp e _).symm.trans (Finset.sum_congr rfl fun x _ =>
    (Equiv.sum_comp e _).symm.trans (Finset.sum_congr rfl fun y _ => hterm x y))

end IsApexStep

end Canon.LinkHomology.Twin

namespace Canon.LinkHomology.ReidemeisterThreeData

open Twin

variable {D D' : LinkDiagram} {T : Finset (Fin D.numCrossings)}
  {T' : Finset (Fin D'.numCrossings)} {odd : Fin D.numCrossings → Bool}
  {odd' : Fin D'.numCrossings → Bool}

/-- **A third move with its apex switched and `a` and `b` not has a switched move of the other
configuration**, between the switched diagrams with `a` and `b` in the other order. -/
theorem exists_isApexStep_exchanged (M : ReidemeisterThreeData D D')
    (hc : M.crossingC ∈ T) (ha : M.crossingA ∉ T) (hb : M.crossingB ∉ T)
    (harc : ∀ x, M.samePlace x ∈ T' ↔ x ∈ T)
    (hodd : ∀ x ∈ T, odd' (M.samePlace x) = (odd x ^^ decide (x = M.crossingC))) :
    ∃ M₂ : ReidemeisterThreeData
        ((D.switchSet T).renumber (m := D.numCrossings)
          (Equiv.swap M.crossingA M.crossingB)).mirror
        ((D'.switchSet T').renumber (m := D'.numCrossings)
          (Equiv.swap (M.samePlace M.crossingA) (M.samePlace M.crossingB))).mirror,
      IsApexStep (exchanged D T odd M.crossingA M.crossingB)
        (exchanged D' T' odd' (M.samePlace M.crossingA) (M.samePlace M.crossingB)) M M₂ := by
  set τ := exchanged D T odd M.crossingA M.crossingB
  set τ' := exchanged D' T' odd' (M.samePlace M.crossingA) (M.samePlace M.crossingB)
  let o : Fin D.numCrossings → Bool := fun x => decide (x = M.crossingA)
  let o' : Fin D'.numCrossings → Bool := fun y => decide (y = M.samePlace M.crossingA)
  have par : ∀ (c : Fin D.numCrossings) (p : Bool),
      ((-D.switchTurn T c - (if p then 3 else 1) : Fin 4) : ℕ) % 2 = if c ∈ T then 0 else 1 := by
    intro c p
    have key : ∀ (t : Fin 4) (q : Bool),
        ((t - (if q then 3 else 1) : Fin 4) : ℕ) % 2 = 1 - (t : ℕ) % 2 := by decide
    rw [key, LinkDiagram.neg_switchTurn_parity]
    split_ifs <;> rfl
  have hk : ∀ x, -D'.switchTurn T' (M.samePlace x) - mirrorShift _ (τ'.crossing (M.samePlace x)) =
      -D.switchTurn T (Equiv.swap M.crossingA M.crossingB x) -
        mirrorShift _ (τ.crossing (Equiv.swap M.crossingA M.crossingB x)) := by
    intro x
    have e := M.isPositive_eq (Equiv.swap M.crossingA M.crossingB x)
    rw [show Equiv.swap (lastThreeCrossing M.three_le 0) (lastThreeCrossing M.three_le 1)
      (Equiv.swap M.crossingA M.crossingB x) = x from Equiv.swap_apply_self _ _ x] at e
    have hmem : M.samePlace x ∈ T' ↔ Equiv.swap M.crossingA M.crossingB x ∈ T := by
      refine (harc x).trans ?_
      rw [Equiv.swap_apply_def]
      split_ifs with h₁ h₂ <;> simp [*]
    refine congrArg₂ (· - ·) (congrArg (- ·) (LinkDiagram.switchTurn_congr hmem e)) ?_
    have hE := τ.isPositive_crossing (Equiv.swap M.crossingA M.crossingB x)
    have hE' := τ'.isPositive_crossing (M.samePlace x)
    have hiff : M.samePlace x ∈ τ'.arc ↔ Equiv.swap M.crossingA M.crossingB x ∈ τ.arc := hmem
    simp only [mirrorShift, hE, hE', hiff,
      show D'.isPositive (M.samePlace x) = _ from e]
  obtain ⟨M₂, h⟩ := ((isTurning_exchanged T odd M.crossingA M.crossingB).mirrorRight
    (o := o)).exists_isThreeStep
    ((isTurning_exchanged T' odd' (M.samePlace M.crossingA) (M.samePlace M.crossingB)).mirrorRight
      (o := o')) M hk ((par _ _).trans (if_neg ha)) ((par _ _).trans (if_neg hb))
    ((par _ _).trans (if_pos hc)) M.three_le (Equiv.swap_apply_left _ _)
    (Equiv.swap_apply_right _ _)
    (Equiv.swap_apply_of_ne_of_ne M.crossing_ne.2.1.symm M.crossing_ne.2.2.symm)
    (fun x => congrArg Fin.val (M.samePlace_injective.swap_apply _ _ x)) (Finset.mem_compl.2 ha)
    (Finset.mem_compl.2 hb) (fun e => Finset.mem_compl.1 e hc)
    (fun x => Finset.mem_compl.trans ((not_congr (harc x)).trans Finset.mem_compl.symm))
    (fun x _ => by simp [Twin.mirrorRight, o, o', M.samePlace_injective.eq_iff])
    (by simp [Twin.mirrorRight, o, M.crossing_ne.1.symm])
  exact ⟨M₂, ⟨o, o', h⟩, hodd⟩

end Canon.LinkHomology.ReidemeisterThreeData

end
