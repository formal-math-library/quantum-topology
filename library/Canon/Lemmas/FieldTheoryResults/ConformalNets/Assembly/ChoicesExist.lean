/-
The choices of the 3-category of conformal nets exist.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Choices
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.PassTwists
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TurnedGapUnit
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.Associativity

/-!
# The choices exist

For given operations a gap shift, conversions of its collapses with their implementations, real
gap units, the four families of twists and positive presentations exist. Positive presentations
are natural and associative.

## Main results

* `FieldTheoryResults.ConformalNets.exists_choices`: the choices exist.
-/

open CategoryTheory Set VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

/-- A map of an interval fixed near both ends preserves the orientation. -/
theorem isPreserving_of_fixed_ends {I : Interval} (f : Interval.Emb I I)
    (hf : ∃ ε > (0 : ℝ), ∀ x : I.carrier,
      (x : ℝ) < I.lo + ε ∨ I.hi - ε < (x : ℝ) → f x = x) : f.IsPreserving := by
  obtain ⟨ε, hε, hfix⟩ := hf
  refine f.isPreserving_or_strictAnti.resolve_right fun h => ?_
  let l : I.carrier := ⟨I.lo, left_mem_Icc.2 I.lt.le⟩
  let r : I.carrier := ⟨I.hi, right_mem_Icc.2 I.lt.le⟩
  have hlr : l < r := I.lt
  have h' : f r < f l := h hlr
  rw [hfix l (Or.inl (lt_add_of_pos_right _ hε)), hfix r (Or.inr (sub_lt_self _ hε))] at h'
  exact lt_asymm hlr h'

/-- **The choices exist** for any operations, with conversions by maps that preserve the
orientation. -/
theorem exists_choices (O : Operations) :
    ∃ C : Choices, C.op = O ∧ (C.leftFirst.IsPreserving ∧ C.leftSecond.IsPreserving) ∧
      (C.rightFirst.IsPreserving ∧ C.rightSecond.IsPreserving) := by
  obtain ⟨G⟩ := nonempty_gapShift
  obtain ⟨L⟩ := G.nonempty_leftConversion
  obtain ⟨R⟩ := G.nonempty_rightConversion
  obtain ⟨U, U', hU, hnat, hturn, hturn'⟩ := exists_real_gapUnits O L.isGapCollapse_collapse
    L.collapse_id R.isGapCollapse_collapse R.collapse_id
  have hreal : ∀ A, O.IsRealUnit A (U A) := fun A => (hU A).1
  obtain ⟨a, b, a', b', ha, hb, ha', hb', hab⟩ := L.exists_whiteEmbs
  obtain ⟨k, l, k', l', hk, hl, hk', hl', hkl⟩ := R.exists_blackEmbs
  choose uL huL using fun A : FiniteNet =>
    exists_isCommutatorImplementer A.isConformal ha.1 ha.2 hb.1 hb.2
  choose uR huR using fun A : FiniteNet =>
    exists_isCommutatorImplementer A.isConformal hk.1 hk.2 hl.1 hl.2
  obtain ⟨tL, htL⟩ := O.exists_isLeftTwist G.isGapCollapse_left
  obtain ⟨tR, htR⟩ := O.exists_isRightTwist G.isGapCollapse_right
  obtain ⟨hLs, hLd, hLfix⟩ := L.fn_supported
  obtain ⟨hRs, hRd, hRfix⟩ := R.fn_supported
  obtain ⟨tLp, htLp, htLp'⟩ := htL.exists_moved L.isGapCollapse_collapse L.neg_one_lt L.hi_lt_zero
    hLs hLd hLfix hab (fun _ => rfl) uL fun A => (huL A).isImplementer ha' hb'
  obtain ⟨tRp, htRp, htRp'⟩ := htR.exists_moved R.isGapCollapse_collapse
    (K := R.mirrorInterval) (w := fun x => -R.fn (-x)) (neg_pos.2 R.hi_lt_zero)
    (neg_lt.1 R.neg_one_lt) (hRs.comp contDiff_neg).neg
    (fun x => by
      rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
      exact hRd _)
    (fun x hx => by
      rw [hRfix (-x) (hx.elim (fun h => Or.inr (le_neg.1 h)) fun h => Or.inl (neg_le.1 h)),
        neg_neg])
    hkl (fun y => congrArg (fun s => -R.fn s) (neg_neg _).symm) uR
    fun A => (huR A).isImplementer hk' hl'
  choose p hp using fun (A B C : FiniteNet) (D : Defect A B) (E : Defect B C) =>
    Operations.exists_isPositive (hreal B) D E
  exact ⟨{
    op := O
    gap := G
    leftConversion := L
    rightConversion := R
    leftGapUnit := U
    rightGapUnit := U'
    isGapUnit := fun A => (hU A).2.1
    isGapUnitRight := fun A => (hU A).2.2.1
    gapUnit_natural := hnat
    gapUnit_cone := fun A => (hU A).2.2.2
    leftGapUnit_turn := hturn
    rightGapUnit_turn := hturn'
    leftFirst := a
    leftSecond := b
    leftFirstInv := a'
    leftSecondInv := b'
    leftEmbs := ⟨ha', hb', hab⟩
    leftImplementer := uL
    isLeftImplementer := huL
    rightFirst := k
    rightSecond := l
    rightFirstInv := k'
    rightSecondInv := l'
    rightEmbs := ⟨hk', hl', hkl⟩
    rightImplementer := uR
    isRightImplementer := huR
    leftTwist := fun D => tL D
    isLeftTwist := htL
    rightTwist := fun D => tR D
    isRightTwist := htR
    leftPassTwist := fun D => tLp D
    isLeftPassTwist := htLp
    leftPassTwist_eq := fun D => htLp' D
    rightPassTwist := fun D => tRp D
    isRightPassTwist := htRp
    rightPassTwist_eq := fun D => htRp' D
    presentation := fun {A B C} D E => p A B C D E
    isPositive := fun {A B C} D E => ⟨hreal B, hp A B C D E⟩
    respectsVacuumMaps := fun {A A' B B' C C' D D' E E'} d γ ε κ hκ =>
      Operations.respectsVacuumMaps_of_isPositive (hreal B) (hp A B C D E) (hp A' B' C' D' E') d
        (fun hW he => (hnat d.tgt hW he).1) γ ε κ hκ
    isAssociativeTriple := fun D E F =>
      Operations.IsPositive.associative (hreal _) (hreal _) (hp _ _ _ D E) (hp _ _ _ E F)
        (hp _ _ _ (O.comp D E) F) (hp _ _ _ D (O.comp E F)) },
    rfl, ⟨isPreserving_of_fixed_ends a ha.2, isPreserving_of_fixed_ends b hb.2⟩,
    ⟨isPreserving_of_fixed_ends k hk.2, isPreserving_of_fixed_ends l hl.2⟩⟩

end FieldTheoryResults.ConformalNets

end
