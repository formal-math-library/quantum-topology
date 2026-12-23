/-
The surgery link of a presentation as loops through new coupons.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.Layout
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Algebra.PresentationChains

/-!
# Bands for the link of a presentation

In the drawing of a presentation every component of the link gets a coupon with one input at its
chosen slot and one arc that makes as many turns as the component: coupons and arcs of the
presentation and these bands are a layout on the same word.

## Main definitions

* `ShortProofs.SurgeryHQFT.bandLayout`: the layout.

## Main results

* `ShortProofs.SurgeryHQFT.not_sameCycle_slot`: no arc passes the slots of a component.
* `ShortProofs.SurgeryHQFT.label_component`: the label along a component.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT Braid FieldTheoryResults.CutExterior
open FieldTheoryResults.SurgeryHQFT

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P)

/-- No component of the link goes through a slot at which an arc starts. -/
theorem not_sameCycle_slot (c : Fin Q.components) (a : P.graph.Arc) :
    ¬ (strandPerm Q.word).SameCycle (Q.componentSlot c) (Q.slot a) := by
  have horb : ∀ t : ℕ, ∃ a', (layerTop P.drawnInputs Q.shift Q.segments)[
      ((strandPerm Q.word ^ t) (Q.slot a)).val]?.map Prod.snd = some (Sum.inl a') := fun t => by
    induction t with
    | zero => exact ⟨a, Q.label_slot a⟩
    | succ t ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      set y := (strandPerm Q.word ^ t) (Q.slot a)
      by_cases hp : IsPassing P.drawnInputs Q.segments (strandPerm Q.word y : Fin Q.slots)
      · rw [← Q.label_of_isPassing hp]
        exact ih
      · rw [Q.isPassing_iff] at hp
        push Not at hp
        obtain ⟨a', ha'⟩ := hp
        exact ⟨a', by rw [← ha']; exact Q.label_slot a'⟩
  intro h
  obtain ⟨t, ht⟩ := h.symm.exists_nat_pow_eq
  obtain ⟨a', ha'⟩ := horb t
  obtain ⟨u, hu⟩ := Q.componentSlot_label c
  rw [ht, hu] at ha'
  simp at ha'

/-- The slots of a component pass the coupons. -/
theorem isPassing_component (c : Fin Q.components) {i : Fin Q.slots}
    (h : (strandPerm Q.word).SameCycle (Q.componentSlot c) i) :
    IsPassing P.drawnInputs Q.segments (i : Fin Q.slots) :=
  (Q.isPassing_iff i).2 fun a e => not_sameCycle_slot Q c a (e ▸ h)

/-- The labels along a component of the link name it. -/
theorem label_component (c : Fin Q.components) (i : ℕ) :
    (layerTop P.drawnInputs Q.shift Q.segments)[
      ((strandPerm Q.word ^ i) (Q.componentSlot c)).val]?.map Prod.snd = some (Sum.inr c) := by
  induction i with
  | zero =>
    obtain ⟨t, ht⟩ := Q.componentSlot_label c
    simp [ht]
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ← Q.label_of_isPassing (isPassing_component Q c ?_)]
    · exact ih
    · rw [← Equiv.Perm.mul_apply, ← pow_succ']
      exact Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)

/-- The number of turns of a component of the link. -/
def period (c : Fin Q.components) : ℕ :=
  Function.minimalPeriod (strandPerm Q.word) (Q.componentSlot c)

theorem period_pos (c : Fin Q.components) : 0 < period Q c :=
  Function.IsPeriodicPt.minimalPeriod_pos (orderOf_pos (strandPerm Q.word)) (by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one, Equiv.Perm.one_apply])

theorem pow_period (c : Fin Q.components) :
    (strandPerm Q.word ^ period Q c) (Q.componentSlot c) = Q.componentSlot c := by
  rw [Equiv.Perm.coe_pow]
  exact Function.isPeriodicPt_minimalPeriod _ _

theorem pow_ne_of_lt_period (c : Fin Q.components) {i : ℕ} (h : 0 < i) (h' : i < period Q c) :
    (strandPerm Q.word ^ i) (Q.componentSlot c) ≠ Q.componentSlot c := by
  rw [Equiv.Perm.coe_pow]
  exact Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod h.ne' h'

/-- The sizes of the coupons with the bands. -/
def bandSize : Fin (P.graph.coupons + Q.components) → ℕ :=
  Fin.append P.graph.size fun _ => 1

/-- The arcs with those of the bands. -/
def bandArc : P.graph.Arc ⊕ Fin Q.components →
    (c : Fin (P.graph.coupons + Q.components)) × Fin (bandSize Q c)
  | .inl a => ⟨Fin.castAdd _ a.1, Fin.cast (Fin.append_left _ _ _).symm a.2⟩
  | .inr c => ⟨Fin.natAdd _ c, Fin.cast (Fin.append_right _ _ _).symm 0⟩

theorem bandArc_bijective : Function.Bijective (bandArc Q) := by
  refine ⟨fun b b' e => ?_, fun ⟨c, i⟩ => ?_⟩
  · rcases b with ⟨c, i⟩ | c <;> rcases b' with ⟨c', i'⟩ | c' <;>
      obtain ⟨e₁, e₂⟩ := Sigma.ext_iff.1 e <;> simp only [bandArc, Fin.ext_iff, Fin.val_castAdd,
        Fin.val_natAdd] at e₁
    · obtain rfl : c = c' := Fin.ext e₁
      have h := congrArg Fin.val (eq_of_heq e₂)
      exact congrArg Sum.inl (congrArg (Sigma.mk c) (Fin.ext h))
    · have := c.isLt; omega
    · have := c'.isLt; omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  · induction c using Fin.addCases with
    | left c => exact ⟨.inl ⟨c, Fin.cast (Fin.append_left _ _ _) i⟩,
        Sigma.ext rfl (heq_of_eq (Fin.ext rfl))⟩
    | right c =>
      refine ⟨.inr c, Sigma.ext rfl (heq_of_eq (Fin.ext ?_))⟩
      have h : (i : ℕ) < 1 := (Fin.cast (Fin.append_right _ _ _) i).isLt
      show 0 = (i : ℕ)
      omega

/-- The arcs of the presentation and of the bands. -/
def bandArcEquiv : P.graph.Arc ⊕ Fin Q.components ≃
    (c : Fin (P.graph.coupons + Q.components)) × Fin (bandSize Q c) :=
  Equiv.ofBijective _ (bandArc_bijective Q)

theorem bandSize_pos (c : Fin (P.graph.coupons + Q.components)) : 0 < bandSize Q c := by
  induction c using Fin.addCases with
  | left c => simpa [bandSize] using P.graph.size_pos c
  | right c => simp [bandSize]

/-- The first slots of the coupons and the bands. -/
def bandFirst : Fin (P.graph.coupons + Q.components) → ℕ :=
  Fin.append (P.firstSlot Q.segments) fun c => (Q.componentSlot c : ℕ)

theorem bandFirst_add (b : P.graph.Arc ⊕ Fin Q.components) :
    bandFirst Q (bandArc Q b).1 + (bandArc Q b).2 =
      ((Sum.elim Q.slot Q.componentSlot b : Fin Q.slots) : ℕ) := by
  rcases b with a | c <;> simp [bandArc, bandFirst, Q.slot_eq] <;> rfl

/-- The slots at which the arcs and the bands start are different. -/
theorem bandSlot_injective : Function.Injective (Sum.elim Q.slot Q.componentSlot) := by
  rintro (a | c) (a' | c') e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
  · have h := Q.label_slot a
    rw [e, Q.label_slot a'] at h
    simpa using h.symm
  · exact absurd (e ▸ Equiv.Perm.SameCycle.refl _ _) (not_sameCycle_slot Q c' a)
  · exact absurd (e ▸ Equiv.Perm.SameCycle.refl _ _) (not_sameCycle_slot Q c a')
  · exact congrArg Sum.inr (Q.componentSlot_unique c c' (e ▸ Equiv.Perm.SameCycle.refl _ _))

/-- The turns of the arcs and the bands. -/
def bandTurns : P.graph.Arc ⊕ Fin Q.components → ℕ :=
  Sum.elim Q.turns (period Q)

theorem bandTurns_end (b : P.graph.Arc ⊕ Fin Q.components) :
    (strandPerm Q.word ^ bandTurns Q b) (Sum.elim Q.slot Q.componentSlot b) =
      Sum.elim Q.slot Q.componentSlot (Equiv.sumCongr P.graph.perm (Equiv.refl _) b) := by
  rcases b with a | c
  exacts [Q.turns_end a, pow_period Q c]

theorem bandTurns_between (b : P.graph.Arc ⊕ Fin Q.components) {i : ℕ} (h : 0 < i)
    (h' : i < bandTurns Q b) (b' : P.graph.Arc ⊕ Fin Q.components) :
    (strandPerm Q.word ^ i) (Sum.elim Q.slot Q.componentSlot b) ≠
      Sum.elim Q.slot Q.componentSlot b' := by
  have hc : ∀ y, (strandPerm Q.word).SameCycle y ((strandPerm Q.word ^ i) y) := fun y =>
    Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)
  rcases b with a | c <;> rcases b' with a' | c' <;> intro e <;>
    simp only [Sum.elim_inl, Sum.elim_inr] at e
  · exact Q.turns_between a i h h' a' e
  · exact not_sameCycle_slot Q c' a (e ▸ hc (Q.slot a)).symm
  · exact not_sameCycle_slot Q c a' (e ▸ hc (Q.componentSlot c))
  · obtain rfl := Q.componentSlot_unique c c' (e ▸ hc (Q.componentSlot c))
    exact pow_ne_of_lt_period Q c h h' e

theorem exists_bandArc (a : (c : Fin (P.graph.coupons + Q.components)) × Fin (bandSize Q c)) :
    ∃ b, bandArc Q b = a :=
  (bandArc_bijective Q).2 a

/-- **The drawing with bands for the link.** -/
abbrev bandLayout : Layout Q.word where
  coupons := P.graph.coupons + Q.components
  first := bandFirst Q
  size := bandSize Q
  size_pos := bandSize_pos Q
  first_add_le c := by
    have hlt : ∀ i : Fin (bandSize Q c), bandFirst Q c + i < Q.slots := fun i => by
      obtain ⟨b, hb⟩ := exists_bandArc Q ⟨c, i⟩
      have := bandFirst_add Q b
      rw [hb] at this
      exact this ▸ Fin.isLt _
    have h := bandSize_pos Q c
    have := hlt ⟨bandSize Q c - 1, by omega⟩
    dsimp only at this
    omega
  apart c c' hc := by
    have hp := bandSize_pos Q c
    have hp' := bandSize_pos Q c'
    by_contra h
    push Not at h
    obtain ⟨b, hb⟩ := exists_bandArc Q ⟨c,
      ⟨max (bandFirst Q c) (bandFirst Q c') - bandFirst Q c, by omega⟩⟩
    obtain ⟨b', hb'⟩ := exists_bandArc Q ⟨c',
      ⟨max (bandFirst Q c) (bandFirst Q c') - bandFirst Q c', by omega⟩⟩
    have e := bandFirst_add Q b
    have e' := bandFirst_add Q b'
    rw [hb] at e
    rw [hb'] at e'
    obtain rfl := bandSlot_injective Q (a₁ := b) (a₂ := b') (Fin.ext (by
      simp only at e e'
      omega))
    rw [hb] at hb'
    exact hc (congrArg Sigma.fst hb')
  next := (bandArcEquiv Q).permCongr (Equiv.sumCongr P.graph.perm (Equiv.refl _))
  turns a := bandTurns Q ((bandArcEquiv Q).symm a)
  turns_pos a := by
    rcases (bandArcEquiv Q).symm a with a | c
    exacts [Q.turns_pos a, period_pos Q c]
  turns_end a := by
    obtain ⟨b, rfl⟩ := (bandArcEquiv Q).surjective a
    rw [Equiv.symm_apply_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    refine (congrArg (fun i : Fin Q.slots => ((strandPerm Q.word ^ bandTurns Q b) i : ℕ))
      (Fin.ext (bandFirst_add Q b))).trans ?_
    rw [bandTurns_end]
    exact (bandFirst_add Q _).symm
  turns_between a i h h' a' := by
    obtain ⟨b, rfl⟩ := (bandArcEquiv Q).surjective a
    obtain ⟨b', rfl⟩ := (bandArcEquiv Q).surjective a'
    rw [Equiv.symm_apply_apply] at h'
    intro e
    refine bandTurns_between Q b h h' b' (Fin.ext ?_)
    refine Eq.trans ?_ (e.trans (bandFirst_add Q b'))
    exact congrArg (fun j : Fin Q.slots => ((strandPerm Q.word ^ i) j : ℕ))
      (Fin.ext (bandFirst_add Q b).symm)

/-- The arcs of the layout start at the slots of the arcs and the bands. -/
theorem bandLayout_slot (b : P.graph.Arc ⊕ Fin Q.components) :
    (bandLayout Q).slot (bandArc Q b) = Sum.elim Q.slot Q.componentSlot b :=
  Fin.ext (bandFirst_add Q b)

/-- The arcs of the layout make the turns of the arcs and of the components. -/
theorem bandLayout_turns (b : P.graph.Arc ⊕ Fin Q.components) :
    (bandLayout Q).turns (bandArc Q b) = bandTurns Q b :=
  congrArg (bandTurns Q) ((bandArcEquiv Q).symm_apply_apply b)

/-- The arcs of the layout are joined as those of the graph, the bands to themselves. -/
theorem bandLayout_next (b : P.graph.Arc ⊕ Fin Q.components) :
    (bandLayout Q).next (bandArc Q b) =
      bandArc Q (Equiv.sumCongr P.graph.perm (Equiv.refl _) b) := by
  show (bandArcEquiv Q).permCongr _ (bandArcEquiv Q b) = _
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

end ShortProofs.SurgeryHQFT

end
