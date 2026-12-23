/-
The slots of a drawn graph as turns of arcs and components.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.Longitude
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.LaneLabels

/-!
# The turns of a drawn graph

Every slot of a drawing is reached by one arc or component in one of its turns.  The strands of
the arcs between their ends, and those of the components, are clear of the band of the coupons.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.GraphBraid.owner`, `GraphBraid.turnIndex`: who is in a slot, on which turn.

## Main results

* `FieldTheoryResults.SurgeryHQFT.GraphBraid.owner_eq`: they are unique.
* `FieldTheoryResults.SurgeryHQFT.GraphBraid.isClearAt_arc`, `GraphBraid.isClearAt_component`: clearness.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT Braid
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}

namespace GraphBraid

variable (Q : GraphBraid P)

/-- The first slot of an arc or a component. -/
def rootSlot : P.graph.Arc ⊕ Fin Q.components → Fin Q.slots :=
  Sum.elim Q.slot Q.componentSlot

/-- The number of turns of an arc or a component. -/
def turnCount : P.graph.Arc ⊕ Fin Q.components → ℕ :=
  Sum.elim Q.turns fun c => Function.minimalPeriod (strandPerm Q.word) (Q.componentSlot c)

/-- Arcs start at different slots. -/
theorem slot_injective : Function.Injective Q.slot := fun a a' h => by
  obtain ⟨c, i⟩ := a
  obtain ⟨c', i'⟩ := a'
  have e := congrArg Fin.val h
  rw [Q.slot_eq, Q.slot_eq] at e
  simp only at e
  by_cases hc : c = c'
  · subst hc
    obtain rfl : i = i' := Fin.ext (by omega)
    rfl
  · exfalso
    have key : ∀ l : List (Fin P.graph.coupons), c ∈ l → c' ∈ l →
        P.firstSlot (l.map (Sum.inl (β := PUnit.{1}))) c + P.graph.size c ≤
            P.firstSlot (l.map (Sum.inl (β := PUnit.{1}))) c' ∨
          P.firstSlot (l.map (Sum.inl (β := PUnit.{1}))) c' + P.graph.size c' ≤
            P.firstSlot (l.map (Sum.inl (β := PUnit.{1}))) c := by
      intro l
      induction l with
      | nil => simp
      | cons b l ih =>
        intro h₁ h₂
        simp only [List.map_cons, Filling.firstSlot]
        by_cases hb : b = c
        · subst hb
          left
          simp [hc]
        · by_cases hb' : b = c'
          · subst hb'
            right
            simp [hb]
          · simp only [hb, hb', if_false]
            rcases ih ((List.mem_cons.1 h₁).resolve_left (Ne.symm hb))
              ((List.mem_cons.1 h₂).resolve_left (Ne.symm hb')) with h | h <;> omega
    have := key _ (List.mem_finRange c) (List.mem_finRange c')
    simp only [Filling.portStart] at e
    have := i.isLt
    have := i'.isLt
    omega

/-- Every slot is on a turn of an arc or a component. -/
theorem exists_turn (i : Fin Q.slots) : ∃ o, ∃ j, j < Q.turnCount o ∧
    (strandPerm Q.word ^ j) (Q.rootSlot o) = i := by
  rcases Q.cover i with ⟨a, j, hj, e⟩ | ⟨c, hc⟩
  · exact ⟨.inl a, j, hj, e⟩
  · obtain ⟨j, hj⟩ := hc.exists_nat_pow_eq
    refine ⟨.inr c, j % Function.minimalPeriod (strandPerm Q.word) (Q.componentSlot c),
      Nat.mod_lt _ (ClosedBraid.minimalPeriod_pos _ _), ?_⟩
    rw [← hj, Equiv.Perm.coe_pow, Equiv.Perm.coe_pow]
    exact Function.iterate_mod_minimalPeriod_eq

/-- The arc or component in a slot. -/
def owner (i : Fin Q.slots) : P.graph.Arc ⊕ Fin Q.components :=
  (Q.exists_turn i).choose

/-- The turn on which it is there. -/
def turnIndex (i : Fin Q.slots) : ℕ :=
  (Q.exists_turn i).choose_spec.choose

/-- The turn is one of its turns. -/
theorem turnIndex_lt (i : Fin Q.slots) : Q.turnIndex i < Q.turnCount (Q.owner i) :=
  (Q.exists_turn i).choose_spec.choose_spec.1

/-- The slot is reached on this turn. -/
theorem pow_turnIndex (i : Fin Q.slots) :
    (strandPerm Q.word ^ Q.turnIndex i) (Q.rootSlot (Q.owner i)) = i :=
  (Q.exists_turn i).choose_spec.choose_spec.2

/-- Two turns in one slot are one. -/
theorem turn_unique {o o' : P.graph.Arc ⊕ Fin Q.components} {j j' : ℕ} (hj : j < Q.turnCount o)
    (hj' : j' < Q.turnCount o')
    (e : (strandPerm Q.word ^ j) (Q.rootSlot o) = (strandPerm Q.word ^ j') (Q.rootSlot o')) :
    o = o' ∧ j = j' := by
  wlog hle : j ≤ j' generalizing o o' j j'
  · exact (this hj' hj e.symm (Nat.le_of_not_le hle)).imp Eq.symm Eq.symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [pow_add, Equiv.Perm.mul_apply] at e
  have e' : Q.rootSlot o = (strandPerm Q.word ^ d) (Q.rootSlot o') := Equiv.injective _ e
  have hsame : (strandPerm Q.word).SameCycle (Q.rootSlot o') (Q.rootSlot o) :=
    ⟨d, by rw [zpow_natCast, ← e']⟩
  rcases o with a | c <;> rcases o' with a' | c'
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp only [rootSlot, Sum.elim_inl, pow_zero, Equiv.Perm.one_apply] at e'
      exact ⟨by rw [Q.slot_injective e'], rfl⟩
    · exact absurd e'.symm (Q.turns_between a' d hd (lt_of_le_of_lt (Nat.le_add_left _ _) hj') a)
  · exact absurd hsame (Q.componentSlot_off c' a)
  · exact absurd hsame.symm (Q.componentSlot_off c a')
  · obtain rfl := Q.componentSlot_unique c' c hsame
    refine ⟨rfl, ?_⟩
    have hd : d < Function.minimalPeriod (strandPerm Q.word) (Q.componentSlot c') :=
      lt_of_le_of_lt (Nat.le_add_left _ _) hj'
    rcases Nat.eq_zero_or_pos d with rfl | hpos
    · rfl
    · refine absurd ?_ (Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod hpos.ne' hd)
      show (strandPerm Q.word)^[d] (Q.componentSlot c') = Q.componentSlot c'
      rw [← Equiv.Perm.coe_pow]
      exact e'.symm

/-- The slot reached on a turn has that owner and turn. -/
theorem owner_eq {o : P.graph.Arc ⊕ Fin Q.components} {j : ℕ} {i : Fin Q.slots}
    (hj : j < Q.turnCount o) (e : (strandPerm Q.word ^ j) (Q.rootSlot o) = i) :
    Q.owner i = o ∧ Q.turnIndex i = j :=
  Q.turn_unique (Q.turnIndex_lt i) hj ((Q.pow_turnIndex i).trans e.symm)

/-- The slot after a last turn of an arc is that of its end. -/
theorem pow_turns (a : P.graph.Arc) :
    (strandPerm Q.word ^ Q.turnCount (Sum.inl a)) (Q.rootSlot (Sum.inl a)) =
      Q.slot (P.graph.perm a) :=
  Q.turns_end a

/-- **An arc is clear between its ends.** -/
theorem isClearAt_arc (a : P.graph.Arc) {θ : ℝ}
    (hθ : θ ∈ Ioo (Real.pi / 4) ((Q.turns a : ℝ) * (2 * Real.pi) - Real.pi / 4)) :
    IsClearAt Q.word Q.first (Q.first + P.ports) (Q.slot a) θ := by
  rcases lt_or_ge (Real.cos θ) (√2 / 2) with hc | hc
  · exact Or.inl hc
  obtain ⟨j, hj⟩ := exists_abs_sub_le_of_cos_le (θ := θ) (a := Real.pi / 4)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by rwa [Real.cos_pi_div_four])
  obtain ⟨h₁, h₂⟩ := abs_le.1 hj
  have hp := Real.two_pi_pos
  have hj0 : (0 : ℝ) < j := pos_of_mul_pos_left (by linarith [hθ.1]) hp.le
  have hjr : (j : ℝ) < Q.turns a := lt_of_mul_lt_mul_right (by linarith [hθ.2]) hp.le
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i :=
    ⟨j.toNat, (Int.toNat_of_nonneg (by exact_mod_cast hj0.le)).symm⟩
  have hi0 : 0 < i := by exact_mod_cast hj0
  have hir : i < Q.turns a := by exact_mod_cast hjr
  rw [IsClearAt, drawnPoint_of_abs_sub_le Q.word _ (i : ℤ)
    (le_trans hj (by linarith [Real.pi_pos])),
    zpow_natCast, Complex.natCast_re]
  refine Or.inr ?_
  by_contra hcon
  push Not at hcon
  have h₃ : Q.first < ((strandPerm Q.word ^ i) (Q.slot a) : ℕ) + 1 := by exact_mod_cast hcon.1
  have h₄ : ((strandPerm Q.word ^ i) (Q.slot a) : ℕ) < Q.first + P.ports := by
    exact_mod_cast hcon.2
  obtain ⟨a', ha'⟩ := Q.exists_slot_eq (by omega) h₄
  exact Q.turns_between a i hi0 hir a' ha'.symm

/-- **A component is clear everywhere.** -/
theorem isClearAt_component (c : Fin Q.components) (θ : ℝ) :
    IsClearAt Q.word Q.first (Q.first + P.ports) (Q.componentSlot c) θ := by
  rcases lt_or_ge (Real.cos θ) (√2 / 2) with hc | hc
  · exact Or.inl hc
  · exact Or.inr (Q.componentSlot_outside c (le_trans (by positivity) hc))

/-- The stretch on which an arc or component is clear. -/
def clearStretch : P.graph.Arc ⊕ Fin Q.components → Set ℝ :=
  Sum.elim (fun a => Ioo (Real.pi / 4) ((Q.turns a : ℝ) * (2 * Real.pi) - Real.pi / 4))
    fun _ => univ

/-- Clear stretches are convex. -/
theorem convex_clearStretch : ∀ o, Convex ℝ (Q.clearStretch o)
  | .inl _ => convex_Ioo _ _
  | .inr _ => convex_univ

/-- The clear stretches are clear. -/
theorem isClearAt_of_mem : ∀ o θ, θ ∈ Q.clearStretch o →
    IsClearAt Q.word Q.first (Q.first + P.ports) (Q.rootSlot o) θ
  | .inl a, _, h => Q.isClearAt_arc a h
  | .inr c, θ, _ => Q.isClearAt_component c θ

/-- The start of the word on each turn is clear. -/
theorem top_mem_clearStretch : ∀ (o : P.graph.Arc ⊕ Fin Q.components) (j : ℕ),
    j < Q.turnCount o → Real.pi / 2 + (j : ℝ) * (2 * Real.pi) ∈ Q.clearStretch o
  | .inl a, j, h => by
    have h' : (j : ℝ) + 1 ≤ Q.turns a := by exact_mod_cast h
    have := Real.pi_pos
    exact ⟨by nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)], by nlinarith⟩
  | .inr _, _, _ => mem_univ _

/-- The end of the word on each turn is clear. -/
theorem bottom_mem_clearStretch : ∀ (o : P.graph.Arc ⊕ Fin Q.components) (j : ℕ),
    j < Q.turnCount o →
      -(Real.pi / 2) + ((j + 1 : ℕ) : ℝ) * (2 * Real.pi) ∈ Q.clearStretch o
  | .inl a, j, h => by
    have h' : (j : ℝ) + 1 ≤ Q.turns a := by exact_mod_cast h
    have := Real.pi_pos
    push_cast
    exact ⟨by nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)], by nlinarith⟩
  | .inr _, _, _ => mem_univ _

end GraphBraid

end FieldTheoryResults.SurgeryHQFT

end
