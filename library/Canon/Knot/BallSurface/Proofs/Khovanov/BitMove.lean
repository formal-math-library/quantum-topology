/-
One edge of the cube, or one saddle, read on bit masks of labelled points.
-/
import Canon.Other.Proofs.LinkHomology.Khovanov.Algebra
import Mathlib.Data.Nat.Bitwise

/-!
# A merge or split on bit masks

A labelling of circles is kept as the mask of the points on circles labelled `1`.  From the masks
of the circles through the two ends before and after a merge or a split, the labellings with
non-zero coefficient are read by bit operations.  This makes explicit chains checkable by
evaluation.

## Main results

* `FarFloer.HaydenSundberg.frobeniusEdge_eq_count`.
-/

noncomputable section

open Canon.LinkHomology

namespace FarFloer.HaydenSundberg

/-- The points of `o` that are not in `m`. -/
def clearBits (o m : ℕ) : ℕ := o ^^^ (o &&& m)

theorem testBit_clearBits (o m i : ℕ) :
    (clearBits o m).testBit i = (o.testBit i && !m.testBit i) := by
  simp only [clearBits, Nat.testBit_xor, Nat.testBit_and]
  cases o.testBit i <;> cases m.testBit i <;> rfl

/-- The labellings to which a merge or split sends the labelling `o`: `s₀` and `s₂` are the
circles through the ends `x₀` and `x₂` before, `t₀` and `t₂` those after, `y₂` the second end
after.  There is no answer if the circles after are not the union, or the parts, of those
before. -/
def moveImage (s₀ s₂ t₀ t₂ x₀ x₂ y₂ o : ℕ) : Option (List ℕ) :=
  if s₀.testBit x₂ then
    if t₀.testBit y₂ then some []
    else if s₀ == t₀ ||| t₂ then
      if o.testBit x₀ then some [clearBits o t₂, clearBits o t₀] else some [o]
    else none
  else if t₀ == s₀ ||| s₂ then
    if o.testBit x₀ then if o.testBit x₂ then some [o] else some [clearBits o t₀]
    else if o.testBit x₂ then some [clearBits o t₀] else some []
  else none

variable {R : Type*} [CommRing R] {Z C C' : Type*} [DecidableEq C] [DecidableEq C']

/-- The labels agree on the circles away from the two ends. -/
def AgreeAway (c : Z → C) (c' : Z → C') (a b : Z) (l : C → KhovanovLabel)
    (l' : C' → KhovanovLabel) : Prop :=
  ∀ z, c z ≠ c a → c z ≠ c b → l' (c' z) = l (c z)

open Classical in
/-- The coefficient of the labelling `l'` in the image of `l` under the merge or split at the
ends `a` and `b`, which become `a'` and `b'`. -/
def frobeniusEdge (R : Type*) [CommRing R] (c : Z → C) (c' : Z → C') (a b a' b' : Z)
    (l : C → KhovanovLabel) (l' : C' → KhovanovLabel) : R :=
  if AgreeAway c c' a b l l' then
    if c a ≠ c b then frobeniusMul 0 0 (l (c a)) (l (c b)) (l' (c' a'))
    else if c' a' ≠ c' b' then frobeniusComul 0 0 (l (c a)) (l' (c' a')) (l' (c' b'))
    else 0
  else 0

/-- A mask carries the points on circles labelled `1`. -/
structure IsLabelMask (idx : Z → ℕ) (P : ℕ) (c : Z → C) (l : C → KhovanovLabel) (o : ℕ) : Prop where
  lt : o < 2 ^ P
  testBit_eq : ∀ z, o.testBit (idx z) = decide (l (c z) = .one)

/-- A mask is the circle through a point. -/
def IsCircleMask (idx : Z → ℕ) (c : Z → C) (z : Z) (m : ℕ) : Prop :=
  ∀ w, m.testBit (idx w) = decide (c w = c z)

omit [DecidableEq C] in
theorem IsLabelMask.eq_iff {idx : Z → ℕ} {P : ℕ} {c : Z → C} {l : C → KhovanovLabel} {o : ℕ}
    (h : IsLabelMask idx P c l o) (hsurj : ∀ i < P, ∃ z, idx z = i) {o' : ℕ} (ho' : o' < 2 ^ P) :
    o = o' ↔ ∀ z, o'.testBit (idx z) = decide (l (c z) = .one) := by
  refine ⟨fun e z => e ▸ h.testBit_eq z, fun hz => Nat.eq_of_testBit_eq fun i => ?_⟩
  rcases lt_or_ge i P with hi | hi
  · obtain ⟨z, rfl⟩ := hsurj i hi
    rw [h.testBit_eq, hz]
  · rw [Nat.testBit_lt_two_pow (h.lt.trans_le (Nat.pow_le_pow_right (Nat.succ_pos 1) hi)),
      Nat.testBit_lt_two_pow (ho'.trans_le (Nat.pow_le_pow_right (Nat.succ_pos 1) hi))]

theorem clearBits_lt {o m P : ℕ} (ho : o < 2 ^ P) : clearBits o m < 2 ^ P :=
  Nat.xor_lt_two_pow ho (lt_of_le_of_lt Nat.and_le_left ho)

/-- **One move on bit masks.**  Where `moveImage` answers, the coefficient of a labelling is the
number of times its mask is in the answer. -/
theorem frobeniusEdge_eq_count {idx : Z → ℕ} {P : ℕ} (hsurj : ∀ i < P, ∃ z, idx z = i)
    {c : Z → C} {c' : Z → C'} {a b a' b' : Z} {l : C → KhovanovLabel}
    {l' : C' → KhovanovLabel} {o o' s₀ s₂ t₀ t₂ : ℕ} (ho : IsLabelMask idx P c l o)
    (ho' : IsLabelMask idx P c' l' o') (hs₀ : IsCircleMask idx c a s₀)
    (hs₂ : IsCircleMask idx c b s₂) (ht₀ : IsCircleMask idx c' a' t₀)
    (ht₂ : IsCircleMask idx c' b' t₂) {L : List ℕ}
    (h : moveImage s₀ s₂ t₀ t₂ (idx a) (idx b) (idx b') o = some L) :
    frobeniusEdge R c c' a b a' b' l l' = (L.count o' : R) := by
  classical
  have hab : s₀.testBit (idx b) = decide (c b = c a) := hs₀ b
  have hab' : t₀.testBit (idx b') = decide (c' b' = c' a') := ht₀ b'
  have hla := ho.testBit_eq a
  have hlb := ho.testBit_eq b
  have hcand : ∀ m, (o' = clearBits o m ↔
      ∀ z, (o.testBit (idx z) && !m.testBit (idx z)) = decide (l' (c' z) = .one)) := fun m => by
    rw [ho'.eq_iff hsurj (clearBits_lt ho.lt)]
    simp only [testBit_clearBits]
  have hsame : o' = o ↔ ∀ z, decide (l (c z) = .one) = decide (l' (c' z) = .one) := by
    rw [ho'.eq_iff hsurj ho.lt]
    simp only [ho.testBit_eq]
  have hlab : ∀ v : KhovanovLabel, v = .one ∨ v = .x := fun v => by cases v <;> simp
  have heq : ∀ v w : KhovanovLabel, decide (v = .one) = decide (w = .one) → v = w := fun v w => by
    cases v <;> cases w <;> simp
  by_cases hc : c b = c a
  · simp only [moveImage, hab, hc, decide_true, if_true] at h
    by_cases hc' : c' b' = c' a'
    · simp only [hab', hc', decide_true, if_true, Option.some.injEq] at h
      subst h
      simp [frobeniusEdge, hc, hc']
    · simp only [hab', hc', decide_false, Bool.false_eq_true, if_false] at h
      split at h
      · next e =>
        have hu : ∀ z, (c z = c a ↔ c' z = c' a' ∨ c' z = c' b') := fun z => by
          have := congrArg (fun m => m.testBit (idx z)) (eq_of_beq e)
          simpa only [Nat.testBit_or, hs₀ z, ht₀ z, ht₂ z, ← Bool.decide_or,
            decide_eq_decide] using this
        have hagree : AgreeAway c c' a b l l' ↔
            ∀ z, c' z ≠ c' a' → c' z ≠ c' b' → l' (c' z) = l (c z) := by
          refine forall_congr' fun z => ?_
          simp only [ne_eq, hc, hu z]
          tauto
        have key : ∀ z, c' z = c' a' ∨ c' z = c' b' → l (c z) = l (c a) := fun z hz => by
          rw [(hu z).2 hz]
        unfold frobeniusEdge
        rw [if_neg (not_not.2 hc.symm), if_pos (fun e => hc' e.symm)]
        rcases hlab (l (c a)) with hl | hl <;> rw [hla, hl] at h <;>
          simp only [decide_true, reduceCtorEq, decide_false, Bool.false_eq_true, if_true, if_false,
            Option.some.injEq] at h <;> subst h <;> rw [hl] at key ⊢
        · have e0 : o' = clearBits o t₀ ↔
              AgreeAway c c' a b l l' ∧ l' (c' a') = .x ∧ l' (c' b') = .one := by
            rw [hcand, hagree]
            constructor
            · intro H
              refine ⟨fun z h1 h2 => ?_, ?_, ?_⟩
              · have := H z
                rw [ho.testBit_eq, ht₀ z] at this
                refine (heq _ _ ?_).symm
                simpa [h1, h2] using this
              · have := H a'
                rw [ho.testBit_eq, ht₀ a', key a' (Or.inl rfl)] at this
                rcases hlab (l' (c' a')) with e2 | e2 <;>
                  simp [e2] at this ⊢
              · have := H b'
                rw [ho.testBit_eq, ht₀ b', key b' (Or.inr rfl)] at this
                rcases hlab (l' (c' b')) with e2 | e2 <;>
                  simp [e2, hc'] at this ⊢
            · rintro ⟨H, h1, h2⟩ z
              rw [ho.testBit_eq, ht₀ z]
              by_cases ha : c' z = c' a'
              · simp [ha, h1]
              by_cases hb : c' z = c' b'
              · simp [key z (Or.inr hb), hb, h2, hc']
              simp [H z ha hb, ha]
          have e2 : o' = clearBits o t₂ ↔
              AgreeAway c c' a b l l' ∧ l' (c' a') = .one ∧ l' (c' b') = .x := by
            rw [hcand, hagree]
            constructor
            · intro H
              refine ⟨fun z h1 h2 => ?_, ?_, ?_⟩
              · have := H z
                rw [ho.testBit_eq, ht₂ z] at this
                refine (heq _ _ ?_).symm
                simpa [h1, h2] using this
              · have := H a'
                rw [ho.testBit_eq, ht₂ a', key a' (Or.inl rfl)] at this
                rcases hlab (l' (c' a')) with e2 | e2 <;>
                  simp [e2, Ne.symm hc'] at this ⊢
              · have := H b'
                rw [ho.testBit_eq, ht₂ b', key b' (Or.inr rfl)] at this
                rcases hlab (l' (c' b')) with e2 | e2 <;>
                  simp [e2] at this ⊢
            · rintro ⟨H, h1, h2⟩ z
              rw [ho.testBit_eq, ht₂ z]
              by_cases hb : c' z = c' b'
              · simp [hb, h2]
              by_cases ha : c' z = c' a'
              · simp [key z (Or.inl ha), ha, h1, Ne.symm hc']
              simp [H z ha hb, hb]
          simp only [List.count_cons, List.count_nil, beq_iff_eq, eq_comm (b := o'), e0, e2]
          by_cases H : AgreeAway c c' a b l l'
          · rcases hlab (l' (c' a')) with h1 | h1 <;> rcases hlab (l' (c' b')) with h2 | h2 <;>
              simp [H, h1, h2, frobeniusComul]
          · simp [H]
        · have e0 : o' = o ↔
              AgreeAway c c' a b l l' ∧ l' (c' a') = .x ∧ l' (c' b') = .x := by
            rw [hsame, hagree]
            constructor
            · intro H
              refine ⟨fun z h1 h2 => ?_, ?_, ?_⟩
              · have := H z
                refine (heq _ _ ?_).symm
                simpa [h1, h2] using this
              · have := H a'
                rw [key a' (Or.inl rfl)] at this
                rcases hlab (l' (c' a')) with e2 | e2 <;>
                  simp [e2] at this ⊢
              · have := H b'
                rw [key b' (Or.inr rfl)] at this
                rcases hlab (l' (c' b')) with e2 | e2 <;>
                  simp [e2] at this ⊢
            · rintro ⟨H, h1, h2⟩ z
              by_cases ha : c' z = c' a'
              · simp [key z (Or.inl ha), ha, h1]
              by_cases hb : c' z = c' b'
              · simp [key z (Or.inr hb), hb, h2]
              simp [H z ha hb]
          simp only [List.count_cons, List.count_nil, beq_iff_eq, eq_comm (b := o'), e0]
          by_cases H : AgreeAway c c' a b l l'
          · rcases hlab (l' (c' a')) with h1 | h1 <;> rcases hlab (l' (c' b')) with h2 | h2 <;>
              simp [H, h1, h2, frobeniusComul]
          · simp [H]
      · simp at h
  · simp only [moveImage, hab, hc, decide_false, Bool.false_eq_true, if_false] at h
    split at h
    · next e =>
      have hu : ∀ z, (c' z = c' a' ↔ c z = c a ∨ c z = c b) := fun z => by
        have := congrArg (fun m => m.testBit (idx z)) (eq_of_beq e)
        simpa only [Nat.testBit_or, hs₀ z, hs₂ z, ht₀ z, ← Bool.decide_or,
          decide_eq_decide] using this
      have e0 : o' = clearBits o t₀ ↔ AgreeAway c c' a b l l' ∧ l' (c' a') = .x := by
        rw [hcand]
        constructor
        · intro H
          refine ⟨fun z h1 h2 => ?_, ?_⟩
          · have := H z
            rw [ho.testBit_eq, ht₀ z] at this
            have hn : ¬ c' z = c' a' := fun e => ((hu z).1 e).elim h1 h2
            refine (heq _ _ ?_).symm
            simpa [hn] using this
          · have := H a'
            rw [ht₀ a'] at this
            rcases hlab (l' (c' a')) with e2 | e2 <;> simp [e2] at this ⊢
        · rintro ⟨H, h1⟩ z
          rw [ho.testBit_eq, ht₀ z]
          by_cases ha : c' z = c' a'
          · simp [ha, h1]
          simp [H z (fun e => ha ((hu z).2 (Or.inl e))) (fun e => ha ((hu z).2 (Or.inr e))), ha]
      have e1 : o.testBit (idx a) = true → o.testBit (idx b) = true →
          (o' = o ↔ AgreeAway c c' a b l l' ∧ l' (c' a') = .one) := fun ha hb => by
        rw [hla, decide_eq_true_eq] at ha
        rw [hlb, decide_eq_true_eq] at hb
        have key : ∀ z, c' z = c' a' → l (c z) = .one := fun z hz => by
          rcases (hu z).1 hz with e | e <;> rw [e] <;> assumption
        rw [hsame]
        constructor
        · intro H
          refine ⟨fun z h1 h2 => ?_, ?_⟩
          · have := H z
            exact (heq _ _ this).symm
          · have := H a'
            rw [key a' rfl] at this
            simpa using this.symm
        · rintro ⟨H, h1⟩ z
          by_cases hz : c' z = c' a'
          · simp [key z hz, hz, h1]
          simp [H z (fun e => hz ((hu z).2 (Or.inl e))) (fun e => hz ((hu z).2 (Or.inr e)))]
      unfold frobeniusEdge
      rw [if_pos (fun e => hc e.symm)]
      rcases hlab (l (c a)) with h1 | h1 <;> rcases hlab (l (c b)) with h2 | h2 <;>
        simp only [hla, hlb, h1, h2, decide_true, reduceCtorEq, decide_false, Bool.false_eq_true,
          if_true, if_false, Option.some.injEq] at h <;> subst h <;>
        simp only [List.count_cons, List.count_nil, beq_iff_eq, eq_comm (b := o'), h1, h2]
      · simp only [e1 (by simp [hla, h1]) (by simp [hlb, h2])]
        by_cases H : AgreeAway c c' a b l l'
        · rcases hlab (l' (c' a')) with h3 | h3 <;> simp [H, h3, frobeniusMul]
        · simp [H]
      all_goals
        try simp only [e0]
        by_cases H : AgreeAway c c' a b l l'
        · rcases hlab (l' (c' a')) with h3 | h3 <;> simp [H, h3, frobeniusMul]
        · simp [H]
    · simp at h

end FarFloer.HaydenSundberg

end
