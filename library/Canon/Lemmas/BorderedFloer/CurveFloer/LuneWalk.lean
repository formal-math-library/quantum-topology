/-
Walks of meanders along the axis: gaps, sides, restriction, reversal, removal of an empty gap.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LuneWord
import Mathlib.Data.Set.Function
import Mathlib.Algebra.Group.Nat.Even

/-!
# Walks along the axis

The places `w i, …, w j` at which a line passes the axis form a meander walk if they are different
and two steps on one side, that is two steps with indices of one parity, do not cross.  A step
whose gap, the open interval between its ends, contains no place of the walk can be pushed across
the axis; this removes the step and joins its two neighbours.

## Main definitions

* `BorderedFloer.CurveFloer.InGap`: being strictly between the ends of a step.
* `BorderedFloer.CurveFloer.IsMeanderWalk`: meander walks.
* `BorderedFloer.CurveFloer.GapFree`: steps with an empty gap.
* `BorderedFloer.CurveFloer.StepForward`: forward steps, the sides alternating with the parity.
* `BorderedFloer.CurveFloer.removeStep`: the walk after removing a step.
-/

namespace BorderedFloer.CurveFloer

variable {w : ℕ → ℝ} {i j : ℕ}

/-- `v` lies strictly between the ends of the step `a`. -/
def InGap (w : ℕ → ℝ) (a : ℕ) (v : ℝ) : Prop :=
  (w a < v ∧ v < w (a + 1)) ∨ (w (a + 1) < v ∧ v < w a)

/-- A point different from two others is between them if it is not on the same side of both. -/
theorem between_iff {a b v : ℝ} (ha : v ≠ a) (hb : v ≠ b) :
    ((a < v ∧ v < b) ∨ (b < v ∧ v < a)) ↔ ¬(a < v ↔ b < v) := by
  rcases ha.lt_or_gt with h | h <;> rcases hb.lt_or_gt with h' | h' <;>
    simp [h, h', h.not_gt, h'.not_gt]

/-- An end of a step is not in its gap. -/
theorem not_inGap_left (w : ℕ → ℝ) (a : ℕ) : ¬InGap w a (w a) := by
  simp [InGap]

/-- An end of a step is not in its gap. -/
theorem not_inGap_right (w : ℕ → ℝ) (a : ℕ) : ¬InGap w a (w (a + 1)) := by
  simp [InGap]

/-- The gap of a step with both ends in another gap lies in that gap. -/
theorem InGap.mono {a b : ℕ} {v : ℝ} (h : InGap w b v)
    (h₁ : InGap w a (w b) ∨ w b = w a ∨ w b = w (a + 1))
    (h₂ : InGap w a (w (b + 1)) ∨ w (b + 1) = w a ∨ w (b + 1) = w (a + 1)) : InGap w a v := by
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases h₁ with (⟨p, p'⟩ | ⟨p, p'⟩) | p | p <;>
    rcases h₂ with (⟨q, q'⟩ | ⟨q, q'⟩) | q | q <;>
    first
    | exact Or.inl ⟨by linarith, by linarith⟩
    | exact Or.inr ⟨by linarith, by linarith⟩

/-- A meander walk from `i` to `j`: different places, and steps on one side do not cross. -/
structure IsMeanderWalk (w : ℕ → ℝ) (i j : ℕ) : Prop where
  /-- The places are different. -/
  injOn : Set.InjOn w (Set.Icc i j)
  /-- Two steps of one parity do not cross. -/
  noncrossing : ∀ a b, i ≤ a → a < j → i ≤ b → b < j → a ≠ b → Even (a + b) →
    (InGap w a (w b) ↔ InGap w a (w (b + 1)))

/-- Different indices give different places. -/
theorem IsMeanderWalk.ne (hw : IsMeanderWalk w i j) {a b : ℕ} (ha : i ≤ a) (ha' : a ≤ j)
    (hb : i ≤ b) (hb' : b ≤ j) (hab : a ≠ b) : w a ≠ w b :=
  fun h => hab (hw.injOn ⟨ha, ha'⟩ ⟨hb, hb'⟩ h)

/-- A part of a meander walk is a meander walk. -/
theorem IsMeanderWalk.mono (hw : IsMeanderWalk w i j) {i' j' : ℕ} (hi : i ≤ i') (hj : j' ≤ j) :
    IsMeanderWalk w i' j' where
  injOn := hw.injOn.mono (Set.Icc_subset_Icc hi hj)
  noncrossing a b ha ha' hb hb' :=
    hw.noncrossing a b (hi.trans ha) (ha'.trans_le hj) (hi.trans hb) (hb'.trans_le hj)

/-- Gaps after reflecting the axis. -/
theorem inGap_neg {a : ℕ} {v : ℝ} : InGap (-w) a (-v) ↔ InGap w a v := by
  simp only [InGap, Pi.neg_apply, neg_lt_neg_iff]
  tauto

/-- A meander walk reflected is a meander walk. -/
theorem IsMeanderWalk.neg (hw : IsMeanderWalk w i j) : IsMeanderWalk (-w) i j where
  injOn := fun _ ha _ hb h => hw.injOn ha hb (neg_injective h)
  noncrossing a b ha ha' hb hb' hab he := by
    simpa only [Pi.neg_apply, inGap_neg] using hw.noncrossing a b ha ha' hb hb' hab he

/-- The gap of the step `a` contains no place of the walk from `i` to `j`. -/
def GapFree (w : ℕ → ℝ) (i j a : ℕ) : Prop :=
  ∀ v, i ≤ v → v ≤ j → ¬InGap w a (w v)

/-- An empty gap stays empty in a part of the walk. -/
theorem GapFree.mono {a : ℕ} (h : GapFree w i j a) {i' j' : ℕ} (hi : i ≤ i') (hj : j' ≤ j) :
    GapFree w i' j' a := fun v hv hv' => h v (hi.trans hv) (hv'.trans hj)

/-- An empty gap stays empty after reflecting the axis. -/
theorem GapFree.neg {a : ℕ} (h : GapFree w i j a) : GapFree (-w) i j a := fun v hv hv' hg =>
  h v hv hv' (by simpa only [Pi.neg_apply, inGap_neg] using hg)

/-- The side of the step `a`, when the sides alternate and `s` is that of the step `0`. -/
def sideAt (s : Bool) (a : ℕ) : Bool :=
  if Even a then s else !s

/-- The sides alternate. -/
theorem sideAt_succ (s : Bool) (a : ℕ) : sideAt s (a + 1) = !sideAt s a := by
  by_cases h : Even a <;> simp [sideAt, h, Nat.even_add_one]

/-- Steps of one parity are on one side. -/
theorem sideAt_eq_of_even_add {s : Bool} {a b : ℕ} (h : Even (a + b)) :
    sideAt s a = sideAt s b := by
  simp [sideAt, Nat.even_add.1 h]

/-- The step `a` runs forward on its side. -/
def StepForward (w : ℕ → ℝ) (s : Bool) (a : ℕ) : Prop :=
  Forward w (sideAt s a) a (a + 1)

/-- Forward on the other side is backward on this one. -/
theorem forward_not_iff {up : Bool} {a b : ℕ} : Forward w (!up) a b ↔ Forward w up b a := by
  cases up <;> simp [Forward]

/-- Forward after reflecting the axis is forward on the other side. -/
theorem forward_neg {up : Bool} {a b : ℕ} : Forward (-w) up a b ↔ Forward w (!up) a b := by
  cases up <;> simp [Forward]

/-- Between different places exactly one direction is forward. -/
theorem forward_iff_not_forward {up : Bool} {a b : ℕ} (h : w a ≠ w b) :
    Forward w up a b ↔ ¬Forward w up b a := by
  cases up <;> simp [Forward, not_lt]
  · exact ⟨le_of_lt, fun h' => lt_of_le_of_ne h' (Ne.symm h)⟩
  · exact ⟨le_of_lt, fun h' => lt_of_le_of_ne h' h⟩

/-- The index in the old walk of the index `k` after the step `t` is removed. -/
def oldIndex (t k : ℕ) : ℕ :=
  if k < t then k else k + 2

/-- The index after the step `t` is removed of the index `k`; the two neighbours of the step
become one. -/
def newIndex (t k : ℕ) : ℕ :=
  if k < t then k else k - 2

/-- The walk after the step `t` is removed. -/
def removeStep (w : ℕ → ℝ) (t : ℕ) : ℕ → ℝ :=
  w ∘ oldIndex t

/-- Places that are left keep their position on the axis. -/
theorem removeStep_newIndex (w : ℕ → ℝ) {t k : ℕ} (h₁ : k ≠ t) (h₂ : k ≠ t + 1) :
    removeStep w t (newIndex t k) = w k := by
  simp only [removeStep, Function.comp_apply, oldIndex, newIndex]
  congr 1
  split_ifs <;> omega

/-- Removing a step commutes with reflecting the axis. -/
theorem removeStep_neg (w : ℕ → ℝ) (t : ℕ) : removeStep (-w) t = -removeStep w t :=
  rfl

/-- A place outside an empty gap is on the same side of both of its ends. -/
theorem GapFree.lt_iff {t : ℕ} {v : ℝ}
    (h : v ≠ w t ∧ v ≠ w (t + 1) ∧ ¬InGap w t v) : w t < v ↔ w (t + 1) < v :=
  not_not.1 (mt (between_iff h.1 h.2.1).2 h.2.2)

/-- Of two different places the second is smaller unless the first is. -/
theorem lt_iff_not_lt {a b : ℝ} (h : a ≠ b) : a < b ↔ ¬b < a :=
  ⟨fun h' => h'.not_gt, fun h' => h.lt_or_gt.resolve_right h'⟩

/-- Two pairs of intervals joined across a gap that separates nothing. -/
theorem iff_of_joined {e p q f e' p' q' f' : Prop} (h₁ : ¬(e ↔ p) ↔ ¬(e' ↔ p'))
    (h₂ : ¬(q ↔ f) ↔ ¬(q' ↔ f')) (h : p ↔ q) (h' : p' ↔ q') : ¬(e ↔ f) ↔ ¬(e' ↔ f') := by
  grind

/-- Removing an interior step with an empty gap leaves a meander walk. -/
theorem IsMeanderWalk.removeStep_of_gapFree (hw : IsMeanderWalk w i j) {t : ℕ} (ht : i < t) (ht' : t + 1 < j)
    (hfree : GapFree w i j t) : IsMeanderWalk (removeStep w t) i (j - 2) := by
  have hidx : ∀ k, i ≤ k → k ≤ j - 2 → i ≤ oldIndex t k ∧ oldIndex t k ≤ j := by
    intro k hk hk'; unfold oldIndex; split_ifs <;> omega
  constructor
  · intro a ha b hb h
    have := hw.injOn (hidx a ha.1 ha.2) (hidx b hb.1 hb.2) h
    unfold oldIndex at this; split_ifs at this <;> omega
  intro a b ha ha' hb hb' hab he
  -- the places `w t`, `w (t + 1)` are on the same side of every other foot
  have hsep : ∀ c, i ≤ c → c < j → c + 1 ≠ t → c ≠ t → c ≠ t + 1 →
      (InGap w c (w t) ↔ InGap w c (w (t + 1))) := by
    intro c hc hc' h₁ h₂ h₃
    have e₁ : w c ≠ w t := hw.ne hc hc'.le ht.le (by omega) h₂
    have e₂ : w c ≠ w (t + 1) := hw.ne hc hc'.le (by omega) ht'.le h₃
    have e₃ : w (c + 1) ≠ w t := hw.ne (by omega) hc' ht.le (by omega) h₁
    have e₄ : w (c + 1) ≠ w (t + 1) := hw.ne (by omega) hc' (by omega) ht'.le (by omega)
    have g₁ := GapFree.lt_iff ⟨e₁, e₂, hfree c hc hc'.le⟩
    have g₂ := GapFree.lt_iff ⟨e₃, e₄, hfree (c + 1) (by omega) hc'⟩
    simp only [InGap]
    rw [between_iff e₁.symm e₃.symm, between_iff e₂.symm e₄.symm, lt_iff_not_lt e₁,
      lt_iff_not_lt e₂, lt_iff_not_lt e₃, lt_iff_not_lt e₄, g₁, g₂]
  have hcases : ∀ k, i ≤ k → k < j - 2 → (oldIndex t k + 1 = oldIndex t (k + 1) ∧
      (oldIndex t k + 1 < t ∨ t + 1 < oldIndex t k)) ∨ k + 1 = t := by
    intro k _ _; unfold oldIndex; split_ifs <;> omega
  have hmerged : ∀ k, k + 1 = t → oldIndex t k = t - 1 ∧ oldIndex t (k + 1) = t + 2 := by
    intro k hk; unfold oldIndex; split_ifs <;> omega
  simp only [removeStep, InGap, Function.comp_apply]
  rcases hcases a ha ha' with ⟨eA, hA⟩ | hA <;> rcases hcases b hb hb' with ⟨eB, hB⟩ | hB
  · rw [← eA, ← eB]
    have hp : Even (oldIndex t a + oldIndex t b) := by
      rw [Nat.even_iff] at he ⊢; unfold oldIndex; split_ifs <;> omega
    have := hw.noncrossing _ _ (hidx a ha ha'.le).1 (by have := hidx (a + 1) (by omega) ha'; omega)
      (hidx b hb hb'.le).1 (by have := hidx (b + 1) (by omega) hb'; omega)
      (by unfold oldIndex; split_ifs <;> omega) hp
    simpa only [InGap] using this
  · rw [← eA, (hmerged b hB).1, (hmerged b hB).2]
    have hA' := (hidx (a + 1) (by omega) ha')
    have hp : Even (oldIndex t a + (t - 1)) ∧ Even (oldIndex t a + (t + 1)) := by
      simp only [Nat.even_iff] at he ⊢; unfold oldIndex; split_ifs <;> omega
    have h₁ := hw.noncrossing (oldIndex t a) (t - 1) (hidx a ha ha'.le).1 (by omega) (by omega)
      (by omega) (by omega) hp.1
    have h₂ := hw.noncrossing (oldIndex t a) (t + 1) (hidx a ha ha'.le).1 (by omega) (by omega)
      (by omega) (by omega) hp.2
    have h₃ := hsep (oldIndex t a) (hidx a ha ha'.le).1 (by omega) (by omega) (by omega) (by omega)
    rw [show t - 1 + 1 = t by omega] at h₁
    simpa only [InGap] using h₁.trans (h₃.trans h₂)
  · rw [← eB, (hmerged a hA).1, (hmerged a hA).2]
    have hB' := (hidx (b + 1) (by omega) hb')
    have hp : Even (t - 1 + oldIndex t b) ∧ Even (t + 1 + oldIndex t b) := by
      simp only [Nat.even_iff] at he ⊢; unfold oldIndex; split_ifs <;> omega
    have h₁ := hw.noncrossing (t - 1) (oldIndex t b) (by omega) (by omega) (hidx b hb hb'.le).1
      (by omega) (by omega) hp.1
    have h₂ := hw.noncrossing (t + 1) (oldIndex t b) (by omega) (by omega) (hidx b hb hb'.le).1
      (by omega) (by omega) hp.2
    have n : ∀ k, i ≤ k → k ≤ j → k ≠ t → k ≠ t + 1 → w k ≠ w t ∧ w k ≠ w (t + 1) ∧
        ¬InGap w t (w k) := fun k hk hk' h h' =>
      ⟨hw.ne hk hk' ht.le (by omega) h, hw.ne hk hk' (by omega) ht'.le h', hfree k hk hk'⟩
    have nb := n (oldIndex t b) (hidx b hb hb'.le).1 (by omega) (by omega) (by omega)
    have nb' := n (oldIndex t b + 1) (by omega) (by omega) (by omega) (by omega)
    have nd : ∀ k, i ≤ k → k ≤ j → k ≠ t - 1 → k ≠ t + 2 → w k ≠ w (t - 1) ∧ w k ≠ w (t + 2) :=
      fun k hk hk' h h' => ⟨hw.ne hk hk' (by omega) (by omega) h,
        hw.ne hk hk' (by omega) (by omega) h'⟩
    have hne : oldIndex t b ≠ t - 1 := by unfold oldIndex; split_ifs <;> omega
    have hmod := hp.1
    rw [Nat.even_iff] at hmod
    have db := nd (oldIndex t b) (hidx b hb hb'.le).1 (by omega) (by omega) (by omega)
    have db' := nd (oldIndex t b + 1) (by omega) (by omega) (by omega) (by omega)
    simp only [InGap, show t - 1 + 1 = t by omega, show t + 1 + 1 = t + 2 by omega] at h₁ h₂ nb nb'
    rw [between_iff db.1 db.2, between_iff db'.1 db'.2]
    rw [between_iff db.1 nb.1, between_iff db'.1 nb'.1] at h₁
    rw [between_iff nb.2.1 db.2, between_iff nb'.2.1 db'.2] at h₂
    exact iff_of_joined h₁ h₂ (GapFree.lt_iff nb) (GapFree.lt_iff nb')
  · omega

end BorderedFloer.CurveFloer
