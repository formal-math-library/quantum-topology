/-
The chord diagram of a marked word whose slots are numbered along the closed strand.
-/
import Canon.Lemmas.Braid.MarkedWord.Feet

/-!
# The chord diagram of a marked word from the sheets of its marked letters

Let the slots of a marked word be numbered along the closed strand: the strand that starts a turn
in the slot `slot j` starts the next turn in the slot `slot (j + 1)`.  Then the strands form one
cycle, the closed strand started in `slot 0` is in `slot j` after `j` turns, and the feet of the
chords are ordered by the number of the turn (the sheet) and, within a turn, by the place of the
marked letter.

## Main results

* `Braid.MarkedWord.turnFrom_of_cyclic`: the number of turns from `slot 0` to `slot j` is `j`.
* `Braid.MarkedWord.IsMarked.chordDiagramFrom_eq_of_sheets`: if parameters on the circle come in
  the lexicographic order of the sheets of the feet and the places of the marked letters, the
  chord diagram of the word is the diagram of the parameters.
-/

namespace Braid.MarkedWord

variable {n k : ℕ}

/-- **Slots numbered along the closed strand.** If the permutation `p` carries the slot `slot j`
to the slot `slot (j + 1)` for every `j`, and the numbering is injective, then all slots lie in
one cycle of `p`, and the closed strand started in `slot 0` is in `slot j` after exactly `j`
turns. -/
theorem turnFrom_of_cyclic [NeZero n] {p : Equiv.Perm (Fin n)} {slot : Fin n → Fin n}
    (hinj : Function.Injective slot) (h : ∀ j, p (slot j) = slot (j + 1)) :
    (∀ s, p.SameCycle (slot 0) s) ∧ ∀ j, turnFrom p (slot 0) (slot j) = j.val := by
  have hpow : ∀ τ : ℕ, (p ^ τ) (slot 0) = slot (Fin.ofNat n τ) := by
    intro τ
    induction τ with
    | zero => rfl
    | succ τ ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, h]
      congr 1
      apply Fin.ext
      rw [Fin.val_add, Fin.val_ofNat, Fin.val_ofNat, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod]
  have hsurj : Function.Surjective slot := Finite.surjective_of_injective hinj
  have hcast : ∀ j : Fin n, Fin.ofNat n j.val = j := fun j =>
    Fin.ext (by rw [Fin.val_ofNat, Nat.mod_eq_of_lt j.isLt])
  refine ⟨fun s => ?_, fun j => ?_⟩
  · obtain ⟨j, rfl⟩ := hsurj s
    exact ⟨(j.val : ℤ), by rw [zpow_natCast, hpow, hcast]⟩
  · have hex : ∃ τ, τ < n ∧ (p ^ τ) (slot 0) = slot j :=
      ⟨j.val, j.isLt, by rw [hpow, hcast]⟩
    rw [turnFrom, dif_pos hex, Nat.find_eq_iff]
    refine ⟨⟨j.isLt, by rw [hpow, hcast]⟩, fun m hm hcon => ?_⟩
    have h1 : Fin.ofNat n m = j := hinj ((hpow m).symm.trans hcon.2)
    have h2 : m % n = j.val := by
      rw [← h1, Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt hcon.1] at h2
    omega

/-- **The chord diagram of a marked word from the sheets of its marked letters.** Let the slots
of the marked word `w` be numbered along the closed strand (`w.perm (slot j) = slot (j + 1)`),
and let the two strands at the letter with the mark `l` start their turn in the slots number
`sh l true` and `sh l false`, in either order. If parameters `u l b` on the circle come, in the
window `[σ, σ + 2π)`, in the lexicographic order of the pairs (`sh l b`, place of the letter with
the mark `l`), the places being compared through numbers `θ l` in the same order, then the
strands of `w` form one cycle and the chord diagram of `w` is the diagram of the parameters. -/
theorem IsMarked.chordDiagramFrom_eq_of_sheets [NeZero n] {w : MarkedWord n k} (hw : w.IsMarked)
    {slot : Fin n → Fin n} (hinj : Function.Injective slot)
    (hperm : ∀ j, w.perm (slot j) = slot (j + 1)) (sh : Fin k → Bool → Fin n)
    (hsh : ∀ l (h : w.markIdx l < w.length),
      (w.slotAt ⟨w.markIdx l, h⟩ true = slot (sh l true) ∧
          w.slotAt ⟨w.markIdx l, h⟩ false = slot (sh l false)) ∨
        (w.slotAt ⟨w.markIdx l, h⟩ true = slot (sh l false) ∧
          w.slotAt ⟨w.markIdx l, h⟩ false = slot (sh l true)))
    (θ : Fin k → ℝ) (hθ : ∀ l l', θ l < θ l' ↔ w.markIdx l < w.markIdx l')
    (u : Fin k → Bool → ℝ) (σ : ℝ)
    (hu : ∀ l b l' b',
      toIcoMod Real.two_pi_pos σ (u l b) ≤ toIcoMod Real.two_pi_pos σ (u l' b') ↔
        (sh l b < sh l' b' ∨ (sh l b = sh l' b' ∧ θ l ≤ θ l'))) :
    (∀ s, w.perm.SameCycle (slot 0) s) ∧
      w.chordDiagramFrom (slot 0) = Vassiliev.paramDiagram u := by
  obtain ⟨hcyc, hturn⟩ := turnFrom_of_cyclic hinj hperm
  refine ⟨hcyc, ?_⟩
  classical
  -- the chords whose feet are exchanged
  set f : Fin k → Bool := fun l =>
    decide (¬ (w.slotAt (hw.idx l) true = slot (sh l true) ∧
      w.slotAt (hw.idx l) false = slot (sh l false))) with hf
  have hslot : ∀ l b, w.slotAt (hw.idx l) (xor (f l) b) = slot (sh l b) := by
    intro l b
    by_cases hc : w.slotAt (hw.idx l) true = slot (sh l true) ∧
        w.slotAt (hw.idx l) false = slot (sh l false)
    · have hfl : f l = false := decide_eq_false (not_not.2 hc)
      rw [hfl, Bool.false_xor]
      cases b
      · exact hc.2
      · exact hc.1
    · have hfl : f l = true := decide_eq_true hc
      rcases hsh l (hw.markIdx_lt l) with h1 | h1
      · exact absurd h1 hc
      · rw [hfl, Bool.true_xor]
        cases b
        · exact h1.1
        · exact h1.2
  have hfoot : ∀ l b, w.foot (slot 0) l (xor (f l) b) =
      (sh l b).val * w.length + w.markIdx l := by
    intro l b
    rw [hw.foot_eq, hslot, hturn]
  refine hw.chordDiagramFrom_eq_paramDiagram hcyc σ f fun l b l' b' => ?_
  rw [hfoot, hfoot, hu]
  have h1 := hw.markIdx_lt l
  have h2 := hw.markIdx_lt l'
  have hθ' : θ l ≤ θ l' ↔ w.markIdx l ≤ w.markIdx l' := by
    rw [← not_lt, ← not_lt, hθ]
  rw [hθ', Fin.lt_def, Fin.ext_iff]
  constructor
  · intro h3
    rcases lt_trichotomy (sh l b).val (sh l' b').val with h4 | h4 | h4
    · exact Or.inl h4
    · refine Or.inr ⟨h4, ?_⟩
      rw [h4] at h3
      omega
    · exfalso
      have h5 : ((sh l' b').val + 1) * w.length ≤ (sh l b).val * w.length :=
        Nat.mul_le_mul_right _ h4
      rw [Nat.add_mul, Nat.one_mul] at h5
      omega
  · rintro (h3 | ⟨h3, h4⟩)
    · have h5 : ((sh l b).val + 1) * w.length ≤ (sh l' b').val * w.length :=
        Nat.mul_le_mul_right _ h3
      rw [Nat.add_mul, Nat.one_mul] at h5
      omega
    · rw [h3]
      omega

end Braid.MarkedWord
