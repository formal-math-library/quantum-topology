/-
Loops of configurations that are run backwards.
-/
import Canon.Lemmas.Braid.ConfLoop.Discretise

/-!
# Loops of configurations that are run backwards

Turn the space round by half a turn about a line that meets the axis at a right angle.  A loop of
configurations is then run backwards, with the opposite heights, and reads the letters of its word
in the opposite order.

## Main results

* `Braid.IsConfLoop.backwards`: the loop.
* `Braid.ReadsOn.backwards`: the word.
-/

open Set
open scoped ContDiff

namespace Braid

variable {A : Type*} {N : ℕ} {r z : A → ℝ → ℝ}

/-- A loop of configurations that is run backwards, with the opposite heights. -/
theorem IsConfLoop.backwards {π : Equiv.Perm A} (h : IsConfLoop π r z) (c : ℝ) :
    IsConfLoop π.symm (fun a θ => r a (c - θ)) fun a θ => -z a (c - θ) where
  contDiff_r a := (h.contDiff_r a).comp (contDiff_const.sub contDiff_id)
  contDiff_z a := ((h.contDiff_z a).comp (contDiff_const.sub contDiff_id)).neg
  pos a θ := h.pos a _
  inj θ a b hr hz := h.inj _ a b hr (neg_injective hz)
  shift_r a θ := by
    have h1 := h.shift_r (π.symm a) (c - (θ + 2 * Real.pi))
    rw [Equiv.apply_symm_apply] at h1
    rw [← h1]
    ring_nf
  shift_z a θ := by
    have h1 := h.shift_z (π.symm a) (c - (θ + 2 * Real.pi))
    rw [Equiv.apply_symm_apply] at h1
    rw [← h1]
    ring_nf

/-- The letters in the opposite order take the strands back to their slots. -/
theorem slotsAfter_reverse (w : List (Fin (N - 1) × Bool)) (e : A ≃ Fin N) :
    slotsAfter w.reverse (slotsAfter w e) = e := by
  induction w generalizing e with
  | nil => rfl
  | cons l w ih =>
    rw [List.reverse_cons, slotsAfter_append]
    refine (congrArg (slotsAfter [l]) (ih (e.trans (slotSwap l.1)))).trans (Equiv.ext fun a => ?_)
    simp [slotsAfter, slotSwap]

/-- An interval over which a word is read starts with an idle interval. -/
theorem ReadsOn.exists_idle {w : List (Fin (N - 1) × Bool)} {e : A ≃ Fin N} {α β : ℝ}
    (h : ReadsOn r z w e α β) : ∃ γ, α < γ ∧ IdleOn r e α γ ∧ ReadsOn r z w e γ β := by
  cases w with
  | nil =>
    have h1 : α < (α + β) / 2 ∧ (α + β) / 2 < β := by constructor <;> linarith [h.1]
    exact ⟨_, h1.1, h.2.mono le_rfl h1.2.le, h1.2, h.2.mono h1.1.le le_rfl⟩
  | cons l w =>
    obtain ⟨t, s, h1, h2⟩ := h
    have h3 : α < (α + t) / 2 ∧ (α + t) / 2 < t := by constructor <;> linarith
    exact ⟨_, h3.1, h2.2.2.1.mono le_rfl h3.2.le, t, s, h3.2, h2.1, h2.2.1,
      h2.2.2.1.mono h3.1.le le_rfl, h2.2.2.2⟩

/-- **A loop that is run backwards**, with the opposite heights, reads the letters of its word in
the opposite order. -/
theorem ReadsOn.backwards (c : ℝ) {w : List (Fin (N - 1) × Bool)} {e : A ≃ Fin N} {α β : ℝ}
    (h : ReadsOn r z w e α β) : ReadsOn (fun a θ => r a (c - θ)) (fun a θ => -z a (c - θ))
      w.reverse (slotsAfter w e) (c - β) (c - α) := by
  have hidle {e : A ≃ Fin N} {α β : ℝ} (h : IdleOn r e α β) :
      IdleOn (fun a θ => r a (c - θ)) e (c - β) (c - α) := fun θ hθ =>
    h (c - θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  induction w generalizing e α with
  | nil => exact ⟨by linarith [h.1], hidle h.2⟩
  | cons l w ih =>
    obtain ⟨t, s, h1, h2, h3, h4, h5, h6⟩ := h
    obtain ⟨γ, h7, h8, h9⟩ := h6.exists_idle
    rw [List.reverse_cons]
    refine (ih h9).append ?_
    rw [slotsAfter_reverse]
    refine ⟨c - s, c - t, by linarith, by linarith, by linarith, hidle h8, fun θ hθ => ?_,
      by linarith, ?_⟩
    · have h10 := h5 (c - θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
      have hs := slotSwap_trans_val e l.1
      refine ⟨fun a b hab hn => ?_, fun a b ha hb => ?_⟩
      · rw [Fin.lt_def] at hab
        have ha := hs a
        have hb := hs b
        have h11 : e a ≠ e b := fun h => by
          rw [h] at ha
          omega
        refine h10.1 a b (Fin.lt_def.2 ?_) ?_ <;> split_ifs at ha hb <;> omega
      · have ha' := hs a
        have hb' := hs b
        have h11 := h10.2 b a (by split_ifs at hb' <;> omega) (by split_ifs at ha' <;> omega)
        simpa only [neg_lt_neg_iff] using h11
    · have h11 : (e.trans (slotSwap l.1)).trans (slotSwap l.1) = e :=
        Equiv.ext fun a => by simp [slotSwap]
      rw [h11]
      exact hidle h4

end Braid
