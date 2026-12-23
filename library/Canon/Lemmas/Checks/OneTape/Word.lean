/-
The word on a tape is determined by the tape.
-/
import Canon.Lemmas.Checks.OneTape.Machine

/-!
# The word on a tape

The word that stands on a tape consists of the letters of the tape that are not blank.  So the
output of a machine with one tape is determined by its input.

## Main results

* `Checks.OneTape.Shows.filterMap_eq`: the word is read off the tape.
* `Checks.OneTape.Machine.OutputsWithin.unique`: the output is unique.
-/

namespace Checks.OneTape

open Turing StateTransition

variable {Γ Δ : Type} [Inhabited Γ]

/-- A tape with the letters `l` to the left of the head and `r` to its right is a tape with one
word. -/
theorem nth_sub_length (l r : List Γ) (h : Γ) (i : ℤ) :
    (⟨h, .mk l, .mk r⟩ : Tape Γ).nth (i - l.length) =
      (Tape.mk₁ (l.reverse ++ h :: r)).nth i := by
  induction l generalizing h r with
  | nil =>
    rw [List.length_nil, Nat.cast_zero, sub_zero]
    rfl
  | cons a l ih =>
    rw [List.length_cons, Nat.cast_add_one, ← sub_sub, ← Tape.move_left_nth]
    exact (ih (h :: r) a).trans (by simp)

/-- Words that stand at the same place of a tape have the same letters that are not blank. -/
theorem filterMap_eq_of_nth {u v : List Γ} {g : Γ → Option Δ} (hg : g default = none) {k : ℕ}
    (h : ∀ j : ℤ, (Tape.mk₁ u).nth (k + j) = (Tape.mk₁ v).nth j) :
    u.filterMap g = v.filterMap g := by
  have h₁ : ListBlank.mk u = ListBlank.mk (List.replicate k default ++ v) :=
    ListBlank.ext fun n => by
      have h₂ : (Tape.mk₁ u).nth n = (ListBlank.mk u).nth n := Tape.mk'_nth_nat ..
      rw [← h₂, ListBlank.nth_mk]
      obtain hn | hn := lt_or_ge n k
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hn
        rw [List.getI_append _ _ _ (by simp), List.getI_eq_getElem _ (by simp),
          List.getElem_replicate]
        have h₃ := h (Int.negSucc d)
        rw [Int.negSucc_eq] at h₃
        have h₄ : ((n + d + 1 : ℕ) : ℤ) + -((d : ℤ) + 1) = n := by
          push_cast
          ring
        rw [h₄] at h₃
        rw [h₃, ← Int.negSucc_eq]
        exact ListBlank.nth_mk [] d
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [List.getI_append_right _ _ _ (by simp), Nat.cast_add, h]
        simp [show (Tape.mk₁ v).nth d = (ListBlank.mk v).nth d from Tape.mk'_nth_nat ..]
  have h₂ := congrArg (fun L : ListBlank Γ => L.liftOn (List.filterMap g) (by
    rintro a _ ⟨n, rfl⟩
    simp [hg])) h₁
  refine (h₂ : u.filterMap g = _).trans ?_
  change (List.replicate k default ++ v).filterMap g = _
  simp [hg]

/-- The word on a tape is read off the tape. -/
theorem Shows.filterMap_eq {l r v : List Γ} {h : Γ} (hv : Shows ⟨h, .mk l, .mk r⟩ v)
    {g : Γ → Option Δ} (hg : g default = none) :
    (l.reverse ++ h :: r).filterMap g = v.filterMap g := by
  obtain ⟨i, hi⟩ := hv
  have h₁ : ∀ j, (Tape.mk₁ (l.reverse ++ h :: r)).nth (i + l.length + j) = (Tape.mk₁ v).nth j :=
    fun j => by
      rw [← nth_sub_length, ← hi]
      congr 1
      ring
  obtain hs | hs := le_total 0 (i + l.length)
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hs
    exact filterMap_eq_of_nth hg (hk ▸ h₁)
  · obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat hs
    refine (filterMap_eq_of_nth hg (k := k) fun j => ?_).symm
    rw [← h₁, hk]
    congr 1
    ring

namespace Machine

variable {Γ₀ Γ₁ : Type} (M : Machine Γ₀ Γ₁)

/-- The letter of the output for a letter on the tape, if there is one. -/
noncomputable def read : M.Letter → Option Γ₁ :=
  Function.partialInv M.output

/-- The blank is no letter of the output. -/
theorem read_default : M.read default = none :=
  dif_neg fun ⟨b, hb⟩ => M.output_ne b hb

/-- The letters of the output are read back. -/
theorem filterMap_read (v : List Γ₁) : (v.map M.output).filterMap M.read = v := by
  rw [List.filterMap_map, show M.read ∘ M.output = some from
    funext fun b => Function.partialInv_left M.output_injective b, List.filterMap_some]

/-- The output is read off the tape. -/
theorem filterMap_read_of_shows {l r : List M.Letter} {h : M.Letter} {v : List Γ₁}
    (hv : Shows ⟨h, .mk l, .mk r⟩ (v.map M.output)) :
    (l.reverse ++ h :: r).filterMap M.read = v := by
  rw [hv.filterMap_eq M.read_default, filterMap_read]

variable {M}

/-- **The output of a machine with one tape is determined by its input.** -/
theorem OutputsWithin.unique {w : List Γ₀} {v v' : List Γ₁} {t t' : ℕ} (h : M.OutputsWithin w v t)
    (h' : M.OutputsWithin w v' t') : v = v' := by
  obtain ⟨n, -, ⟨q, a, L, R⟩, hs, hc, hv⟩ := h
  obtain ⟨n', -, c', hs', hc', hv'⟩ := h'
  obtain ⟨-, rfl⟩ := hs.halt_unique hc hs' hc'
  induction L using ListBlank.induction_on with
  | h l =>
    induction R using ListBlank.induction_on with
    | h r => exact (M.filterMap_read_of_shows hv).symm.trans (M.filterMap_read_of_shows hv')

end Machine

end Checks.OneTape
