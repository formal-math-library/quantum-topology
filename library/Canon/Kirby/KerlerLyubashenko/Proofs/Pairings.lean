/-
Pairings of ends below and above the elementary pieces.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.States

/-!
# Pairings and colours across pieces

The pairing below a piece is again a pairing, and a line below a piece fits exactly when the line
above it does.

## Main results

* `Kirby.KL.cupM_cases`: the three ways an arc passes a minimum.
-/

open Canon Canon.SlicedTangle
open Lyubashenko.Contraction

namespace Kirby.KL

theorem ins2_ne' (i k : ℕ) : ins2 i k ≠ i ∧ ins2 i k ≠ i + 1 := by
  unfold ins2; split_ifs <;> omega

theorem del2_ins2' (i k : ℕ) : del2 i (ins2 i k) = k := by
  unfold ins2 del2; split_ifs <;> omega

theorem ins2_del2' {i k : ℕ} (h : k ≠ i) (h' : k ≠ i + 1) : ins2 i (del2 i k) = k := by
  unfold ins2 del2; split_ifs <;> omega

theorem ins2_lt {i k n : ℕ} (hi : i + 1 < n) (hk : k < n - 2) : ins2 i k < n := by
  unfold ins2; split_ifs <;> omega

theorem del2_lt {i k n : ℕ} (hi : i + 1 < n) (hk : k < n) (h : k ≠ i) (h' : k ≠ i + 1) :
    del2 i k < n - 2 := by
  unfold del2; split_ifs <;> omega

theorem ins2_injective (i : ℕ) : Function.Injective (ins2 i) :=
  Function.LeftInverse.injective (del2_ins2' i)

theorem swap_lt {i n x : ℕ} (hi : i + 1 < n) (hx : x < n) : Equiv.swap i (i + 1) x < n := by
  rw [Equiv.swap_apply_def]; split_ifs <;> omega

variable {n i : ℕ} {m : ℕ → ℕ}

/-- Below a crossing. -/
theorem Pairing.crossM (hm : Pairing n m) (hi : i + 1 < n) : Pairing n (crossM i m) :=
  ⟨fun _ hx => swap_lt hi (hm.lt _ (swap_lt hi hx)), fun x hx => by
    simp only [KL.crossM, Equiv.swap_apply_self, hm.inv _ (swap_lt hi hx)],
    fun x hx e => hm.ne _ (swap_lt hi hx) (by
      have := congrArg (Equiv.swap i (i + 1)) e
      rwa [KL.crossM, Equiv.swap_apply_self] at this)⟩

/-- Below a maximum. -/
theorem Pairing.capM (hm : Pairing n m) (hi : i ≤ n) : Pairing (n + 2) (capM i m) := by
  have hd : ∀ x < n + 2, x ≠ i → x ≠ i + 1 → del2 i x < n := fun x hx h h' => by
    unfold del2; split_ifs <;> omega
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  all_goals
    by_cases h : x = i
    · simp [KL.capM, h] <;> omega
    by_cases h' : x = i + 1
    · simp [KL.capM, h'] <;> omega
  · have := hm.lt _ (hd x hx h h')
    simp only [KL.capM, if_neg h, if_neg h']
    unfold ins2; split_ifs <;> omega
  · simp [KL.capM, h, h', ins2_ne', del2_ins2', hm.inv _ (hd x hx h h'), ins2_del2']
  · simp only [KL.capM, if_neg h, if_neg h']
    intro e
    exact hm.ne _ (hd x hx h h') (ins2_injective i (e.trans (ins2_del2' h h').symm))

/-- An arc passes a minimum beside it, through its left end or through its right end. -/
theorem cupM_cases (hm : Pairing n m) (hi : i + 1 < n) {x : ℕ} (hx : x < n - 2) :
    (m (ins2 i x) = ins2 i (cupM i m x)) ∨
      (m (ins2 i x) = i ∧ m i = ins2 i x ∧ m (i + 1) = ins2 i (cupM i m x)) ∨
      (m (ins2 i x) = i + 1 ∧ m (i + 1) = ins2 i x ∧ m i = ins2 i (cupM i m x)) := by
  have hx' := ins2_lt hi hx
  have hne := ins2_ne' i x
  have h0 := hm.inv _ hx'
  have hi0 : i < n := by omega
  unfold KL.cupM
  by_cases h : m (ins2 i x) = i
  · refine Or.inr (Or.inl ⟨h, (congrArg m h.symm).trans h0, ?_⟩)
    rw [if_pos h]
    rw [h] at h0
    refine (ins2_del2' ?_ (hm.ne _ hi)).symm
    intro e
    have h1 := hm.inv _ hi
    rw [e, h0] at h1
    exact hne.2 h1
  by_cases h' : m (ins2 i x) = i + 1
  · refine Or.inr (Or.inr ⟨h', (congrArg m h'.symm).trans h0, ?_⟩)
    rw [if_neg h, if_pos h']
    rw [h'] at h0
    refine (ins2_del2' (hm.ne _ hi0) ?_).symm
    intro e
    have h1 := hm.inv _ hi0
    rw [e, h0] at h1
    exact hne.1 h1
  · exact Or.inl (by rw [if_neg h, if_neg h', ins2_del2' h h'])

/-- Below a minimum. -/
theorem Pairing.cupM (hm : Pairing n m) (hi : i + 1 < n) : Pairing (n - 2) (cupM i m) := by
  have hlt : ∀ x < n - 2, KL.cupM i m x < n - 2 := fun x hx => by
    rcases cupM_cases hm hi hx with e | ⟨-, -, e⟩ | ⟨-, -, e⟩
    all_goals
      rw [← del2_ins2' i (KL.cupM i m x), ← e]
      refine del2_lt hi (hm.lt _ ?_) ?_ ?_
      · first | exact ins2_lt hi hx | omega
      all_goals rw [e]
      · exact (ins2_ne' i _).1
      · exact (ins2_ne' i _).2
  refine ⟨hlt, fun x hx => ?_, fun x hx e => ?_⟩
  · have hy := ins2_lt hi (hlt x hx)
    have h0 := hm.inv _ (ins2_lt hi hx)
    have hn := ins2_ne' i x
    rcases cupM_cases hm hi hx with e | ⟨e1, e2, e⟩ | ⟨e1, e2, e⟩
    · rw [e] at h0
      conv_lhs => rw [KL.cupM]
      simp [h0, hn.1, hn.2, del2_ins2']
    · have h1 := hm.inv (i + 1) (by omega)
      rw [e] at h1
      conv_lhs => rw [KL.cupM]
      simp [h1, e2, del2_ins2']
    · have h1 := hm.inv i (by omega)
      rw [e] at h1
      conv_lhs => rw [KL.cupM]
      simp [h1, e2, del2_ins2']
  · rcases cupM_cases hm hi hx with e1 | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;> rw [e] at *
    · exact hm.ne _ (ins2_lt hi hx) e1
    · have := hm.inv (i + 1) hi
      rw [e3, e1] at this; omega
    · have := hm.inv i (by omega)
      rw [e3, e1] at this; omega

end Kirby.KL
