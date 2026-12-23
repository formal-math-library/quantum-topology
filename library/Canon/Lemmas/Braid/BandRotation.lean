/-
The element δ permutes the band generators cyclically.
-/
import Canon.Lemmas.Braid.BandInvariants

/-!
# Rotation of the band generators

The band generators of the braid group belong to the pairs of strands, and conjugation by `δ` lowers
the numbers of both strands by one, modulo their number.

## Main results

* `Braid.conj_dualGarside_band`: conjugation by `δ`.
* `Braid.exists_conj_band`: some braid lowers the numbers of the strands by any given one.
-/

namespace Braid

open BraidGroup

variable {n : ℕ}

/-- Conjugation by `δ` lowers both strands of a band generator by one, modulo their number. -/
theorem conj_dualGarside_band (t s : Fin (n + 1)) :
    dualGarside (n + 1) * band (t + 1) (s + 1) * (dualGarside (n + 1))⁻¹ = band t s := by
  have key : ∀ {t s : Fin (n + 1)}, s < t →
      dualGarside (n + 1) * band (t + 1) (s + 1) * (dualGarside (n + 1))⁻¹ = band t s := by
    intro t s h
    have h' := Fin.lt_def.1 h
    have hs : (s + 1).val = s.val + 1 := Fin.val_add_one_of_lt (h.trans_le (Fin.le_last t))
    rw [dualGarside_eq_descProd, band_eq_artinBand h]
    rcases (Fin.le_last t).eq_or_lt with rfl | ht
    · have h0 : (0 : Fin (n + 1)) < s + 1 := Fin.lt_def.2 (by rw [hs]; exact Nat.succ_pos _)
      rw [Fin.last_add_one, band_comm, band_eq_artinBand h0, hs]
      exact (σNat_rel (n + 1)).conj_band_zero h'
    · have ht' : (t + 1).val = t.val + 1 := Fin.val_add_one_of_lt ht
      rw [band_eq_artinBand (Fin.lt_def.2 (by rw [hs, ht']; omega)), ht', hs,
        Nat.add_sub_add_right t.val]
      exact (σNat_rel (n + 1)).conj_band_succ (Nat.sub_pos_of_lt h')
        (by have := Fin.lt_def.1 ht; simp only [Fin.val_last] at this; omega)
  rcases lt_trichotomy s t with h | rfl | h
  · exact key h
  · simp
  · rw [band_comm, key h, band_comm]

/-- The permutation of `δ` lowers each strand by one, modulo their number. -/
theorem toPerm_dualGarside_add_one (k : Fin (n + 1)) :
    toPerm (n + 1) (dualGarside (n + 1)) (k + 1) = k := by
  rcases (Fin.le_last k).eq_or_lt with rfl | hk
  · rw [Fin.last_add_one]
    exact toPerm_dualGarside_apply_zero n.succ_pos
  · have e : (k + 1).val = k.val + 1 := Fin.val_add_one_of_lt hk
    rw [toPerm_dualGarside_apply_pos _ (by rw [e]; exact Nat.succ_pos _)]
    exact Fin.ext (by simp only [e, Nat.add_sub_cancel])

/-- Some braid lowers the strands of every band generator by `m`, modulo their number. -/
theorem exists_conj_band (m : Fin (n + 1)) : ∃ g : BraidGroup (n + 1),
    (∀ k, toPerm (n + 1) g (k + m) = k) ∧ ∀ t s, g * band (t + m) (s + m) * g⁻¹ = band t s := by
  induction m using Fin.induction with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨g, h₁, h₂⟩ := ih
    refine ⟨g * dualGarside (n + 1), fun k => ?_, fun t s => ?_⟩
    · rw [map_mul, Equiv.Perm.mul_apply, ← Fin.coeSucc_eq_succ, ← add_assoc,
        toPerm_dualGarside_add_one, h₁]
    · rw [← h₂ t s, ← conj_dualGarside_band (t + m.castSucc), ← Fin.coeSucc_eq_succ, add_assoc,
        add_assoc]
      group

end Braid
