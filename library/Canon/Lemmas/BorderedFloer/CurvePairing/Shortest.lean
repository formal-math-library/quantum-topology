/-
A shortest word between the lines of two periodic words.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.CircleOrder
import Canon.Lemmas.BorderedFloer.CurvePairing.Meetings

/-!
# Lines without a common square

If no vertex of the translated line of the second word is one of the first, a shortest word from
one line to the other starts with a letter that leaves the first line and ends with a letter after
which both directions of the second line go on without cancellation.

## Main statements

* `BorderedFloer.CurvePairing.label_or_exists_shortest`: a common square or such a word.
-/

namespace BorderedFloer.CurvePairing

open CurveUniqueness PuncturedTorus

variable {k k' : ℕ} {w : Fin (k + 1) → ZMod 4} {w' : Fin (k' + 1) → ZMod 4}

/-- The inverse of the letter of a step crosses the side that the step enters. -/
theorem invRev_dirLetter (d : ZMod 4) :
    FreeGroup.invRev [dirLetter d] = [sideLetter (inSide d)] := by
  revert d; decide

/-- Either the lines have a common square, or there is a word between them as described above. -/
theorem label_or_exists_shortest (g : FreeGroup (Fin 2)) :
    (∃ n m, label w w' n m = g) ∨ ∃ (n m : ℤ) (s : Fin 2 × Bool) (L : List (Fin 2 × Bool)),
      FreeGroup.IsReduced (s :: L) ∧
      (vertex w n)⁻¹ * g * vertex w' m = FreeGroup.mk (s :: L) ∧
      (s ≠ dirLetter (w (stepIdx k n)) ∧ s ≠ sideLetter (inSide (w (stepIdx k (n - 1))))) ∧
      ∀ l, (s :: L).getLast? = some l →
        l ≠ sideLetter (inSide (w' (stepIdx k' m))) ∧ l ≠ dirLetter (w' (stepIdx k' (m - 1))) := by
  classical
  have hex : ∃ l : ℕ, ∃ n m : ℤ, ((vertex w n)⁻¹ * g * vertex w' m).toWord.length = l :=
    ⟨_, 0, 0, rfl⟩
  obtain ⟨n, m, hlen⟩ := Nat.find_spec hex
  cases hword : ((vertex w n)⁻¹ * g * vertex w' m).toWord with
  | nil =>
    refine Or.inl ⟨n, m, ?_⟩
    have h := FreeGroup.toWord_eq_nil_iff.1 hword
    rw [mul_assoc, inv_mul_eq_one] at h
    rw [label, h, mul_assoc, mul_inv_cancel, mul_one]
  | cons s L =>
    have hmin : ∀ n' m', (s :: L).length ≤ ((vertex w n')⁻¹ * g * vertex w' m').toWord.length :=
      fun n' m' => by rw [← hword, hlen]; exact Nat.find_min' hex ⟨n', m', rfl⟩
    have hH : (vertex w n)⁻¹ * g * vertex w' m = FreeGroup.mk (s :: L) := by
      rw [← hword, FreeGroup.mk_toWord]
    have hshort : ∀ K : List (Fin 2 × Bool), (FreeGroup.mk K).toWord.length ≤ K.length :=
      fun K => by rw [FreeGroup.toWord_mk]; exact FreeGroup.reduce.red.length_le
    refine Or.inr ⟨n, m, s, L, hword ▸ FreeGroup.isReduced_toWord, hH, ?_, ?_⟩
    · have cancel : ∀ n', (vertex w n')⁻¹ = (FreeGroup.mk [s])⁻¹ * (vertex w n)⁻¹ → False := by
        intro n' e
        have e2 : (vertex w n')⁻¹ * g * vertex w' m = FreeGroup.mk L := by
          rw [e, mul_assoc _ (vertex w n)⁻¹, mul_assoc, hH, inv_mul_eq_iff_eq_mul,
            FreeGroup.mul_mk]
          rfl
        have h1 := hmin n' m
        rw [e2] at h1
        have h2 := hshort L
        rw [List.length_cons] at h1
        omega
      refine ⟨fun e => cancel (n + 1) ?_, fun e => cancel (n - 1) ?_⟩
      · rw [vertex_add_one, mul_inv_rev, e]
      · have h1 := vertex_add_one (w := w) (n - 1)
        rw [sub_add_cancel] at h1
        rw [e, ← invRev_dirLetter, ← FreeGroup.inv_mk, inv_inv, h1, mul_inv_rev, ← mul_assoc,
          mul_inv_cancel, one_mul]
    · intro l hl
      obtain ⟨K, hK⟩ := List.getLast?_eq_some_iff.1 hl
      have cancel : ∀ m', vertex w' m' = vertex w' m * (FreeGroup.mk [l])⁻¹ → False := by
        intro m' e
        have e2 : (vertex w n)⁻¹ * g * vertex w' m' = FreeGroup.mk K := by
          rw [e, ← mul_assoc, hH, hK, ← FreeGroup.mul_mk, mul_inv_cancel_right]
        have h1 := hmin n m'
        rw [e2, hK] at h1
        have h2 := hshort K
        rw [List.length_append, List.length_singleton] at h1
        omega
      refine ⟨fun e => cancel (m + 1) ?_, fun e => cancel (m - 1) ?_⟩
      · rw [e, ← invRev_dirLetter, ← FreeGroup.inv_mk, inv_inv, vertex_add_one]
      · have h1 := vertex_add_one (w := w') (m - 1)
        rw [sub_add_cancel] at h1
        rw [e, h1, mul_inv_cancel_right]

end BorderedFloer.CurvePairing
