/-
One of the two copies of a doubled strand forgotten.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.DoubledTwists
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.PlaceStrands

/-!
# One copy of a doubled strand forgotten

A strand doubled and then one of the two copies forgotten is the strand again, in the place of
the other copy.

## Main results

* `FiniteTypeFoundations.PureBraid.forget_doubleAt_copy`: one copy forgotten.
-/

noncomputable section

open Braid Braid.BraidGroup Braid.PureBraidGroup Braid.Combing

namespace FiniteTypeFoundations.PureBraid

variable {n : ℕ}

/-- The places of the other strands and of the copy which remains. -/
private theorem succAbove_copy {p : Fin n} {c : Fin (n + 1)}
    (hc : c = p.castSucc ∨ c = p.succ) (s : Fin n) (hs : s ≠ p) :
    p.castSucc.succAbove s = c.succAbove s := by
  have hs' : (s : ℕ) ≠ p := fun h => hs (Fin.ext h)
  rcases hc with rfl | rfl
  · rfl
  · simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> first | rfl | omega

/-- **One copy of a doubled strand forgotten.**  The braid is placed on the other strands, with
the strands forgotten before still forgotten. -/
theorem forget_doubleAt_copy {p : Fin n} {c : Fin (n + 1)} (hc : c = p.castSucc ∨ c = p.succ)
    {W : Finset (Fin n)} {W' : Finset (Fin (n + 1))} (hcW : c ∈ W')
    (hW : ∀ s, c.succAbove s ∈ W' ↔ s ∈ W)
    {r : ↥(PureBraidGroup n) →* ↥(PureBraidGroup n)}
    (hr : ∀ a b : Fin n, ∀ x : ↥(PureBraidGroup n), (x : BraidGroup n) = A a b →
      r x = if a ∈ W ∨ b ∈ W then 1 else x)
    {r' : ↥(PureBraidGroup (n + 1)) →* ↥(PureBraidGroup (n + 1))}
    (hr' : ∀ a b : Fin (n + 1), ∀ x : ↥(PureBraidGroup (n + 1)),
      (x : BraidGroup (n + 1)) = A a b → r' x = if a ∈ W' ∨ b ∈ W' then 1 else x)
    {φ : ↥(PureBraidGroup n) →* ↥(PureBraidGroup (n + 1))}
    (hφ : ∀ s t : Fin n, ∀ x : ↥(PureBraidGroup n), (x : BraidGroup n) = A s t →
      (φ x : BraidGroup (n + 1)) = A (c.succAbove s) (c.succAbove t))
    (x : ↥(PureBraidGroup n)) : r' (doubleAt p x) = φ (r x) := by
  suffices h : r'.comp (doubleAt p) = φ.comp r from DFunLike.congr_fun h x
  -- the value of a twist on the strands which remain
  have hout : ∀ (a b : Fin (n + 1)) (s t : Fin n) (z : ↥(PureBraidGroup (n + 1))),
      (z : BraidGroup (n + 1)) = A a b → a = c.succAbove s → b = c.succAbove t →
        r' z = φ (r ⟨A s t, A_mem s t⟩) := fun a b s t z hz ha hb => by
    subst ha hb
    rw [hr' _ _ z hz, hr s t _ rfl]
    simp only [hW]
    split_ifs
    · rw [map_one]
    · exact Subtype.ext (hz.trans (hφ s t _ rfl).symm)
  -- a product of two twists one of which meets the forgotten copy
  have hmul : ∀ (a b a' b' : Fin (n + 1)) (z : ↥(PureBraidGroup (n + 1))),
      (z : BraidGroup (n + 1)) = A a b * A a' b' →
        r' z = r' ⟨A a b, A_mem a b⟩ * r' ⟨A a' b', A_mem a' b'⟩ := fun a b a' b' z hz => by
    rw [← map_mul]
    exact congrArg r' (Subtype.ext hz)
  have hgone : ∀ a b : Fin (n + 1), a = c ∨ b = c → r' ⟨A a b, A_mem a b⟩ = 1 := fun a b h => by
    rw [hr' a b _ rfl, if_pos (h.imp (fun e => e ▸ hcW) fun e => e ▸ hcW)]
  have key : ∀ s t : Fin n, s < t → r' (doubleAt p ⟨A s t, A_mem s t⟩) =
      φ (r ⟨A s t, A_mem s t⟩) := fun s t hst => by
    rcases eq_or_ne s p with rfl | hs
    · have e₁ : c.succAbove t = t.succ := by
        rw [← succAbove_copy hc t hst.ne', Fin.succAbove_of_le_castSucc _ _ (by
          rw [Fin.le_def, Fin.val_castSucc, Fin.val_castSucc]; exact hst.le)]
      rw [hmul _ _ _ _ _ (doubled_A_left hst)]
      rcases hc with rfl | rfl
      · rw [hgone _ _ (Or.inl rfl), one_mul]
        exact hout _ _ s t _ rfl (Fin.succAbove_castSucc_self s).symm e₁.symm
      · rw [hgone s.succ _ (Or.inl rfl), mul_one]
        exact hout _ _ s t _ rfl (Fin.succAbove_succ_self s).symm e₁.symm
    rcases eq_or_ne t p with rfl | ht
    · have e₁ : c.succAbove s = s.castSucc := by
        rw [← succAbove_copy hc s hs, Fin.succAbove_of_castSucc_lt _ _ (by
          rw [Fin.lt_def, Fin.val_castSucc, Fin.val_castSucc]; exact hst)]
      rw [hmul _ _ _ _ _ (doubled_A_right hst)]
      rcases hc with rfl | rfl
      · rw [hgone _ t.castSucc (Or.inr rfl), one_mul]
        exact hout _ _ s t _ rfl e₁.symm (Fin.succAbove_castSucc_self t).symm
      · rw [hgone _ t.succ (Or.inr rfl), mul_one]
        exact hout _ _ s t _ rfl e₁.symm (Fin.succAbove_succ_self t).symm
    exact hout _ _ s t _ (doubled_A_of_ne p hs ht) (succAbove_copy hc s hs)
      (succAbove_copy hc t ht)
  refine hom_ext fun s t => ?_
  show r' (doubleAt p ⟨A s t, A_mem s t⟩) = φ (r ⟨A s t, A_mem s t⟩)
  rcases lt_trichotomy s t with h | rfl | h
  · exact key s t h
  · rw [show (⟨A s s, A_mem s s⟩ : ↥(PureBraidGroup n)) = 1 from Subtype.ext (A_self s)]
    simp
  · rw [show (⟨A s t, A_mem s t⟩ : ↥(PureBraidGroup n)) = ⟨A t s, A_mem t s⟩ from
      Subtype.ext (A_symm s t)]
    exact key t s h

end FiniteTypeFoundations.PureBraid

end
