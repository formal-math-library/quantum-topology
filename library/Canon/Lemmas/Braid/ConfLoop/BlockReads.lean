/-
Words read inside the outermost block of slots.
-/
import Canon.Lemmas.Braid.BlockSum
import Canon.Lemmas.Braid.ConfLoop.Discretise

/-!
# Reading a word in the outermost slots

If the strands of one block stay in the outermost slots and move like a loop that reads a word,
and the others keep their slots, the whole loop reads the word on the first slots.

## Main results

* `Braid.readsOn_block`.
-/

open Set

namespace Braid

variable {A : Type*} {l N : ℕ}

/-- **A loop whose outermost block reads a word reads the word on the first slots.**  The strand
`a` of the block is `ι a`; the other strands keep the slots `E`. -/
theorem readsOn_block (hl : 0 + l ≤ N) (ι : Fin l → A) {r z : Fin l → ℝ → ℝ} {R Y : A → ℝ → ℝ} :
    ∀ {u : List (Fin (l - 1) × Bool)} {e : Fin l ≃ Fin l} {E : A ≃ Fin N} {α β : ℝ},
      ReadsOn r z u e α β → (∀ a, (E (ι a) : ℕ) = e a) →
      (∀ θ ∈ Icc α β, ∀ a b, r b θ < r a θ → R (ι b) θ < R (ι a) θ) →
      (∀ θ ∈ Icc α β, ∀ a b, z a θ < z b θ → Y (ι a) θ < Y (ι b) θ) →
      (∀ θ ∈ Icc α β, ∀ x y, l ≤ (E y : ℕ) → E x < E y → R y θ < R x θ) →
      ReadsOn R Y (u.map (shiftLetter 0 hl)) E α β
  | [], e, E, α, β, h, hE, hr, _, hout => by
    refine ⟨h.1, fun θ hθ x y hxy => ?_⟩
    rcases le_or_gt l (E y : ℕ) with hy | hy
    · exact hout θ hθ x y hy hxy
    obtain ⟨a, rfl⟩ : ∃ a, ι a = x := ⟨e.symm ⟨E x, lt_trans hxy hy⟩, E.injective <|
      Fin.ext <| by rw [hE, Equiv.apply_symm_apply]⟩
    obtain ⟨b, rfl⟩ : ∃ b, ι b = y := ⟨e.symm ⟨E y, hy⟩, E.injective <|
      Fin.ext <| by rw [hE, Equiv.apply_symm_apply]⟩
    exact hr θ hθ a b (h.2 θ hθ a b (by rwa [Fin.lt_def, ← hE, ← hE]))
  | c :: u, e, E, α, β, ⟨t, s, h1, h2, h3, h4, h5, h6⟩, hE, hr, hz, hout => by
    have hsub : ∀ θ ∈ Icc s β, θ ∈ Icc α β := fun θ hθ => ⟨by linarith [hθ.1], hθ.2⟩
    have hc := c.1.isLt
    have hkey : ∀ x, (E.trans (slotSwap (shiftLetter 0 hl c).1) x : ℕ) =
        if (E x : ℕ) = c.1 then (c.1 : ℕ) + 1
        else if (E x : ℕ) = c.1 + 1 then (c.1 : ℕ) else E x := by
      intro x
      simp only [Equiv.trans_apply, slotSwap, Equiv.swap_apply_def, shiftLetter, Fin.ext_iff,
        zero_add]
      split_ifs <;> rfl
    have hE' : ∀ a, (E.trans (slotSwap (shiftLetter 0 hl c).1) (ι a) : ℕ) =
        e.trans (slotSwap c.1) a := by
      intro a
      rw [hkey, hE]
      simp only [Equiv.trans_apply, slotSwap, Equiv.swap_apply_def, Fin.ext_iff]
      split_ifs <;> rfl
    have hout' : ∀ θ ∈ Icc α β, ∀ x y,
        l ≤ (E.trans (slotSwap (shiftLetter 0 hl c).1) y : ℕ) →
        E.trans (slotSwap (shiftLetter 0 hl c).1) x < E.trans (slotSwap (shiftLetter 0 hl c).1) y →
        R y θ < R x θ := by
      intro θ hθ x y hy hxy
      rw [Fin.lt_def, hkey, hkey] at hxy
      rw [hkey] at hy
      refine hout θ hθ x y ?_ (Fin.lt_def.2 ?_) <;> split_ifs at hy hxy <;> omega
    refine ⟨t, s, h1, h2, h3, ?_, fun θ hθ => ?_,
      readsOn_block hl ι h6 hE' (fun θ hθ => hr θ (hsub θ hθ)) (fun θ hθ => hz θ (hsub θ hθ))
        fun θ hθ => hout' θ (hsub θ hθ)⟩
    · intro θ hθ x y hxy
      have hθ' : θ ∈ Icc α β := ⟨hθ.1, by linarith [hθ.2]⟩
      rcases le_or_gt l (E y : ℕ) with hy | hy
      · exact hout θ hθ' x y hy hxy
      obtain ⟨a, rfl⟩ : ∃ a, ι a = x := ⟨e.symm ⟨E x, lt_trans hxy hy⟩, E.injective <|
        Fin.ext <| by rw [hE, Equiv.apply_symm_apply]⟩
      obtain ⟨b, rfl⟩ : ∃ b, ι b = y := ⟨e.symm ⟨E y, hy⟩, E.injective <|
        Fin.ext <| by rw [hE, Equiv.apply_symm_apply]⟩
      exact hr θ hθ' a b (h4 θ hθ a b (by rwa [Fin.lt_def, ← hE, ← hE]))
    have hθ' : θ ∈ Icc α β := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    refine ⟨fun x y hxy hn => ?_, fun x y hx hy => ?_⟩
    · rcases le_or_gt l (E y : ℕ) with hy | hy
      · exact hout θ hθ' x y hy hxy
      obtain ⟨a, rfl⟩ : ∃ a, ι a = x := ⟨e.symm ⟨E x, lt_trans hxy hy⟩, E.injective <|
        Fin.ext <| by rw [hE, Equiv.apply_symm_apply]⟩
      obtain ⟨b, rfl⟩ : ∃ b, ι b = y := ⟨e.symm ⟨E y, hy⟩, E.injective <|
        Fin.ext <| by rw [hE, Equiv.apply_symm_apply]⟩
      refine hr θ hθ' a b ((h5 θ hθ).1 a b (by rwa [Fin.lt_def, ← hE, ← hE]) ?_)
      simpa only [shiftLetter, zero_add, hE] using hn
    · simp only [shiftLetter, zero_add] at hx hy ⊢
      obtain ⟨a, rfl⟩ : ∃ a, ι a = x := ⟨e.symm ⟨E x, by omega⟩, E.injective <|
        Fin.ext <| by rw [hE, Equiv.apply_symm_apply]⟩
      obtain ⟨b, rfl⟩ : ∃ b, ι b = y := ⟨e.symm ⟨E y, by omega⟩, E.injective <|
        Fin.ext <| by rw [hE, Equiv.apply_symm_apply]⟩
      rw [hE] at hx hy
      have h7 := (h5 θ hθ).2 a b hx hy
      cases hb : c.2 <;> simp [hb] at h7 ⊢ <;> exact hz θ hθ' _ _ h7

end Braid
