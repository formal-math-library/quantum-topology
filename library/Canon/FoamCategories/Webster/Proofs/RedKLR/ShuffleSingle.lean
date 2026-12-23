import Canon.FoamCategories.Webster.Proofs.RedKLR.ShuffleMove

/-!
# Sequences with one shuffle that is not killed

Below two juxtaposed parts the diagrams from a colour sequence are, modulo what is killed in one
of the parts, sums over its shuffles. If in every shuffle but one the sequence of one of the
parts is killed, only the pairs of diagrams at that shuffle are left, freely.

## Main results

* `FloerLinks.Webster.RedKLR.exists_single_shuffle`,
  `FloerLinks.Webster.RedKLR.mem_juxtaposeKilled_single_shuffle`: the pairs at the shuffle left.
* `FloerLinks.Webster.RedKLR.mem_juxtaposeKilled_of_no_shuffle`: with none left all is killed.
-/

noncomputable section

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon.KLR
open scoped TensorProduct Classical

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {ν ν' : I →₀ ℕ} {X : Submodule k (KLRAlgebra P ν)}
  {Y : Submodule k (KLRAlgebra P ν')} {s : Seq (ν + ν')}

/-- A shuffle all whose diagrams are killed in one of the parts. -/
def IsDeadShuffle (X : Submodule k (KLRAlgebra P ν)) (Y : Submodule k (KLRAlgebra P ν'))
    (f : Shuffle ν ν' s) : Prop :=
  (∀ a, a * e P f.leftSeq ∈ X) ∨ ∀ b, b * e P f.rightSeq ∈ Y

/-- The diagrams at a shuffle killed in one of the parts are killed. -/
theorem IsDeadShuffle.juxtapose_mem {f : Shuffle ν ν' s} (hf : IsDeadShuffle X Y f)
    (c : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν') :
    juxtapose P ν ν' (c * e P f.leftSeq ⊗ₜ e P f.rightSeq) *
      (crossingWord P (ν + ν') (shuffleLetters 0 f.1) * e P s) ∈ juxtaposeKilled X Y := by
  refine Submodule.subset_span ⟨_, _, ?_, rfl⟩
  induction c using TensorProduct.induction_on with
  | zero => simp
  | add c d hc hd => rw [add_mul, map_add, hc, hd, add_zero]
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, Submodule.mkQ_apply,
      Submodule.mkQ_apply]
    rcases hf with h | h
    · rw [(Submodule.Quotient.mk_eq_zero X).2 (h a), TensorProduct.zero_tmul]
    · rw [(Submodule.Quotient.mk_eq_zero Y).2 (h b), TensorProduct.tmul_zero]

/-- **Every diagram from the sequence is a pair at the shuffle left, up to what is killed.** -/
theorem exists_single_shuffle (f₀ : Shuffle ν ν' s)
    (hdead : ∀ f, f ≠ f₀ → IsDeadShuffle X Y f) (r : KLRAlgebra P (ν + ν')) :
    ∃ c : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν',
      concatUnit P ν ν' * r * e P s - juxtapose P ν ν' (c * e P f₀.leftSeq ⊗ₜ e P f₀.rightSeq) *
        (crossingWord P (ν + ν') (shuffleLetters 0 f₀.1) * e P s) ∈ juxtaposeKilled X Y := by
  obtain ⟨c, hc⟩ := exists_shuffle_sum (P := P) s r
  refine ⟨c f₀, ?_⟩
  rw [hc, ← Finset.add_sum_erase _ _ (Finset.mem_univ f₀), add_sub_cancel_left]
  exact sum_mem fun f hf => (hdead f (Finset.ne_of_mem_erase hf)).juxtapose_mem _

/-- **A pair at the shuffle left is killed only if it is killed in one of the parts.** -/
theorem mem_juxtaposeKilled_single_shuffle (hX : ∀ x ∈ X, ∀ a, x * a ∈ X)
    (hY : ∀ y ∈ Y, ∀ b, y * b ∈ Y) (f₀ : Shuffle ν ν' s)
    (c : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν') :
    juxtapose P ν ν' (c * e P f₀.leftSeq ⊗ₜ e P f₀.rightSeq) *
        (crossingWord P (ν + ν') (shuffleLetters 0 f₀.1) * e P s) ∈ juxtaposeKilled X Y ↔
      TensorProduct.map X.mkQ Y.mkQ (c * e P f₀.leftSeq ⊗ₜ e P f₀.rightSeq) = 0 := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span ⟨_, _, h, rfl⟩⟩
  have := map_mkQ_eq_zero_of_mem s hX hY (fun f => if f = f₀ then c else 0) (by
    rw [Finset.sum_eq_single f₀ (fun f _ hf => by rw [if_neg hf, zero_mul, map_zero, zero_mul])
      (by simp), if_pos rfl]
    exact h) f₀
  rwa [if_pos rfl] at this

/-- **With every shuffle killed all diagrams from the sequence are killed.** -/
theorem mem_juxtaposeKilled_of_no_shuffle (hdead : ∀ f : Shuffle ν ν' s, IsDeadShuffle X Y f)
    (r : KLRAlgebra P (ν + ν')) : concatUnit P ν ν' * r * e P s ∈ juxtaposeKilled X Y := by
  obtain ⟨c, hc⟩ := exists_shuffle_sum (P := P) s r
  rw [hc]
  exact sum_mem fun f _ => (hdead f).juxtapose_mem _

end FloerLinks.Webster.RedKLR

end
