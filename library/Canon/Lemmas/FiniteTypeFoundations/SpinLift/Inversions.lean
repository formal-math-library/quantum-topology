/-
The parity of the number of inversions of a map of finite sets.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Parities of inversions

For injective ranks on two types the parity of the inversions of a map on a finite set is additive
under composition, does not depend on the ranks for a permutation, and there is the parity of
the permutation.

## Main results

* `FiniteTypeFoundations.SpinLift.inversions_comp`: additivity.
* `FiniteTypeFoundations.SpinLift.inversions_univ`: the parity of a permutation.
-/

noncomputable section

namespace FiniteTypeFoundations.SpinLift

/-- The indicator of a proposition, modulo two. -/
def ind (P : Prop) [Decidable P] : ZMod 2 := if P then 1 else 0

/-- The parity of a sign. -/
def parity (u : ℤˣ) : ZMod 2 := if u = 1 then 0 else 1

/-- The parity of a product of signs. -/
theorem parity_mul (u v : ℤˣ) : parity (u * v) = parity u + parity v := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
    decide

/-- The parity of the trivial sign. -/
theorem parity_one : parity 1 = 0 := if_pos rfl

/-- Two different numbers are in one of the two orders. -/
theorem ind_lt_add_ind_lt {a b : ℕ} (h : a ≠ b) : ind (a < b) + ind (b < a) = 1 := by
  rcases lt_or_gt_of_ne h with h' | h' <;> simp [ind, h', h'.asymm]

variable {α β γ : Type*}

/-- An injective rank that refines a key. -/
theorem exists_rank [Fintype α] (key : α → ℕ) :
    ∃ r : α → ℕ, Function.Injective r ∧ ∀ t u, key t < key u → r t < r u := by
  refine ⟨fun t => key t * Fintype.card α + (Fintype.equivFin α t : ℕ), fun t u h => ?_,
    fun t u h => ?_⟩
  · have ht := (Fintype.equivFin α t).2
    have hu := (Fintype.equivFin α u).2
    simp only at h
    rcases lt_trichotomy (key t) (key u) with hk | hk | hk
    · nlinarith
    · rw [hk, add_right_inj] at h
      exact (Fintype.equivFin α).injective (Fin.ext h)
    · nlinarith
  · have ht := (Fintype.equivFin α t).2
    show key t * _ + _ < key u * _ + _
    nlinarith

/-- A symmetric function has one sum over the pairs of a set ordered by any injective rank. -/
theorem sum_ind_lt_mul {W : Finset α} {r s : α → ℕ} (hr : Set.InjOn r W) (hs : Set.InjOn s W)
    {h : α → α → ZMod 2} (hsymm : ∀ t ∈ W, ∀ u ∈ W, h t u = h u t) :
    ∑ t ∈ W, ∑ u ∈ W, ind (r t < r u) * h t u = ∑ t ∈ W, ∑ u ∈ W, ind (s t < s u) * h t u := by
  rw [← CharTwo.add_eq_zero, ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, ← add_mul]
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun x _ => x.swap) (fun x hx => ?_) (fun x hx hne => ?_)
    (fun x hx => ?_) fun x _ => x.swap_swap
  · obtain ⟨ht, hu⟩ := Finset.mem_product.1 hx
    rw [Prod.fst_swap, Prod.snd_swap, hsymm _ hu _ ht, ← add_mul]
    rcases eq_or_ne x.1 x.2 with he | he
    · simp [he, ind]
    · rw [show ∀ a b c d : ZMod 2, a + b + (c + d) = (a + c) + (b + d) from fun a b c d => by ring,
        ind_lt_add_ind_lt fun e => he (hr ht hu e), ind_lt_add_ind_lt fun e => he (hs ht hu e),
        CharTwo.add_self_eq_zero, zero_mul]
  · rintro he
    obtain ⟨t, u⟩ := x
    obtain rfl : t = u := (congrArg Prod.snd he : t = u)
    simp [ind] at hne
  · exact Finset.mem_product.2 ⟨(Finset.mem_product.1 hx).2, (Finset.mem_product.1 hx).1⟩

/-- Whether a map reverses a pair, modulo two. -/
def reversal (r : α → ℕ) (r' : β → ℕ) (f : α → β) (t u : α) : ZMod 2 :=
  ind (r t < r u) + ind (r' (f t) < r' (f u))

/-- A map reverses a pair and the exchanged pair alike. -/
theorem reversal_comm {W : Finset α} {r : α → ℕ} {r' : β → ℕ} {f : α → β} (hr : Set.InjOn r W)
    (hr' : Set.InjOn (r' ∘ f) W) {t u : α} (ht : t ∈ W) (hu : u ∈ W) :
    reversal r r' f t u = reversal r r' f u t := by
  rcases eq_or_ne t u with rfl | he
  · rfl
  · rw [← CharTwo.add_eq_zero, reversal, reversal,
      show ∀ a b c d : ZMod 2, a + b + (c + d) = (a + c) + (b + d) from fun a b c d => by ring,
      ind_lt_add_ind_lt fun e => he (hr ht hu e),
      ind_lt_add_ind_lt (a := r' (f t)) (b := r' (f u)) fun e => he (hr' ht hu e),
      CharTwo.add_self_eq_zero]

/-- The parity of the number of inversions of a map on a finite set. -/
def inversions (W : Finset α) (r : α → ℕ) (r' : β → ℕ) (f : α → β) : ZMod 2 :=
  ∑ t ∈ W, ∑ u ∈ W, ind (r t < r u) * reversal r r' f t u

/-- The identity has no inversions. -/
theorem inversions_id (W : Finset α) (r : α → ℕ) : inversions W r r id = 0 := by
  simp [inversions, reversal, CharTwo.add_self_eq_zero]

/-- **Inversions are additive under composition.** -/
theorem inversions_comp [DecidableEq β] {W : Finset α} {r : α → ℕ} {r' : β → ℕ} {r'' : γ → ℕ}
    {f : α → β} {g : β → γ} (hf : Set.InjOn f W) (hr : Set.InjOn r W)
    (hr' : Set.InjOn r' (W.image f)) (hr'' : Set.InjOn (r'' ∘ g) (W.image f)) :
    inversions W r r'' (g ∘ f) = inversions W r r' f + inversions (W.image f) r' r'' g := by
  have hmaps : Set.MapsTo f W (W.image f) := fun t ht => Finset.mem_image_of_mem f ht
  have h1 : ∀ t u, ind (r t < r u) * reversal r r'' (g ∘ f) t u =
      ind (r t < r u) * reversal r r' f t u + ind (r t < r u) * reversal r' r'' g (f t) (f u) :=
    fun t u => by
      rw [← mul_add]
      refine congrArg _ ?_
      simp only [reversal, Function.comp_apply]
      linear_combination -(CharTwo.add_self_eq_zero (ind (r' (f t) < r' (f u))))
  simp only [inversions, h1, Finset.sum_add_distrib]
  rw [sum_ind_lt_mul (s := r' ∘ f) hr (hr'.comp hf hmaps) (h := fun t u =>
    reversal r' r'' g (f t) (f u)) fun t ht u hu => reversal_comm hr' hr'' (hmaps ht) (hmaps hu)]
  simp only [Finset.sum_image hf, Function.comp_apply]

/-- The inversions of a permutation of the set do not depend on the rank. -/
theorem inversions_eq_of_image_eq [DecidableEq α] {W : Finset α} {r s : α → ℕ} {f : α → α}
    (hf : Set.InjOn f W) (hW : W.image f = W) (hr : Set.InjOn r W) (hs : Set.InjOn s W) :
    inversions W r r f = inversions W s s f := by
  have hmaps : Set.MapsTo f W W := fun t ht => by
    rw [← hW]
    exact Finset.mem_image_of_mem f ht
  have hid : W.image id = W := Finset.image_id
  have h1 := inversions_comp (W := W) (r := r) (r' := r) (r'' := s) (f := f) (g := id) hf hr
    (hW.symm ▸ hr) (hW.symm ▸ hs)
  have h2 := inversions_comp (W := W) (r := r) (r' := s) (r'' := s) (f := id) (g := f)
    (Set.injOn_id _) hr (hid.symm ▸ hs) (hid.symm ▸ hs.comp hf hmaps)
  rw [hW, Function.id_comp] at h1
  rw [hid, Function.comp_id, h1] at h2
  linear_combination h2

/-- Inversions of an inverse. -/
theorem inversions_symm [DecidableEq β] {W : Finset α} {r : α → ℕ} {r' : β → ℕ} (e : α ≃ β)
    (hr : Function.Injective r) (hr' : Function.Injective r') :
    inversions (W.image e) r' r e.symm = inversions W r r' e := by
  have h := inversions_comp (W := W) (r := r) (r' := r') (r'' := r) (f := e) (g := e.symm)
    e.injective.injOn hr.injOn hr'.injOn (hr.comp e.symm.injective).injOn
  rw [show (e.symm : β → α) ∘ e = id from funext e.symm_apply_apply, inversions_id] at h
  exact (CharTwo.add_eq_zero.1 h.symm).symm

/-- **The inversions of a permutation of a finite type are its parity.** -/
theorem inversions_univ [Fintype α] [DecidableEq α] (f : Equiv.Perm α) :
    ∀ r : α → ℕ, Function.Injective r →
      inversions Finset.univ r r f = parity (Equiv.Perm.sign f) := by
  induction f using Equiv.Perm.swap_induction_on with
  | one =>
    intro r _
    rw [map_one, parity_one, Equiv.Perm.coe_one, inversions_id]
  | swap_mul g a b hab ih =>
    intro r hr
    have hu : Finset.univ.image g = Finset.univ := Finset.image_univ_equiv g
    rw [Equiv.Perm.coe_mul, inversions_comp (r' := r) g.injective.injOn hr.injOn hr.injOn
      (hr.comp (Equiv.swap a b).injective).injOn, ih r hr, hu, map_mul, parity_mul,
      Equiv.Perm.sign_swap hab, add_comm]
    congr 1
    obtain ⟨s, hs, hlt⟩ := exists_rank fun t => if t = a then 0 else if t = b then 1 else 2
    rw [inversions_eq_of_image_eq (Equiv.swap a b).injective.injOn
      (Finset.image_univ_equiv _) hr.injOn hs.injOn]
    have hsa : s a < s b := hlt a b (by simp [hab.symm])
    have hse : ∀ c, c ≠ a → c ≠ b → s a < s c ∧ s b < s c := fun c h1 h2 =>
      ⟨hlt a c (by simp [h1, h2]), hlt b c (by simp [hab.symm, h1, h2])⟩
    have hterm : ∀ t u, ind (s t < s u) * reversal s s (Equiv.swap a b) t u =
        ind (t = a) * ind (u = b) := fun t u => by
      by_cases ht : t = a <;> by_cases hu : u = b
      · subst ht hu
        simp [ind, reversal, hsa, hsa.asymm]
      · subst ht
        rcases eq_or_ne u t with rfl | hua
        · simp [ind, hu]
        · simp [ind, reversal, hu, Equiv.swap_apply_of_ne_of_ne hua hu, hse u hua hu,
            CharTwo.add_self_eq_zero]
      · subst hu
        rcases eq_or_ne t u with rfl | htb
        · simp [ind, ht]
        · simp [ind, reversal, ht, (hse t ht htb).2.asymm]
      · by_cases hlt' : s t < s u
        · have hua : u ≠ a := by
            rintro rfl
            rcases eq_or_ne t b with rfl | htb
            exacts [hsa.asymm hlt', (hse t ht htb).1.asymm hlt']
          have := hse u hua hu
          rcases eq_or_ne t b with rfl | htb
          · simp [ind, reversal, ht, hlt', Equiv.swap_apply_of_ne_of_ne hua hu, this.1,
              CharTwo.add_self_eq_zero]
          · simp [ind, reversal, ht, hlt', Equiv.swap_apply_of_ne_of_ne ht htb,
              Equiv.swap_apply_of_ne_of_ne hua hu]
            decide
        · simp [ind, ht, hlt']
    rw [inversions]
    simp only [hterm]
    simp [ind, parity]

end FiniteTypeFoundations.SpinLift

end
