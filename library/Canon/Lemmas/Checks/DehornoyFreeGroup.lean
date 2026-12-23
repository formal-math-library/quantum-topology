import Canon.Lemmas.Braid.Dehornoy.Order

/-!
# The Dehornoy ordering in the free group

A word in the Artin generators may be positive for no index although its braid is positive, so
the definition of the Dehornoy ordering speaks of all words of a braid. Here the ordering is read
off one object that belongs to the braid alone: its automorphism of the free group on
`x_0, x_1, …`, where `σ i` acts by `x_i ↦ x_i x_{i+1} x_i⁻¹` and `x_{i+1} ↦ x_i`. It is the
algebraic form of the geometric ordering of Fenn, Greene, Rolfsen, Rourke and Wiest, in which the
first curve that a braid moves decides: a braid is positive exactly if the first generator that
it moves goes to an element with a reduced word that ends in the inverse of that generator, and
negative exactly if that word has another end.
-/

namespace Checks.DehornoyFreeGroup

open Braid Braid.BraidGroup FreeGroup

variable {n : ℕ}

/-- A word without the letter `σ_i⁻¹` and without letters of smaller index preserves the set of
the elements whose reduced word ends in `x_i⁻¹`. -/
theorem getLast?_toWord_prod_apply {i : ℕ} {w : List (ℕ × Bool)} (hge : ∀ l ∈ w, i ≤ l.1)
    (hneg : (i, false) ∉ w) {g : FreeGroup ℕ} (hg : (toWord g).getLast? = some (i, false)) :
    (toWord ((w.map artinLetter).prod g)).getLast? = some (i, false) := by
  induction w with
  | nil => simpa using hg
  | cons l w ih =>
    have h1 := ih (fun l' hl' => hge l' (List.mem_cons_of_mem _ hl'))
      (fun h => hneg (List.mem_cons_of_mem _ h))
    rw [List.map_cons, List.prod_cons, MulAut.mul_apply]
    rcases Nat.eq_or_lt_of_le (hge l List.mem_cons_self) with hl | hl
    · obtain ⟨j, e⟩ := l
      obtain rfl : i = j := hl
      cases e
      · exact absurd List.mem_cons_self hneg
      · exact getLast?_toWord_artinHom i.succ_ne_self.symm h1
    · exact getLast?_toWord_artinLetter_of_lt hl h1

/-- The automorphism of a `σ`-positive braid: for some index `i` it fixes the generators before
`x_i`, it sends `x_i` to an element that ends in `x_i⁻¹`, and it preserves the elements with this
end. -/
theorem exists_of_isSigmaPositive {β : BraidGroup n} (hβ : β.IsSigmaPositive) :
    ∃ i : Fin (n - 1), (∀ j < i.val, artinAction n β (of j) = of j) ∧
      (toWord (artinAction n β (of i.val))).getLast? = some (i.val, false) ∧
      ∀ g, (toWord g).getLast? = some (i.val, false) →
        (toWord (artinAction n β g)).getLast? = some (i.val, false) := by
  obtain ⟨i, w, ⟨hpos, hneg, hge⟩, rfl⟩ := isSigmaPositive_iff_exists_mk.1 hβ
  have hge' : ∀ l ∈ w.map fun l => (l.1.val, l.2), i.val ≤ l.1 := by
    intro l hl
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    exact hge l' hl'
  have hneg' : (i.val, false) ∉ w.map fun l => (l.1.val, l.2) := by
    intro hl
    obtain ⟨⟨j, e⟩, hl', h2⟩ := List.mem_map.1 hl
    simp only [Prod.mk.injEq] at h2
    obtain ⟨h3, rfl⟩ := h2
    obtain rfl : j = i := Fin.ext h3
    exact hneg hl'
  refine ⟨i, fun j hj => ?_, ?_, fun g hg => ?_⟩
  · rw [artinAction_mk_mk]
    exact prod_artinLetter_apply_of fun l hl => hj.trans_le (hge' l hl)
  · rw [artinAction_mk_mk]
    exact getLast?_toWord_prod_artinLetter hge' (List.mem_map.2 ⟨(i, true), hpos, rfl⟩) hneg'
  · rw [artinAction_mk_mk]
    exact getLast?_toWord_prod_apply hge' hneg' hg

/-- The reduced word of a generator does not end in an inverse letter. -/
theorem getLast?_toWord_of_ne (i j : ℕ) : (toWord (of i)).getLast? ≠ some (j, false) := by
  simp [toWord_of]

/-- **The `σ`-positive braids in the free group.** A braid is `σ`-positive if and only if the
first generator that its automorphism moves goes to an element whose reduced word ends in the
inverse of that generator. -/
theorem isSigmaPositive_iff (β : BraidGroup n) :
    β.IsSigmaPositive ↔ ∃ i : Fin (n - 1), (∀ j < i.val, artinAction n β (of j) = of j) ∧
      (toWord (artinAction n β (of i.val))).getLast? = some (i.val, false) := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨i, h1, h2, -⟩ := exists_of_isSigmaPositive h
    exact ⟨i, h1, h2⟩
  rintro ⟨i, hfix, hlast⟩
  rcases isSigmaPositive_or_isSigmaNegative_or_eq_one β with h | h | rfl
  · exact h
  · exfalso
    obtain ⟨k, hk1, hk2, hk3⟩ := exists_of_isSigmaPositive h
    have hinv : ∀ g, artinAction n β⁻¹ (artinAction n β g) = g := fun g => by
      rw [_root_.map_inv]
      exact MulAut.inv_apply_self _ _ _
    rcases lt_trichotomy k.val i.val with hki | hki | hki
    · have := hinv (of k.val)
      rw [hfix _ hki] at this
      rw [this] at hk2
      exact getLast?_toWord_of_ne _ _ hk2
    · obtain rfl : k = i := Fin.ext hki
      have := hk3 _ hlast
      rw [hinv] at this
      exact getLast?_toWord_of_ne _ _ this
    · have h1 := hk1 _ hki
      have h2 : artinAction n β (of i.val) = of i.val :=
        (artinAction n β⁻¹).injective ((hinv _).trans h1.symm)
      rw [h2] at hlast
      exact getLast?_toWord_of_ne _ _ hlast
  · exfalso
    rw [_root_.map_one, MulAut.one_apply] at hlast
    exact getLast?_toWord_of_ne _ _ hlast

/-- **The `σ`-negative braids in the free group.** A braid is `σ`-negative if and only if its
automorphism moves a generator, and the first one that it moves goes to an element whose reduced
word does not end in the inverse of that generator. -/
theorem isSigmaNegative_iff (β : BraidGroup n) :
    β.IsSigmaNegative ↔ ∃ i : Fin (n - 1), (∀ j < i.val, artinAction n β (of j) = of j) ∧
      artinAction n β (of i.val) ≠ of i.val ∧
      (toWord (artinAction n β (of i.val))).getLast? ≠ some (i.val, false) := by
  have hinv : ∀ g, artinAction n β (artinAction n β⁻¹ g) = g := fun g => by
    rw [_root_.map_inv]
    exact MulAut.apply_inv_self _ _ _
  constructor
  · intro h
    obtain ⟨i, h1, h2, h3⟩ := exists_of_isSigmaPositive h
    have hfix : ∀ j, artinAction n β (of j) = of j → artinAction n β⁻¹ (of j) = of j :=
      fun j hj => (artinAction n β).injective ((hinv _).trans hj.symm)
    refine ⟨i, fun j hj => ?_, fun hi => ?_, fun hi => ?_⟩
    · have := hinv (of j)
      rwa [h1 j hj] at this
    · rw [hfix _ hi] at h2
      exact getLast?_toWord_of_ne _ _ h2
    · exact h.not_isSigmaNegative
        (by rw [IsSigmaNegative, inv_inv]; exact (isSigmaPositive_iff β).2
              ⟨i, fun j hj => by have := hinv (of j); rwa [h1 j hj] at this, hi⟩)
  · rintro ⟨i, hfix, hmove, hlast⟩
    rcases isSigmaPositive_or_isSigmaNegative_or_eq_one β with h | h | rfl
    · exfalso
      obtain ⟨k, hk1, hk2, -⟩ := exists_of_isSigmaPositive h
      rcases lt_trichotomy k.val i.val with hki | hki | hki
      · rw [hfix _ hki] at hk2
        exact getLast?_toWord_of_ne _ _ hk2
      · obtain rfl : k = i := Fin.ext hki
        exact hlast hk2
      · exact hmove (hk1 _ hki)
    · exact h
    · exact absurd (by rw [_root_.map_one, MulAut.one_apply]) hmove

/-- **The Dehornoy ordering in the free group.** The braid `β` is below `β'` if and only if, for
the first generator `x_i` on which the automorphisms of `β` and `β'` differ, the reduced word of
`β⁻¹ (β' x_i)` ends in `x_i⁻¹`. -/
theorem dehornoyLT_iff (β β' : BraidGroup n) :
    DehornoyLT β β' ↔ ∃ i : Fin (n - 1),
      (∀ j < i.val, artinAction n β (of j) = artinAction n β' (of j)) ∧
      (toWord ((artinAction n β)⁻¹ (artinAction n β' (of i.val)))).getLast? =
        some (i.val, false) := by
  rw [DehornoyLT, isSigmaPositive_iff]
  refine exists_congr fun i => and_congr (forall₂_congr fun j _ => ?_) ?_
  · rw [_root_.map_mul, _root_.map_inv, MulAut.mul_apply]
    constructor
    · intro h
      have := congrArg (artinAction n β) h
      rw [MulAut.apply_inv_self] at this
      exact this.symm
    · intro h
      rw [← h, MulAut.inv_apply_self]
  · rw [_root_.map_mul, _root_.map_inv, MulAut.mul_apply]

end Checks.DehornoyFreeGroup
