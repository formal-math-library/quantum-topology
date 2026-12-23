import Canon.Lemmas.Braid.GridPosition

/-!
# The rectilinear closed braid of a word: the order pattern

The strands of the rectilinear closed braid of a word `w` (see `Canon.Lemmas.Braid.GridPosition`)
are kept at the inverse scales `Braid.GridPosition.scale w NP a θ`.  This file shows that a loop
of configurations whose strands are ordered radially by these scales, and whose jogging strand
is below its partner at each crossing, reads the word `w` over the first turn in the sense of
`Braid.ReadsOn`.

In the step of a letter every strand jogs once from its old level to its new one, and the jogs
take place one after the other: in an inward step in the order of decreasing new slots, in an
outward step in the order of increasing new slots.  Hence a pair of strands whose slots keep
their order never meets: the strand that jogs first moves away from the other one.  The two
strands of the letter pass each other exactly once, during the jog of the one that jogs first.

## Main results

* `Braid.GridPosition.scale_lt_of_slot_lt`: two strands whose slots are in the same order before
  and after a step have their inverse scales in this order during the step.
* `Braid.GridPosition.exists_crossOn`: the step of a letter is an idle interval, a crossing
  interval and an idle interval.
* `Braid.GridPosition.readsOn_of_scale`: the loop reads the word.
-/

namespace Braid

namespace GridPosition

variable {n : ℕ}

/-! ### The order pattern -/

section Order

variable (w : List (Fin (n - 1) × Bool)) {NP k : ℕ}

/-- During an inward step the inverse scale of a strand lies between its old inverse level and
its new, larger one. -/
theorem scale_mem_P (hNP : NP ≤ w.length) (hk : k < NP) (a : Fin n) {θ : ℝ}
    (h1 : tStart w NP k ≤ θ) (h2 : θ ≤ tEnd w NP k) :
    invLev w NP k a ≤ scale w NP a θ ∧ scale w NP a θ ≤ invLev w NP (k + 1) a := by
  have h := scale_mem w hNP (show k ≤ w.length by omega) a h1 h2
  have h3 := invLev_lt_succ w hk a a
  rwa [min_eq_left h3.le, max_eq_right h3.le] at h

/-- During an outward step the inverse scale of a strand lies between its new inverse level and
its old, larger one. -/
theorem scale_mem_M (hNP : NP ≤ w.length) (hk : NP ≤ k) (hk' : k ≤ w.length) (a : Fin n)
    {θ : ℝ} (h1 : tStart w NP k ≤ θ) (h2 : θ ≤ tEnd w NP k) :
    invLev w NP (k + 1) a ≤ scale w NP a θ ∧ scale w NP a θ ≤ invLev w NP k a := by
  have h := scale_mem w hNP hk' a h1 h2
  have h3 := invLev_succ_lt w hNP hk hk' a a
  rwa [min_eq_right h3.le, max_eq_left h3.le] at h

/-- In an inward step two strands are in the order of their old slots as long as the outer one
of them has not begun its jog. -/
theorem scale_lt_of_le_jlo_P (hNP : NP ≤ w.length) (hk : k < NP) {a b : Fin n}
    (h : slotAt w k a < slotAt w k b) {θ : ℝ} (h1 : tStart w NP k ≤ θ)
    (h2 : θ ≤ jlo w NP k a) : scale w NP a θ < scale w NP b θ := by
  have hk' : k ≤ w.length := by omega
  have h3 : θ ≤ tEnd w NP k :=
    h2.trans ((jlo_lt_jhi w hNP hk' a).le.trans (jhi_le_tEnd w NP k a))
  rw [scale_of_le w hNP hk' a h1 h2]
  exact (invLev_lt_of_slot_lt w NP k h).trans_le (scale_mem_P w hNP hk b h1 h3).1

/-- In an inward step two strands are in the order of their new slots as soon as the one with the
inner new slot has ended its jog. -/
theorem scale_lt_of_jhi_le_P (hNP : NP ≤ w.length) (hk : k < NP) {a b : Fin n}
    (h : slotAt w (k + 1) a < slotAt w (k + 1) b) {θ : ℝ} (h1 : jhi w NP k b ≤ θ)
    (h2 : θ ≤ tEnd w NP k) : scale w NP a θ < scale w NP b θ := by
  have hk' : k ≤ w.length := by omega
  have h0 : tStart w NP k ≤ θ :=
    (tStart_lt_jlo w hk' b).le.trans ((jlo_lt_jhi w hNP hk' b).le.trans h1)
  rw [scale_of_ge w hNP hk' b h1 h2]
  exact (scale_mem_P w hNP hk a h0 h2).2.trans_lt (invLev_lt_of_slot_lt w NP (k + 1) h)

/-- In an outward step two strands are in the order of their old slots as long as the inner one
of them has not begun its jog. -/
theorem scale_lt_of_le_jlo_M (hNP : NP ≤ w.length) (hk : NP ≤ k) (hk' : k ≤ w.length)
    {a b : Fin n} (h : slotAt w k a < slotAt w k b) {θ : ℝ} (h1 : tStart w NP k ≤ θ)
    (h2 : θ ≤ jlo w NP k b) : scale w NP a θ < scale w NP b θ := by
  have h3 : θ ≤ tEnd w NP k :=
    h2.trans ((jlo_lt_jhi w hNP hk' b).le.trans (jhi_le_tEnd w NP k b))
  rw [scale_of_le w hNP hk' b h1 h2]
  exact (scale_mem_M w hNP hk hk' a h1 h3).2.trans_lt (invLev_lt_of_slot_lt w NP k h)

/-- In an outward step two strands are in the order of their new slots as soon as the one with
the outer new slot has ended its jog. -/
theorem scale_lt_of_jhi_le_M (hNP : NP ≤ w.length) (hk : NP ≤ k) (hk' : k ≤ w.length)
    {a b : Fin n} (h : slotAt w (k + 1) a < slotAt w (k + 1) b) {θ : ℝ}
    (h1 : jhi w NP k a ≤ θ) (h2 : θ ≤ tEnd w NP k) : scale w NP a θ < scale w NP b θ := by
  have h0 : tStart w NP k ≤ θ :=
    (tStart_lt_jlo w hk' a).le.trans ((jlo_lt_jhi w hNP hk' a).le.trans h1)
  rw [scale_of_ge w hNP hk' a h1 h2]
  exact (invLev_lt_of_slot_lt w NP (k + 1) h).trans_le (scale_mem_M w hNP hk hk' b h0 h2).1

/-- Two strands whose slots are in the same order before and after a step have their inverse
scales in this order during the whole step: the one of them that jogs first moves away from the
other. -/
theorem scale_lt_of_slot_lt (hNP : NP ≤ w.length) (hk : k ≤ w.length) {a b : Fin n}
    (h : slotAt w k a < slotAt w k b) (h' : slotAt w (k + 1) a < slotAt w (k + 1) b) {θ : ℝ}
    (h1 : tStart w NP k ≤ θ) (h2 : θ ≤ tEnd w NP k) : scale w NP a θ < scale w NP b θ := by
  rcases lt_or_ge k NP with hP | hM
  · have hj := jhi_lt_jlo_of_slot_P w hP h'
    rcases le_or_gt θ (jlo w NP k a) with hθ | hθ
    · exact scale_lt_of_le_jlo_P w hNP hP h h1 hθ
    · exact scale_lt_of_jhi_le_P w hNP hP h' (hj.le.trans hθ.le) h2
  · have hj := jhi_lt_jlo_of_slot_M w hNP hM hk h'
    rcases le_or_gt θ (jlo w NP k b) with hθ | hθ
    · exact scale_lt_of_le_jlo_M w hNP hM hk h h1 hθ
    · exact scale_lt_of_jhi_le_M w hNP hM hk h' (hj.le.trans hθ.le) h2

/-- A pair of strands other than the pair exchanged by the letter of a step keeps the order of
its slots in the step. -/
theorem slotAt_succ_lt (hk : k < w.length) {a b : Fin n} (h : slotAt w k a < slotAt w k b)
    (hn : ¬((slotAt w k a : ℕ) = (w[k]).1 ∧ (slotAt w k b : ℕ) = (w[k]).1 + 1)) :
    slotAt w (k + 1) a < slotAt w (k + 1) b := by
  rw [slotAt_succ w hk, Fin.lt_def, slotSwap_trans_val, slotSwap_trans_val]
  have := Fin.lt_def.1 h
  split_ifs <;> omega

variable {w} {r z : Fin n → ℝ → ℝ}

/-- From the beginning of the last step, which performs no crossing, to the end of the turn the
strands stay in the slots that the whole word assigns to them. -/
theorem idleOn_last (hNP : NP ≤ w.length)
    (hr : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), ∀ a b,
      scale w NP a θ < scale w NP b θ → r b θ < r a θ) :
    IdleOn r (slotAt w w.length) (tStart w NP w.length) (2 * Real.pi) := by
  intro θ hθ a b hab
  have hab' : slotAt w (w.length + 1) a < slotAt w (w.length + 1) b := by
    rwa [slotAt_length_add_one]
  refine hr θ ⟨(tStart_nonneg w hNP le_rfl a).trans hθ.1, hθ.2⟩ a b ?_
  rcases le_total θ (tEnd w NP w.length) with h | h
  · exact scale_lt_of_slot_lt w hNP le_rfl hab hab' hθ.1 h
  · rw [scale_of_ge_last w hNP a ((jhi_le_tEnd w NP _ a).trans h),
      scale_of_ge_last w hNP b ((jhi_le_tEnd w NP _ b).trans h)]
    exact invLev_lt_of_slot_lt w NP _ hab'

/-- **The step of a letter.** The step `k` of a letter splits into an idle interval in the slots
of the epoch `k`, the jog of one of the two strands of the letter, during which only these two
strands pass each other, the jogging one below, and an idle interval in the slots of the epoch
`k + 1`. -/
theorem exists_crossOn (hNP : NP ≤ w.length)
    (hw : ∀ k (hk : k < w.length), (w[k]).2 = decide (k < NP))
    (hr : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), ∀ a b,
      scale w NP a θ < scale w NP b θ → r b θ < r a θ)
    (hzP : ∀ k (hk : k < w.length), k < NP → ∀ x y : Fin n,
      (slotAt w k x : ℕ) = (w[k]).1 → (slotAt w k y : ℕ) = (w[k]).1 + 1 →
      ∀ θ ∈ Set.Icc (jlo w NP k x) (jhi w NP k x), z x θ < z y θ)
    (hzM : ∀ k (hk : k < w.length), NP ≤ k → ∀ x y : Fin n,
      (slotAt w k x : ℕ) = (w[k]).1 → (slotAt w k y : ℕ) = (w[k]).1 + 1 →
      ∀ θ ∈ Set.Icc (jlo w NP k y) (jhi w NP k y), z y θ < z x θ)
    (hk : k < w.length) :
    ∃ t s, tStart w NP k < t ∧ t < s ∧ s < 2 * Real.pi ∧ s ≤ tEnd w NP k ∧
      IdleOn r (slotAt w k) (tStart w NP k) t ∧ CrossOn r z (slotAt w k) w[k] t s ∧
      IdleOn r (slotAt w (k + 1)) s (tEnd w NP k) := by
  have hi := (w[k]).1.isLt
  obtain ⟨x, hx⟩ : ∃ x : Fin n, (slotAt w k x : ℕ) = (w[k]).1 :=
    ⟨(slotAt w k).symm ⟨(w[k]).1, by omega⟩, by simp⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin n, (slotAt w k y : ℕ) = (w[k]).1 + 1 :=
    ⟨(slotAt w k).symm ⟨(w[k]).1 + 1, by omega⟩, by simp⟩
  have hx' := slotAt_succ_of_eq hk hx
  have hy' := slotAt_succ_of_eq_succ hk hy
  have hyx : slotAt w (k + 1) y < slotAt w (k + 1) x := Fin.lt_def.2 (by omega)
  have hax : ∀ a : Fin n, (slotAt w k a : ℕ) = (w[k]).1 → a = x := fun a h =>
    (slotAt w k).injective (Fin.ext (h.trans hx.symm))
  have hby : ∀ b : Fin n, (slotAt w k b : ℕ) = (w[k]).1 + 1 → b = y := fun b h =>
    (slotAt w k).injective (Fin.ext (h.trans hy.symm))
  have hmem : ∀ θ, tStart w NP k ≤ θ → θ ≤ tEnd w NP k → θ ∈ Set.Icc 0 (2 * Real.pi) :=
    fun θ h1 h2 => ⟨(tStart_nonneg w hNP hk.le x).trans h1, h2.trans (tEnd_lt_two_pi w x).le⟩
  have hother : ∀ θ, tStart w NP k ≤ θ → θ ≤ tEnd w NP k → ∀ a b, slotAt w k a < slotAt w k b →
      ¬((slotAt w k a : ℕ) = (w[k]).1 ∧ (slotAt w k b : ℕ) = (w[k]).1 + 1) → r b θ < r a θ :=
    fun θ h1 h2 a b hab hn => hr θ (hmem θ h1 h2) a b
      (scale_lt_of_slot_lt w hNP hk.le hab (slotAt_succ_lt w hk hab hn) h1 h2)
  rcases lt_or_ge k NP with hP | hM
  · have hs := jhi_le_tEnd w NP k x
    have ht := tStart_lt_jlo (NP := NP) w hk.le x
    have hts := jlo_lt_jhi w hNP hk.le x
    refine ⟨jlo w NP k x, jhi w NP k x, ht, hts, hs.trans_lt (tEnd_lt_two_pi w x), hs,
      fun θ hθ a b hab => ?_, fun θ hθ => ⟨?_, fun a b ha hb => ?_⟩, fun θ hθ => ?_⟩
    · have h2 : θ ≤ tEnd w NP k := hθ.2.trans (hts.le.trans hs)
      by_cases hn : (slotAt w k a : ℕ) = (w[k]).1 ∧ (slotAt w k b : ℕ) = (w[k]).1 + 1
      · refine hr θ (hmem θ hθ.1 h2) a b (scale_lt_of_le_jlo_P w hNP hP hab hθ.1 ?_)
        rw [hax a hn.1]
        exact hθ.2
      · exact hother θ hθ.1 h2 a b hab hn
    · exact hother θ (ht.le.trans hθ.1) (hθ.2.trans hs)
    · rw [hax a ha, hby b hb, hw k hk, decide_eq_true hP, if_pos rfl]
      exact hzP k hk hP x y hx hy θ hθ
    · have h1 : tStart w NP k ≤ θ := ht.le.trans (hts.le.trans hθ.1)
      rw [slotAt_succ w hk]
      refine order_slotSwap (f := fun a => r a θ) (w[k]).1 x y hx hy (fun a b hab hn => ?_) ?_
      · exact hother θ h1 hθ.2 a b hab fun h => hn ⟨hax a h.1, hby b h.2⟩
      · exact hr θ (hmem θ h1 hθ.2) y x (scale_lt_of_jhi_le_P w hNP hP hyx hθ.1 hθ.2)
  · have hs := jhi_le_tEnd w NP k y
    have ht := tStart_lt_jlo (NP := NP) w hk.le y
    have hts := jlo_lt_jhi w hNP hk.le y
    refine ⟨jlo w NP k y, jhi w NP k y, ht, hts, hs.trans_lt (tEnd_lt_two_pi w y), hs,
      fun θ hθ a b hab => ?_, fun θ hθ => ⟨?_, fun a b ha hb => ?_⟩, fun θ hθ => ?_⟩
    · have h2 : θ ≤ tEnd w NP k := hθ.2.trans (hts.le.trans hs)
      by_cases hn : (slotAt w k a : ℕ) = (w[k]).1 ∧ (slotAt w k b : ℕ) = (w[k]).1 + 1
      · refine hr θ (hmem θ hθ.1 h2) a b (scale_lt_of_le_jlo_M w hNP hM hk.le hab hθ.1 ?_)
        rw [hby b hn.2]
        exact hθ.2
      · exact hother θ hθ.1 h2 a b hab hn
    · exact hother θ (ht.le.trans hθ.1) (hθ.2.trans hs)
    · rw [hax a ha, hby b hb, hw k hk, decide_eq_false (by omega), if_neg (by simp)]
      exact hzM k hk hM x y hx hy θ hθ
    · have h1 : tStart w NP k ≤ θ := ht.le.trans (hts.le.trans hθ.1)
      rw [slotAt_succ w hk]
      refine order_slotSwap (f := fun a => r a θ) (w[k]).1 x y hx hy (fun a b hab hn => ?_) ?_
      · exact hother θ h1 hθ.2 a b hab fun h => hn ⟨hax a h.1, hby b h.2⟩
      · exact hr θ (hmem θ h1 hθ.2) y x (scale_lt_of_jhi_le_M w hNP hM hk.le hyx hθ.1 hθ.2)

end Order

/-- **A loop whose strands are ordered by the scales reads the word.** Let the first `NP` letters
of `w` be generators and the others inverses of generators. If on the first turn the radial order
of the strands of the loop `r`, `z` is the opposite of the order of their inverse scales, and
during the crossing jog of each letter the jogging strand is below its partner (in an inward
step the strand that leaves the outer slot `i` jogs, in an outward step the strand that leaves
the inner slot `i + 1`), then the loop reads `w` over the first turn, every strand starting in
the slot of its own number. -/
theorem readsOn_of_scale (w : List (Fin (n - 1) × Bool)) {NP : ℕ} (hNP : NP ≤ w.length)
    (hw : ∀ k (hk : k < w.length), (w[k]).2 = decide (k < NP)) {r z : Fin n → ℝ → ℝ}
    (hr : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), ∀ a b,
      scale w NP a θ < scale w NP b θ → r b θ < r a θ)
    (hzP : ∀ k (hk : k < w.length), k < NP → ∀ x y : Fin n,
      (slotAt w k x : ℕ) = (w[k]).1 → (slotAt w k y : ℕ) = (w[k]).1 + 1 →
      ∀ θ ∈ Set.Icc (jlo w NP k x) (jhi w NP k x), z x θ < z y θ)
    (hzM : ∀ k (hk : k < w.length), NP ≤ k → ∀ x y : Fin n,
      (slotAt w k x : ℕ) = (w[k]).1 → (slotAt w k y : ℕ) = (w[k]).1 + 1 →
      ∀ θ ∈ Set.Icc (jlo w NP k y) (jhi w NP k y), z y θ < z x θ) :
    ReadsOn r z w (Equiv.refl (Fin n)) 0 (2 * Real.pi) := by
  have key : ∀ j k, k + j = w.length →
      ReadsOn r z (w.drop k) (slotAt w k) (tStart w NP k) (2 * Real.pi) := by
    intro j
    induction j with
    | zero =>
      intro k hk
      obtain rfl : k = w.length := by omega
      rw [List.drop_length]
      refine ⟨?_, idleOn_last hNP hr⟩
      rcases Nat.eq_zero_or_pos w.length with h0 | h0
      · rw [h0]
        exact Real.two_pi_pos
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
        have hn := (w[0]).1.isLt
        rw [hm]
        exact tEnd_lt_two_pi w (⟨0, by omega⟩ : Fin n)
    | succ j ih =>
      intro k hk
      have hk' : k < w.length := by omega
      obtain ⟨t, s, h1, h2, h3, h4, h5, h6, h7⟩ := exists_crossOn hNP hw hr hzP hzM hk'
      rw [List.drop_eq_getElem_cons hk']
      refine ⟨t, s, h1, h2, h3, h5, h6, ?_⟩
      rw [← slotAt_succ w hk']
      exact ReadsOn.extend_left h4 h7 (ih (k + 1) (by omega))
  have h := key w.length 0 (by omega)
  rwa [List.drop_zero, slotAt_zero] at h

end GridPosition

end Braid
