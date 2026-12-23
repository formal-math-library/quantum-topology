/-
The arcs of a diagram after the two arcs of a smoothing of one crossing are cut out.
-/
import Canon.Lemmas.Diagram.Detach

/-!
# Cutting the arcs of a smoothing out of the arcs of a diagram

`Diagram.detach e a b` is the pairing `e` with the pair `a`, `b` cut out.  This file applies it
to the arcs of a diagram and to the two arcs of a smoothing of one crossing.

## Main results

* `Diagram.detach_of_ne`, `Diagram.detach_of_eq`, `Diagram.detach_detach_apply`,
  `Diagram.detach_apply_of_eq_left`, `Diagram.detach_apply_of_eq_right`,
  `Diagram.detach_apply_of_ne_of_ne`: further values of a pairing with one or two pairs cut out.
* `Diagram.detach_comm`: cutting out the pair `a`, `b` and the pair `b`, `a` is the same.
* `Diagram.PD.detach_smooth_eq_smooth`, `Diagram.PD.detach_smooth_fst_ne`: after the two arcs of
  a smoothing of a crossing `c` are cut out, the arcs of the diagram join the darts at `c` as the
  smoothing does, and the darts away from `c` among themselves.
-/

namespace Diagram

section Detach

variable {α : Type*} [DecidableEq α] {e : α → α}

/-- Cutting a pair out of an involution gives an involution. -/
theorem detach_involutive (he : Function.Involutive e) (a b : α) :
    Function.Involutive (detach e a b) :=
  detach_detach he a b

/-- Cutting out the pair `a`, `b` does not change the partner of a point other than `a`, `b` and
their former partners. -/
theorem detach_of_ne (he : Function.Involutive e) {a b d : α} (h1 : d ≠ a) (h2 : d ≠ b)
    (h3 : d ≠ e a) (h4 : d ≠ e b) : detach e a b d = e d := by
  simp only [detach]
  rw [Equiv.swap_apply_of_ne_of_ne h1 h4]
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h
    exact h3 (by rw [← h, he])
  · intro h
    exact h2 (he.injective h)

/-- Cutting out a pair of partners changes nothing. -/
theorem detach_of_eq (he : Function.Involutive e) {a b : α} (h : e a = b) : detach e a b = e := by
  have hb : e b = a := by rw [← h, he]
  funext d
  simp only [detach, hb, Equiv.swap_self, Equiv.refl_apply]

/-- Cutting out the pair `a`, `b` does not change the partner of a point which, like its partner,
is neither `a` nor `b`. -/
theorem detach_of_apply_ne (he : Function.Involutive e) {a b d : α} (h1 : d ≠ a) (h2 : d ≠ b)
    (h3 : e d ≠ a) (h4 : e d ≠ b) : detach e a b d = e d :=
  detach_of_ne he h1 h2 (fun h => h3 (by rw [h, he])) (fun h => h4 (by rw [h, he]))

/-- If the partner of `x` is `a`, then after the pair `a`, `b` is cut out the partner of `x` is
the former partner of `b`. -/
theorem detach_apply_of_eq_left {e : α → α} (h2 : ∀ x, e (e x) = x) (h : ∀ x, e x ≠ x) {a b x : α}
    (hab : a ≠ b) (hx : e x = a) : detach e a b x = e b := by
  have hx' : x = e a := by rw [← hx, h2]
  rw [hx']
  exact detach_partner h2 h hab

/-- If the partner of `x` is `b`, then after the pair `a`, `b` is cut out the partner of `x` is
the former partner of `a`. -/
theorem detach_apply_of_eq_right {e : α → α} (h2 : ∀ x, e (e x) = x) (h : ∀ x, e x ≠ x) {a b x : α}
    (hab : a ≠ b) (hx : e x = b) : detach e a b x = e a := by
  have hx' : x = e b := by rw [← hx, h2]
  have h3 := detach_partner h2 h hab
  have h4 := detach_detach h2 a b (e a)
  rw [h3] at h4
  rw [hx']
  exact h4

/-- A point that is neither `a` nor `b` and whose partner is neither `a` nor `b` keeps its
partner when the pair `a`, `b` is cut out. -/
theorem detach_apply_of_ne_of_ne {e : α → α} (h2 : ∀ x, e (e x) = x) {a b x : α} (hxa : x ≠ a)
    (hxb : x ≠ b) (hea : e x ≠ a) (heb : e x ≠ b) : detach e a b x = e x :=
  detach_of_pair h2 rfl hxa hea hxb heb

/-- Cutting out the pair `a`, `b` and cutting out the pair `b`, `a` give the same pairing. -/
theorem detach_comm {e : α → α} (h2 : ∀ x, e (e x) = x) (h : ∀ x, e x ≠ x) {a b : α}
    (hab : a ≠ b) : detach e a b = detach e b a := by
  funext x
  by_cases hxa : x = a
  · rw [hxa, detach_left h2 h hab, detach_right h hab.symm]
  by_cases hxb : x = b
  · rw [hxb, detach_right h hab, detach_left h2 h hab.symm]
  by_cases hea : e x = a
  · rw [detach_apply_of_eq_left h2 h hab hea, detach_apply_of_eq_right h2 h hab.symm hea]
  by_cases heb : e x = b
  · rw [detach_apply_of_eq_right h2 h hab heb, detach_apply_of_eq_left h2 h hab.symm heb]
  rw [detach_apply_of_ne_of_ne h2 hxa hxb hea heb, detach_apply_of_ne_of_ne h2 hxb hxa heb hea]

/-- Let `a`, `b` be partners in a second pairing `S`.  After the pair `a`, `b` is cut out of the
pairing `e`, a point whose partner was `a` or `b` is joined to the point reached by passing from
its old partner along `S` and then along `e`. -/
theorem detach_of_apply_eq (he : Function.Involutive e) (hne : ∀ d, e d ≠ d) {S : α → α}
    (hS : Function.Involutive S) {a b d : α} (hab : a ≠ b) (hSa : S a = b)
    (h : e d = a ∨ e d = b) : detach e a b d = e (S (e d)) := by
  have hSb : S b = a := by rw [← hSa, hS]
  have hp : detach e a b (e a) = e b := detach_partner he hne hab
  rcases h with h | h
  · have hd : d = e a := by rw [← h, he]
    rw [h, hSa, hd, hp]
  · have hd : d = e b := by rw [← h, he]
    rw [h, hSb, hd, ← hp, detach_detach he]

/-- After two pairs of points have been cut out of a pairing one after the other, each of the four
points has its prescribed partner. -/
theorem detach_detach_apply (he : Function.Involutive e) (hne : ∀ d, e d ≠ d) {a b a' b' : α}
    (hab : a ≠ b) (haa' : a ≠ a') (hab' : a ≠ b') (hba' : b ≠ a') (hbb' : b ≠ b')
    (ha'b' : a' ≠ b') :
    detach (detach e a b) a' b' a = b ∧ detach (detach e a b) a' b' b = a ∧
      detach (detach e a b) a' b' a' = b' ∧ detach (detach e a b) a' b' b' = a' := by
  have he1 := detach_involutive he a b
  have hne1 := detach_ne hne a b
  have e1a : detach e a b a = b := detach_left he hne hab
  have e1b : detach e a b b = a := detach_right hne hab
  refine ⟨?_, ?_, detach_left he1 hne1 ha'b', detach_right hne1 ha'b'⟩
  · rw [detach_of_ne he1 haa' hab', e1a]
    · intro h
      exact hba' (e1a.symm.trans ((congrArg (detach e a b) h).trans (he1 a')))
    · intro h
      exact hbb' (e1a.symm.trans ((congrArg (detach e a b) h).trans (he1 b')))
  · rw [detach_of_ne he1 hba' hbb', e1b]
    · intro h
      exact haa' (e1b.symm.trans ((congrArg (detach e a b) h).trans (he1 a')))
    · intro h
      exact hab' (e1b.symm.trans ((congrArg (detach e a b) h).trans (he1 b')))

/-- Let `a`, `b` and `a'`, `b'` be two pairs of partners of a second pairing `S`, four different
points.  After both pairs are cut out of the pairing `e`, a point `d` outside the pairs whose
partner lay in the pairs, as did the point reached from there along `S` and `e`, is joined to the
point reached by passing along `S` and `e` once more. -/
theorem detach_detach_eq_of_apply_mem {S : α → α} (he : Function.Involutive e) (hne : ∀ x, e x ≠ x)
    (hS : Function.Involutive S) (hSne : ∀ x, S x ≠ x) {a b a' b' d : α} (hSa : S a = b)
    (hSa' : S a' = b') (hab : a ≠ b) (haa' : a ≠ a') (hab' : a ≠ b') (hba' : b ≠ a')
    (hbb' : b ≠ b') (ha'b' : a' ≠ b') (hda : d ≠ a) (hdb : d ≠ b) (hda' : d ≠ a') (hdb' : d ≠ b')
    (h1 : e d = a ∨ e d = b ∨ e d = a' ∨ e d = b')
    (h2 : e (S (e d)) = a ∨ e (S (e d)) = b ∨ e (S (e d)) = a' ∨ e (S (e d)) = b') :
    detach (detach e a b) a' b' d = e (S (e (S (e d)))) := by
  have hSb : S b = a := by rw [← hSa, hS]
  have hSb' : S b' = a' := by rw [← hSa', hS]
  have he1 := detach_involutive he a b
  have hne1 := detach_ne hne a b
  obtain ⟨p, hp⟩ : ∃ p, e d = p := ⟨_, rfl⟩
  rw [hp] at h1 h2 ⊢
  obtain ⟨p2, hp2⟩ : ∃ p2, e (S p) = p2 := ⟨_, rfl⟩
  rw [hp2] at h2 ⊢
  have hpd : e p = d := by rw [← hp, he]
  have hp2' : e p2 = S p := by rw [← hp2, he]
  have k2 : p2 ≠ S p := fun h => hne (S p) (hp2.trans h)
  have hA : (p = a ∨ p = b) → detach (detach e a b) a' b' d = e (S p2) := by
    intro hpab
    have hSp : S p = a ∨ S p = b := by
      rcases hpab with h | h
      · exact Or.inr ((congrArg S h).trans hSa)
      · exact Or.inl ((congrArg S h).trans hSb)
    have e1d : detach e a b d = p2 := by
      rw [detach_of_apply_eq he hne hS hab hSa (hpab.imp (fun h => hp.trans h) fun h => hp.trans h),
        hp, hp2]
    have k1 : p2 ≠ p := by
      intro h
      have hSpd : S p = d := hp2'.symm.trans ((congrArg e h).trans hpd)
      rcases hSp with h' | h'
      · exact hda (hSpd.symm.trans h')
      · exact hdb (hSpd.symm.trans h')
    have hp2ab : p2 ≠ a ∧ p2 ≠ b := by
      rcases hpab with h | h
      · exact ⟨fun h' => k1 (h'.trans h.symm), fun h' => k2 (h'.trans ((congrArg S h).trans hSa).symm)⟩
      · exact ⟨fun h' => k2 (h'.trans ((congrArg S h).trans hSb).symm), fun h' => k1 (h'.trans h.symm)⟩
    have hp2ab' : p2 = a' ∨ p2 = b' := by
      rcases h2 with h | h | h | h
      · exact absurd h hp2ab.1
      · exact absurd h hp2ab.2
      · exact Or.inl h
      · exact Or.inr h
    rw [detach_of_apply_eq he1 hne1 hS ha'b' hSa'
      (hp2ab'.imp (fun h => e1d.trans h) fun h => e1d.trans h), e1d]
    have hq2 : S p2 = b' ∨ S p2 = a' := by
      rcases hp2ab' with h | h
      · exact Or.inl ((congrArg S h).trans hSa')
      · exact Or.inr ((congrArg S h).trans hSb')
    have m1 : e (S p2) ≠ p := by
      intro h'
      have hd2 : S p2 = d := (he (S p2)).symm.trans ((congrArg e h').trans hpd)
      rcases hq2 with h | h
      · exact hdb' (hd2.symm.trans h)
      · exact hda' (hd2.symm.trans h)
    have m2 : e (S p2) ≠ S p := by
      intro h'
      exact hSne p2 ((he (S p2)).symm.trans ((congrArg e h').trans hp2))
    have hq2a : S p2 ≠ a := by
      rcases hq2 with h | h
      · exact fun h' => hab' (h'.symm.trans h)
      · exact fun h' => haa' (h'.symm.trans h)
    have hq2b : S p2 ≠ b := by
      rcases hq2 with h | h
      · exact fun h' => hbb' (h'.symm.trans h)
      · exact fun h' => hba' (h'.symm.trans h)
    rcases hpab with h | h
    · exact detach_of_apply_ne he hq2a hq2b (fun h' => m1 (h'.trans h.symm))
        fun h' => m2 (h'.trans ((congrArg S h).trans hSa).symm)
    · exact detach_of_apply_ne he hq2a hq2b
        (fun h' => m2 (h'.trans ((congrArg S h).trans hSb).symm)) fun h' => m1 (h'.trans h.symm)
  have hB : (p = a' ∨ p = b') → detach (detach e a b) a' b' d = e (S p2) := by
    intro hpab
    have hSp : S p = a' ∨ S p = b' := by
      rcases hpab with h | h
      · exact Or.inr ((congrArg S h).trans hSa')
      · exact Or.inl ((congrArg S h).trans hSb')
    have hpa : p ≠ a ∧ p ≠ b := by
      rcases hpab with h | h
      · exact ⟨fun h' => haa' (h'.symm.trans h), fun h' => hba' (h'.symm.trans h)⟩
      · exact ⟨fun h' => hab' (h'.symm.trans h), fun h' => hbb' (h'.symm.trans h)⟩
    have e1d : detach e a b d = p := by
      rw [detach_of_apply_ne he hda hdb (fun h => hpa.1 (hp.symm.trans h))
        fun h => hpa.2 (hp.symm.trans h), hp]
    rw [detach_of_apply_eq he1 hne1 hS ha'b' hSa'
      (hpab.imp (fun h => e1d.trans h) fun h => e1d.trans h), e1d]
    have k1 : p2 ≠ p := by
      intro h
      have hSpd : S p = d := hp2'.symm.trans ((congrArg e h).trans hpd)
      rcases hSp with h' | h'
      · exact hda' (hSpd.symm.trans h')
      · exact hdb' (hSpd.symm.trans h')
    have hp2ab : p2 ≠ a' ∧ p2 ≠ b' := by
      rcases hpab with h | h
      · exact ⟨fun h' => k1 (h'.trans h.symm),
          fun h' => k2 (h'.trans ((congrArg S h).trans hSa').symm)⟩
      · exact ⟨fun h' => k2 (h'.trans ((congrArg S h).trans hSb').symm),
          fun h' => k1 (h'.trans h.symm)⟩
    have hp2ab' : p2 = a ∨ p2 = b := by
      rcases h2 with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hp2ab.1
      · exact absurd h hp2ab.2
    rw [detach_of_apply_eq he hne hS hab hSa
      (hp2ab'.imp (fun h => hp2.trans h) fun h => hp2.trans h), hp2]
  rcases h1 with h | h | h | h
  · exact hA (Or.inl h)
  · exact hA (Or.inr h)
  · exact hB (Or.inl h)
  · exact hB (Or.inr h)

/-- Let `a`, `b` be partners in a second pairing `S`, and let `a'`, `b'` be two further points.
After the pair `a`, `b` is cut out of the pairing `e`, the points `a'` and `b'` are partners
exactly when they were partners in `e`, or the partners of `a` and `b` in `e` are `a'` and
`b'`. -/
theorem detach_apply_eq_iff {S : α → α} (he : Function.Involutive e) (hne : ∀ x, e x ≠ x)
    (hS : Function.Involutive S) {a b a' b' : α} (hSa : S a = b) (hab : a ≠ b) (haa' : a ≠ a')
    (hab' : a ≠ b') (hba' : b ≠ a') (hbb' : b ≠ b') :
    detach e a b a' = b' ↔
      e a' = b' ∨ (e a ≠ b ∧ (e a = a' ∨ e a = b') ∧ (e b = a' ∨ e b = b')) := by
  have hSb : S b = a := by rw [← hSa, hS]
  constructor
  · intro h
    by_cases hc : e a = b
    · left
      rw [detach_of_eq he hc] at h
      exact h
    · by_cases h1 : e a' = a
      · right
        have ha : e a = a' := by rw [← h1, he]
        rw [detach_of_apply_eq he hne hS hab hSa (Or.inl h1), h1, hSa] at h
        exact ⟨hc, Or.inl ha, Or.inr h⟩
      · by_cases h2 : e a' = b
        · right
          have hb : e b = a' := by rw [← h2, he]
          rw [detach_of_apply_eq he hne hS hab hSa (Or.inr h2), h2, hSb] at h
          exact ⟨hc, Or.inr h, Or.inl hb⟩
        · left
          rw [detach_of_apply_ne he haa'.symm hba'.symm h1 h2] at h
          exact h
  · rintro (h | ⟨hc, h1, h2⟩)
    · rw [detach_of_apply_ne he haa'.symm hba'.symm (fun h' => hab' (h'.symm.trans h))
        fun h' => hbb' (h'.symm.trans h)]
      exact h
    · rcases h1 with h1 | h1
      · have ha : e a' = a := by rw [← h1, he]
        rw [detach_of_apply_eq he hne hS hab hSa (Or.inl ha), ha, hSa]
        rcases h2 with h2 | h2
        · exact absurd (he.injective (h1.trans h2.symm)) hab
        · exact h2
      · rcases h2 with h2 | h2
        · have hb : e a' = b := by rw [← h2, he]
          rw [detach_of_apply_eq he hne hS hab hSa (Or.inr hb), hb, hSb]
          exact h1
        · exact absurd (he.injective (h1.trans h2.symm)) hab

end Detach

namespace PD

variable (D : PD)

/-- The two arcs of a smoothing at the crossing `c`: the darts `0` and `2` are joined to the darts
`1` and `3`, in this order or in the other. -/
theorem smooth_zero_two (s : D.State) (c : D.Crossing) :
    (D.smooth s (c, 0) = (c, 1) ∧ D.smooth s (c, 2) = (c, 3)) ∨
      (D.smooth s (c, 0) = (c, 3) ∧ D.smooth s (c, 2) = (c, 1)) := by
  have h02 : D.isOver (c, 2) = D.isOver (c, 0) := by
    have h1 := D.isOver_rot c 0
    have h2 := D.isOver_rot c (0 + 1)
    rw [h1, Bool.not_not] at h2
    exact h2
  have e23 : (2 : ZMod 4) + 1 = 3 := by decide
  have e03 : (0 : ZMod 4) - 1 = 3 := by decide
  have e21 : (2 : ZMod 4) - 1 = 1 := by decide
  by_cases hc : D.isOver (c, 0) = s c
  · left
    exact ⟨(if_pos hc).trans (congrArg (Prod.mk c) (zero_add 1)),
      (if_pos (h02.trans hc)).trans (congrArg (Prod.mk c) e23)⟩
  · right
    exact ⟨(if_neg hc).trans (congrArg (Prod.mk c) e03),
      (if_neg (fun h2 => hc (h02.symm.trans h2))).trans (congrArg (Prod.mk c) e21)⟩

/-- The darts `0` and `2` at a crossing and their partners under a smoothing are four different
darts. -/
theorem smooth_zero_two_ne (s : D.State) (c : D.Crossing) :
    ((c, 0) : D.Dart) ≠ D.smooth s (c, 0) ∧ ((c, 0) : D.Dart) ≠ (c, 2) ∧
      ((c, 0) : D.Dart) ≠ D.smooth s (c, 2) ∧ D.smooth s (c, 0) ≠ (c, 2) ∧
      D.smooth s (c, 0) ≠ D.smooth s (c, 2) ∧ ((c, 2) : D.Dart) ≠ D.smooth s (c, 2) := by
  have hc : ∀ i j : ZMod 4, i ≠ j → ((c, i) : D.Dart) ≠ (c, j) := fun i j h h' =>
    h (congrArg Prod.snd h')
  rcases D.smooth_zero_two s c with ⟨h0, h2⟩ | ⟨h0, h2⟩
  · rw [h0, h2]
    exact ⟨hc 0 1 (by decide), hc 0 2 (by decide), hc 0 3 (by decide), hc 1 2 (by decide),
      hc 1 3 (by decide), hc 2 3 (by decide)⟩
  · rw [h0, h2]
    exact ⟨hc 0 3 (by decide), hc 0 2 (by decide), hc 0 1 (by decide), hc 3 2 (by decide),
      hc 3 1 (by decide), hc 2 1 (by decide)⟩

/-- The darts at a crossing are the darts `0` and `2` and their partners under a smoothing. -/
theorem eq_zero_or_smooth (s : D.State) (c : D.Crossing) (i : ZMod 4) :
    ((c, i) : D.Dart) = (c, 0) ∨ (c, i) = D.smooth s (c, 0) ∨ ((c, i) : D.Dart) = (c, 2) ∨
      (c, i) = D.smooth s (c, 2) := by
  have hi : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases D.smooth_zero_two s c with ⟨h0, h2⟩ | ⟨h0, h2⟩
  · rw [h0, h2]
    rcases hi i with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rw [h0, h2]
    rcases hi i with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl rfl)

/-- After the two arcs of a smoothing at the crossing `c` are cut out of the arcs of a diagram,
the four darts at `c` are joined as the smoothing joins them. -/
theorem detach_smooth_apply (s : D.State) (c : D.Crossing) :
    detach (detach D.edge (c, 0) (D.smooth s (c, 0))) (c, 2) (D.smooth s (c, 2)) (c, 0) =
        D.smooth s (c, 0) ∧
      detach (detach D.edge (c, 0) (D.smooth s (c, 0))) (c, 2) (D.smooth s (c, 2))
        (D.smooth s (c, 0)) = (c, 0) ∧
      detach (detach D.edge (c, 0) (D.smooth s (c, 0))) (c, 2) (D.smooth s (c, 2)) (c, 2) =
        D.smooth s (c, 2) ∧
      detach (detach D.edge (c, 0) (D.smooth s (c, 0))) (c, 2) (D.smooth s (c, 2))
        (D.smooth s (c, 2)) = (c, 2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := D.smooth_zero_two_ne s c
  exact detach_detach_apply D.edge_edge D.edge_ne h1 h2 h3 h4 h5 h6

/-- After the two arcs of a smoothing at the crossing `c` are cut out, every dart at `c` is joined
to its partner under the smoothing. -/
theorem detach_smooth_eq_smooth (s : D.State) (c : D.Crossing) (i : ZMod 4) :
    detach (detach D.edge (c, 0) (D.smooth s (c, 0))) (c, 2) (D.smooth s (c, 2)) (c, i) =
      D.smooth s (c, i) := by
  obtain ⟨h1, h2, h3, h4⟩ := D.detach_smooth_apply s c
  rcases D.eq_zero_or_smooth s c i with h | h | h | h
  · rw [h, h1]
  · rw [h, h2, D.smooth_involutive s]
  · rw [h, h3]
  · rw [h, h4, D.smooth_involutive s]

/-- After the two arcs of a smoothing at the crossing `c` are cut out, the arcs of the diagram
join the darts at `c` among themselves. -/
theorem detach_smooth_fst_eq (s : D.State) (c : D.Crossing) (i : ZMod 4) :
    (detach (detach D.edge (c, 0) (D.smooth s (c, 0))) (c, 2) (D.smooth s (c, 2)) (c, i)).1 =
      c := by
  rw [D.detach_smooth_eq_smooth s c i]
  unfold smooth
  split <;> rfl

/-- After the two arcs of a smoothing at the crossing `c` are cut out, the arcs of the diagram
join the darts away from `c` among themselves. -/
theorem detach_smooth_fst_ne (s : D.State) (c : D.Crossing) (d : D.Dart) (hd : d.1 ≠ c) :
    (detach (detach D.edge (c, 0) (D.smooth s (c, 0))) (c, 2) (D.smooth s (c, 2)) d).1 ≠ c := by
  intro h
  apply hd
  have hinv := detach_involutive (detach_involutive D.edge_edge (c, 0) (D.smooth s (c, 0)))
    (c, 2) (D.smooth s (c, 2)) d
  generalize detach (detach D.edge (c, 0) (D.smooth s (c, 0))) (c, 2) (D.smooth s (c, 2)) d = x
    at h hinv
  obtain ⟨j, i⟩ := x
  have hj : j = c := h
  subst hj
  rw [← hinv]
  exact D.detach_smooth_fst_eq s j i

/-- After the two arcs of a smoothing at the crossing `c` are cut out, an arc of the diagram that
does not end at `c` is still an arc. -/
theorem detach_smooth_of_ne (s : D.State) (c : D.Crossing) (d : D.Dart) (hd : d.1 ≠ c)
    (hd' : (D.edge d).1 ≠ c) :
    detach (detach D.edge (c, 0) (D.smooth s (c, 0))) (c, 2) (D.smooth s (c, 2)) d =
      D.edge d := by
  have hne : ∀ x y : D.Dart, x.1 ≠ c → y.1 = c → x ≠ y := fun x y hx hy h => hx (h ▸ hy)
  have h0 : (D.smooth s (c, 0)).1 = c := by unfold smooth; split <;> rfl
  have h2 : (D.smooth s (c, 2)).1 = c := by unfold smooth; split <;> rfl
  have e1 : detach D.edge (c, 0) (D.smooth s (c, 0)) d = D.edge d :=
    detach_of_apply_ne D.edge_edge (hne d _ hd rfl) (hne d _ hd h0) (hne _ _ hd' rfl)
      (hne _ _ hd' h0)
  rw [detach_of_apply_ne (detach_involutive D.edge_edge _ _) (hne d _ hd rfl) (hne d _ hd h2), e1]
  · rw [e1]
    exact hne _ _ hd' rfl
  · rw [e1]
    exact hne _ _ hd' h2

/-- After the two arcs of a smoothing at the crossing `c` are cut out, an arc of the diagram that
led from a dart `d` away from `c` to a dart at `c` is continued along the arc of the smoothing
and along the arc of the diagram that follows it, when that arc leads away from `c`. -/
theorem detach_smooth_of_edge (s : D.State) (c : D.Crossing) (d : D.Dart) (hd : d.1 ≠ c)
    (hd' : (D.edge d).1 = c) (hd'' : (D.edge (D.smooth s (D.edge d))).1 ≠ c) :
    detach (detach D.edge (c, 0) (D.smooth s (c, 0))) (c, 2) (D.smooth s (c, 2)) d =
      D.edge (D.smooth s (D.edge d)) := by
  have hne : ∀ x y : D.Dart, x.1 ≠ c → y.1 = c → x ≠ y := fun x y hx hy h => hx (h ▸ hy)
  have h0 : (D.smooth s (c, 0)).1 = c := by unfold smooth; split <;> rfl
  have h2 : (D.smooth s (c, 2)).1 = c := by unfold smooth; split <;> rfl
  have hS := D.smooth_involutive s
  have he1 := detach_involutive D.edge_edge (c, 0) (D.smooth s (c, 0))
  have hne1 := detach_ne D.edge_ne (c, 0) (D.smooth s (c, 0))
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := D.smooth_zero_two_ne s c
  obtain ⟨j, i, h⟩ : ∃ j i, D.edge d = (j, i) := ⟨_, _, rfl⟩
  have hj : (D.edge d).1 = j := by rw [h]
  rw [hd'] at hj
  subst hj
  rw [h] at hd''
  rw [h]
  rcases D.eq_zero_or_smooth s c i with hp | hp | hp | hp
  · -- the arc ends at the first pair
    have e1 : detach D.edge (c, 0) (D.smooth s (c, 0)) d = D.edge (D.smooth s (c, i)) := by
      rw [detach_of_apply_eq D.edge_edge D.edge_ne hS n1 rfl (Or.inl (h.trans hp)), h]
    rw [detach_of_apply_ne he1 (hne d _ hd rfl) (hne d _ hd h2), e1]
    · rw [e1]
      exact hne _ _ hd'' rfl
    · rw [e1]
      exact hne _ _ hd'' h2
  · have e1 : detach D.edge (c, 0) (D.smooth s (c, 0)) d = D.edge (D.smooth s (c, i)) := by
      rw [detach_of_apply_eq D.edge_edge D.edge_ne hS n1 rfl (Or.inr (h.trans hp)), h]
    rw [detach_of_apply_ne he1 (hne d _ hd rfl) (hne d _ hd h2), e1]
    · rw [e1]
      exact hne _ _ hd'' rfl
    · rw [e1]
      exact hne _ _ hd'' h2
  · -- the arc ends at the second pair
    have e1 : detach D.edge (c, 0) (D.smooth s (c, 0)) d = (c, i) := by
      rw [detach_of_apply_ne D.edge_edge (hne d _ hd rfl) (hne d _ hd h0), h]
      · rw [h, hp]
        exact n2.symm
      · rw [h, hp]
        exact n4.symm
    rw [detach_of_apply_eq he1 hne1 hS n6 rfl (Or.inl (e1.trans hp)), e1]
    have hq : D.smooth s (c, i) = D.smooth s (c, 2) := by rw [hp]
    rw [hq] at hd'' ⊢
    refine detach_of_apply_ne D.edge_edge n3.symm n5.symm (hne _ _ hd'' rfl) (hne _ _ hd'' h0)
  · have e1 : detach D.edge (c, 0) (D.smooth s (c, 0)) d = (c, i) := by
      rw [detach_of_apply_ne D.edge_edge (hne d _ hd rfl) (hne d _ hd h0), h]
      · rw [h, hp]
        exact n3.symm
      · rw [h, hp]
        exact n5.symm
    rw [detach_of_apply_eq he1 hne1 hS n6 rfl (Or.inr (e1.trans hp)), e1]
    have hq : D.smooth s (c, i) = (c, 2) := by rw [hp, hS]
    rw [hq] at hd'' ⊢
    refine detach_of_apply_ne D.edge_edge n2.symm n4.symm (hne _ _ hd'' rfl) (hne _ _ hd'' h0)

/-- A dart at the crossing `c` is one of the darts `0` and `2` or one of their partners under a
smoothing. -/
theorem eq_zero_or_smooth_of_fst (s : D.State) (c : D.Crossing) (x : D.Dart) (hx : x.1 = c) :
    x = (c, 0) ∨ x = D.smooth s (c, 0) ∨ x = (c, 2) ∨ x = D.smooth s (c, 2) := by
  have h : x = (c, x.2) := Prod.ext hx rfl
  rw [h]
  exact D.eq_zero_or_smooth s c x.2

/-- After the two arcs of a smoothing at the crossing `c` are cut out, an arc of the diagram that
led from a dart `d` away from `c` to a dart at `c`, and whose continuation along the smoothing and
the next arc of the diagram ends at `c` again, is continued once more in the same way. -/
theorem detach_smooth_of_edge_edge (s : D.State) (c : D.Crossing) (d : D.Dart) (hd : d.1 ≠ c)
    (hd' : (D.edge d).1 = c) (hd'' : (D.edge (D.smooth s (D.edge d))).1 = c) :
    detach (detach D.edge (c, 0) (D.smooth s (c, 0))) (c, 2) (D.smooth s (c, 2)) d =
      D.edge (D.smooth s (D.edge (D.smooth s (D.edge d)))) := by
  have hne : ∀ x y : D.Dart, x.1 ≠ c → y.1 = c → x ≠ y := fun x y hx hy h => hx (h ▸ hy)
  have h0 : (D.smooth s (c, 0)).1 = c := by unfold smooth; split <;> rfl
  have h2 : (D.smooth s (c, 2)).1 = c := by unfold smooth; split <;> rfl
  have hSne : ∀ x, D.smooth s x ≠ x := by
    intro x
    have h : ∀ i : ZMod 4, i + 1 ≠ i ∧ i - 1 ≠ i := by decide
    unfold smooth
    split
    · intro h'; exact (h x.2).1 (congrArg Prod.snd h')
    · intro h'; exact (h x.2).2 (congrArg Prod.snd h')
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := D.smooth_zero_two_ne s c
  exact detach_detach_eq_of_apply_mem D.edge_edge D.edge_ne (D.smooth_involutive s) hSne rfl rfl
    n1 n2 n3 n4 n5 n6 (hne d _ hd rfl) (hne d _ hd h0) (hne d _ hd rfl) (hne d _ hd h2)
    (D.eq_zero_or_smooth_of_fst s c _ hd') (D.eq_zero_or_smooth_of_fst s c _ hd'')

/-- The arcs of a diagram after the two arcs of a smoothing at the crossing `c` are cut out: the
darts at `c` are joined as the smoothing joins them, and from a dart away from `c` one follows
the arc of the diagram and, each time it ends at `c`, the arc of the smoothing and the next arc
of the diagram. -/
theorem detach_smooth_eq_ite (s : D.State) (c : D.Crossing) (d : D.Dart) :
    detach (detach D.edge (c, 0) (D.smooth s (c, 0))) (c, 2) (D.smooth s (c, 2)) d =
      if d.1 = c then D.smooth s d
      else if (D.edge d).1 ≠ c then D.edge d
      else if (D.edge (D.smooth s (D.edge d))).1 ≠ c then D.edge (D.smooth s (D.edge d))
      else D.edge (D.smooth s (D.edge (D.smooth s (D.edge d)))) := by
  by_cases hd : d.1 = c
  · rw [if_pos hd]
    have h : d = (c, d.2) := Prod.ext hd rfl
    rw [h]
    exact D.detach_smooth_eq_smooth s c d.2
  · rw [if_neg hd]
    by_cases hd' : (D.edge d).1 ≠ c
    · rw [if_pos hd']
      exact D.detach_smooth_of_ne s c d hd hd'
    · rw [if_neg hd']
      have hd1 : (D.edge d).1 = c := not_not.mp hd'
      by_cases hd'' : (D.edge (D.smooth s (D.edge d))).1 ≠ c
      · rw [if_pos hd'']
        exact D.detach_smooth_of_edge s c d hd hd1 hd''
      · rw [if_neg hd'']
        exact D.detach_smooth_of_edge_edge s c d hd hd1 (not_not.mp hd'')

/-- The circles that close up at the crossing `c` when it is smoothed, counted through the
arcs that remain after the first arc of the smoothing is cut out, and counted directly: an arc of
the smoothing whose two ends are joined by an arc of the diagram closes up, and so do the four
darts at `c` when the arcs of the diagram join them in pairs in the other way. -/
theorem detach_loops_eq (s : D.State) (c : D.Crossing) :
    ((if D.edge (c, 0) = D.smooth s (c, 0) then 1 else 0) +
      (if detach D.edge (c, 0) (D.smooth s (c, 0)) (c, 2) = D.smooth s (c, 2) then 1 else 0) : ℕ) =
      (if D.edge (c, 0) = D.smooth s (c, 0) then 1 else 0) +
        (if D.edge (c, 2) = D.smooth s (c, 2) then 1 else 0) +
        (if (D.edge (c, 0)).1 = c ∧ (D.edge (D.smooth s (c, 0))).1 = c ∧
          D.edge (c, 0) ≠ D.smooth s (c, 0) then 1 else 0) := by
  have h0 : (D.smooth s (c, 0)).1 = c := by unfold smooth; split <;> rfl
  have h2 : (D.smooth s (c, 2)).1 = c := by unfold smooth; split <;> rfl
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := D.smooth_zero_two_ne s c
  have key := detach_apply_eq_iff D.edge_edge D.edge_ne (D.smooth_involutive s)
    (rfl : D.smooth s (c, 0) = D.smooth s (c, 0)) n1 n2 n3 n4 n5
  have hX : ((D.edge (c, 0)).1 = c ∧ (D.edge (D.smooth s (c, 0))).1 = c ∧
      D.edge (c, 0) ≠ D.smooth s (c, 0)) ↔
      (D.edge (c, 0) ≠ D.smooth s (c, 0) ∧
        (D.edge (c, 0) = (c, 2) ∨ D.edge (c, 0) = D.smooth s (c, 2)) ∧
        (D.edge (D.smooth s (c, 0)) = (c, 2) ∨
          D.edge (D.smooth s (c, 0)) = D.smooth s (c, 2))) := by
    constructor
    · rintro ⟨ha, hb, hc⟩
      refine ⟨hc, ?_, ?_⟩
      · rcases D.eq_zero_or_smooth_of_fst s c _ ha with h | h | h | h
        · exact absurd h (D.edge_ne _)
        · exact absurd h hc
        · exact Or.inl h
        · exact Or.inr h
      · rcases D.eq_zero_or_smooth_of_fst s c _ hb with h | h | h | h
        · exact absurd ((congrArg D.edge h).symm.trans (D.edge_edge _)) hc
        · exact absurd h (D.edge_ne _)
        · exact Or.inl h
        · exact Or.inr h
    · rintro ⟨hc, ha, hb⟩
      refine ⟨?_, ?_, hc⟩
      · rcases ha with h | h
        · rw [h]
        · rw [h, h2]
      · rcases hb with h | h
        · rw [h]
        · rw [h, h2]
  have hexcl : D.edge (c, 2) = D.smooth s (c, 2) →
      ¬ (D.edge (c, 0) = (c, 2) ∨ D.edge (c, 0) = D.smooth s (c, 2)) := by
    intro h h'
    rcases h' with h' | h'
    · have h3 : D.edge (c, 2) = (c, 0) := by rw [← h', D.edge_edge]
      exact n3 (h3.symm.trans h)
    · have h3 : D.edge (D.smooth s (c, 2)) = (c, 0) := by rw [← h', D.edge_edge]
      have h4 : D.edge (D.smooth s (c, 2)) = (c, 2) := by rw [← h, D.edge_edge]
      exact n2 (h3.symm.trans h4)
  by_cases hA : D.edge (c, 0) = D.smooth s (c, 0)
  · have hB : ¬ ((D.edge (c, 0)).1 = c ∧ (D.edge (D.smooth s (c, 0))).1 = c ∧
        D.edge (c, 0) ≠ D.smooth s (c, 0)) := fun h => h.2.2 hA
    rw [if_neg hB, detach_of_eq D.edge_edge hA]
    rfl
  · by_cases hC : D.edge (c, 2) = D.smooth s (c, 2)
    · have hB : ¬ ((D.edge (c, 0)).1 = c ∧ (D.edge (D.smooth s (c, 0))).1 = c ∧
          D.edge (c, 0) ≠ D.smooth s (c, 0)) := fun h => hexcl hC (hX.mp h).2.1
      rw [if_neg hB, if_pos hC, if_pos (key.mpr (Or.inl hC))]
    · by_cases hB : (D.edge (c, 0)).1 = c ∧ (D.edge (D.smooth s (c, 0))).1 = c ∧
          D.edge (c, 0) ≠ D.smooth s (c, 0)
      · rw [if_pos hB, if_neg hC, if_pos (key.mpr (Or.inr (hX.mp hB)))]
      · have hD : ¬ detach D.edge (c, 0) (D.smooth s (c, 0)) (c, 2) = D.smooth s (c, 2) :=
          fun h => (key.mp h).elim hC fun h' => hB (hX.mpr h')
        rw [if_neg hB, if_neg hC, if_neg hD]

end PD

end Diagram
