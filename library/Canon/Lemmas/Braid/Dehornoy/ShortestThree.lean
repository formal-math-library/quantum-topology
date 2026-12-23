import Canon.Lemmas.Braid.Dehornoy.SigmaWord
import Mathlib.Algebra.Group.Semiconj.Basic

/-!
# Shortest words on two and three strands

Every braid on two or on three strands has a word that is at once shortest among its words and
`σ`-consistent: empty, or with the generator of least index occurring with one sign only. On two
strands a shortest word repeats one letter. On three strands the proof goes by induction on the
length: a shortest word `x u`, where `u` is consistent, is consistent unless `x` is `σ_0 ^ e` and
`u` is `σ_1 ^ k σ_0 ^ (-e) r`; the handle `σ_0 ^ e σ_1 ^ k σ_0 ^ (-e)` is then replaced by the word
`σ_1 ^ (-e) σ_0 ^ k σ_1 ^ e` of the same length, which begins with a letter `σ_1 ^ (-e)`, and such
a letter in front of a consistent word never spoils a shortest word.

Words are lists of letters; the letter `(j, true)` is the generator `σ j` and the letter
`(j, false)` is its inverse. The conditions are written out on the words, so that the lemmas do
not depend on a packaging of `σ`-positive words.
-/

namespace Braid

namespace BraidGroup

variable {n : ℕ}

/-- Every braid has a shortest word. -/
theorem exists_shortest_word (β : BraidGroup n) :
    ∃ w : List (Fin (n - 1) × Bool), mk n (FreeGroup.mk w) = β ∧
      ∀ w' : List (Fin (n - 1) × Bool), mk n (FreeGroup.mk w') = β → w.length ≤ w'.length := by
  classical
  have hex : ∃ k, ∃ w : List (Fin (n - 1) × Bool), mk n (FreeGroup.mk w) = β ∧ w.length = k := by
    obtain ⟨x, rfl⟩ := mk_surjective n β
    exact ⟨_, x.toWord, by rw [FreeGroup.mk_toWord], rfl⟩
  obtain ⟨w, hw, hlen⟩ := Nat.find_spec hex
  refine ⟨w, hw, fun w' hw' => ?_⟩
  rw [hlen]
  exact Nat.find_min' hex ⟨w', hw', rfl⟩

/-- Two adjacent letters that are inverse to each other can be removed from a word. -/
theorem mk_mk_append_cancel (p s : List (Fin (n - 1) × Bool)) (j : Fin (n - 1)) (b : Bool) :
    mk n (FreeGroup.mk (p ++ (j, b) :: (j, !b) :: s)) = mk n (FreeGroup.mk (p ++ s)) :=
  congrArg (mk n) (Quot.sound FreeGroup.Red.Step.not)

/-- A shortest word does not contain two adjacent letters that are inverse to each other. -/
theorem ne_append_cancel_of_shortest {w : List (Fin (n - 1) × Bool)}
    (hmin : ∀ w' : List (Fin (n - 1) × Bool),
      mk n (FreeGroup.mk w') = mk n (FreeGroup.mk w) → w.length ≤ w'.length)
    (p s : List (Fin (n - 1) × Bool)) (j : Fin (n - 1)) (b : Bool) :
    w ≠ p ++ (j, b) :: (j, !b) :: s := by
  rintro rfl
  have h := hmin (p ++ s) (mk_mk_append_cancel p s j b).symm
  simp only [List.length_append, List.length_cons] at h
  omega

/-- A word whose letters all have the index `j` either repeats one letter, or contains two
adjacent letters that are inverse to each other. -/
theorem forall_eq_or_exists_cancel {j : Fin (n - 1)} :
    ∀ v : List (Fin (n - 1) × Bool), (∀ p ∈ v, p.1 = j) →
      (∃ d, ∀ p ∈ v, p = (j, d)) ∨
        ∃ (p s : List (Fin (n - 1) × Bool)) (b : Bool), v = p ++ (j, b) :: (j, !b) :: s
  | [], _ => Or.inl ⟨true, fun p hp => absurd hp List.not_mem_nil⟩
  | y :: v, h => by
    have hy : y = (j, y.2) := Prod.ext (h y List.mem_cons_self) rfl
    rcases forall_eq_or_exists_cancel v fun p hp => h p (List.mem_cons_of_mem _ hp) with
      ⟨d, hd⟩ | ⟨p, s, b, rfl⟩
    · rcases v with _ | ⟨z, v⟩
      · exact Or.inl ⟨y.2, fun p hp => by rw [List.mem_singleton.1 hp]; exact hy⟩
      · have hz : z = (j, d) := hd z List.mem_cons_self
        by_cases hyd : y.2 = d
        · refine Or.inl ⟨d, fun p hp => ?_⟩
          rcases List.mem_cons.1 hp with rfl | hp
          · rw [hy, hyd]
          · exact hd p hp
        · refine Or.inr ⟨[], v, y.2, ?_⟩
          have hd' : d = !y.2 := Bool.eq_not.2 fun h => hyd h.symm
          rw [List.nil_append, hz, hd', ← hy]
    · exact Or.inr ⟨y :: p, s, b, rfl⟩

/-- The braid of a word is the braid of its first letter times the braid of the rest. -/
theorem mk_mk_cons (x : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) :
    mk n (FreeGroup.mk (x :: w)) = mk n (FreeGroup.mk [x]) * mk n (FreeGroup.mk w) :=
  mk_mk_append [x] w

/-- In a group, if `t * s` conjugates `T` to `S`, then `s * T ^ a * s⁻¹ = t⁻¹ * S ^ a * t`. -/
theorem mul_pow_mul_inv_of_semiconjBy {G : Type*} [Group G] {s t T S : G}
    (h : SemiconjBy (t * s) T S) (a : ℕ) : s * T ^ a * s⁻¹ = t⁻¹ * S ^ a * t := by
  have h' : t * s * T ^ a = S ^ a * (t * s) := (h.pow_right a).eq
  calc s * T ^ a * s⁻¹ = t⁻¹ * (t * s * T ^ a) * s⁻¹ := by
        simp only [mul_assoc, inv_mul_cancel_left]
    _ = t⁻¹ * S ^ a * t := by
        rw [h']
        simp only [mul_assoc, mul_inv_cancel, mul_one]

/-- Reduction of a handle on three strands: the words `σ_0 ^ e σ_1 ^ k σ_0 ^ (-e) r` and
`σ_1 ^ (-e) σ_0 ^ k σ_1 ^ e r`, where `e` is a sign, `k` is `a` or `-a` and the letter
`(j, d)` repeated `a` times stands for `σ_j ^ k`, represent the same braid. -/
theorem mk_mk_handle_three (e d : Bool) (a : ℕ) (r : List (Fin (3 - 1) × Bool)) :
    mk 3 (FreeGroup.mk ((0, e) :: (List.replicate a (1, d) ++ (0, !e) :: r))) =
      mk 3 (FreeGroup.mk ((1, !e) :: (List.replicate a (0, d) ++ (1, e) :: r))) := by
  have hb : (σ 0 * σ 1 * σ 0 : BraidGroup 3) = σ 1 * σ 0 * σ 1 := σ_braid rfl
  -- `σ 1 * σ 0` conjugates `σ 1` to `σ 0`, and `σ 0 * σ 1` conjugates `σ 0` to `σ 1`
  have h10 : SemiconjBy (σ 1 * σ 0 : BraidGroup 3) (σ 1) (σ 0) := by
    rw [SemiconjBy, ← mul_assoc]
    exact hb.symm
  have h01 : SemiconjBy (σ 0 * σ 1 : BraidGroup 3) (σ 0) (σ 1) := by
    rw [SemiconjBy, ← mul_assoc]
    exact hb
  have key : ∀ R : BraidGroup 3,
      cond e (σ 0) (σ 0)⁻¹ * ((cond d (σ 1) (σ 1)⁻¹) ^ a * (cond (!e) (σ 0) (σ 0)⁻¹ * R)) =
        cond (!e) (σ 1) (σ 1)⁻¹ * ((cond d (σ 0) (σ 0)⁻¹) ^ a * (cond e (σ 1) (σ 1)⁻¹ * R)) := by
    intro R
    have hT : SemiconjBy (σ 1 * σ 0 : BraidGroup 3) (cond d (σ 1) (σ 1)⁻¹)
        (cond d (σ 0) (σ 0)⁻¹) := by
      cases d
      · exact SemiconjBy.inv_right h10
      · exact h10
    have hS : SemiconjBy ((σ 1)⁻¹ * (σ 0)⁻¹ : BraidGroup 3) (cond d (σ 1) (σ 1)⁻¹)
        (cond d (σ 0) (σ 0)⁻¹) := by
      have h := SemiconjBy.inv_symm_left h01
      rw [mul_inv_rev] at h
      cases d
      · exact SemiconjBy.inv_right h
      · exact h
    cases e
    · have h := mul_pow_mul_inv_of_semiconjBy hS a
      rw [inv_inv, inv_inv] at h
      simp only [cond_false, cond_true, Bool.not_false]
      rw [← mul_assoc, ← mul_assoc, h]
      simp only [mul_assoc]
    · have h := mul_pow_mul_inv_of_semiconjBy hT a
      simp only [cond_false, cond_true, Bool.not_true]
      rw [← mul_assoc, ← mul_assoc, h]
      simp only [mul_assoc]
  rw [mk_mk_eq_prod, mk_mk_eq_prod]
  simp only [List.map_cons, List.map_append, List.map_replicate, List.prod_cons,
    List.prod_append, List.prod_replicate]
  exact key _

/-- On three strands, let a word be empty, or contain `σ_0` with one sign only, or repeat one
letter `σ_1` or `σ_1⁻¹`. A letter `σ_1` or `σ_1⁻¹` put in front of it gives a word of the same
kind, unless the first letter of the word is inverse to it. -/
theorem consistent_cons_one_three {d : Bool} {u : List (Fin (3 - 1) × Bool)}
    (hred : ∀ s : List (Fin (3 - 1) × Bool), u ≠ (1, !d) :: s)
    (h : (∃ e, (0, !e) ∉ u ∧ (0, e) ∈ u) ∨ ∃ c, ∀ p ∈ u, p = (1, c)) :
    (∃ e, (0, !e) ∉ (1, d) :: u ∧ (0, e) ∈ (1, d) :: u) ∨
      ∃ c, ∀ p ∈ (1, d) :: u, p = (1, c) := by
  rcases h with ⟨e, hne, hmem⟩ | ⟨c, hc⟩
  · refine Or.inl ⟨e, fun h => ?_, List.mem_cons_of_mem _ hmem⟩
    rcases List.mem_cons.1 h with h | h
    · have h0 : (0 : Fin (3 - 1)) = 1 := congrArg Prod.fst h
      exact absurd h0 (by decide)
    · exact hne h
  · rcases u with _ | ⟨z, u⟩
    · exact Or.inr ⟨d, fun p hp => List.mem_singleton.1 hp⟩
    · have hz : z = (1, c) := hc z List.mem_cons_self
      by_cases hcd : c = d
      · subst hcd
        refine Or.inr ⟨c, fun p hp => ?_⟩
        rcases List.mem_cons.1 hp with rfl | hp
        · rfl
        · exact hc p hp
      · have hc' : c = !d := Bool.eq_not.2 hcd
        exact absurd (by rw [hz, hc']) (hred u)

/-- On three strands every shortest word can be replaced by a word of the same length for the
same braid that is empty, or contains `σ_0` with one sign only, or repeats one letter `σ_1` or
`σ_1⁻¹`. -/
theorem exists_consistent_of_shortest_three :
    ∀ (k : ℕ) (w : List (Fin (3 - 1) × Bool)), w.length = k →
      (∀ w' : List (Fin (3 - 1) × Bool),
        mk 3 (FreeGroup.mk w') = mk 3 (FreeGroup.mk w) → k ≤ w'.length) →
      ∃ u : List (Fin (3 - 1) × Bool), mk 3 (FreeGroup.mk u) = mk 3 (FreeGroup.mk w) ∧
        u.length = k ∧ ((∃ e, (0, !e) ∉ u ∧ (0, e) ∈ u) ∨ ∃ c, ∀ p ∈ u, p = (1, c)) := by
  intro k
  induction k with
  | zero =>
    intro w hlen _
    rw [List.length_eq_zero_iff.1 hlen]
    exact ⟨[], rfl, rfl, Or.inr ⟨true, fun p hp => absurd hp List.not_mem_nil⟩⟩
  | succ k ih =>
    intro w hlen hmin
    obtain ⟨x, w, rfl⟩ : ∃ x w₁, w = x :: w₁ := List.exists_cons_of_length_eq_add_one hlen
    have hlen₁ : w.length = k := by simpa using hlen
    -- the rest of the word is a shortest word, and has a consistent word `u` of its length
    have hmin₁ : ∀ w' : List (Fin (3 - 1) × Bool),
        mk 3 (FreeGroup.mk w') = mk 3 (FreeGroup.mk w) → k ≤ w'.length := by
      intro w' hw'
      have h := hmin (x :: w') (by rw [mk_mk_cons, hw', ← mk_mk_cons])
      simpa using h
    obtain ⟨u, hu, hulen, hcons⟩ := ih w hlen₁ hmin₁
    have hxu : mk 3 (FreeGroup.mk (x :: u)) = mk 3 (FreeGroup.mk (x :: w)) := by
      rw [mk_mk_cons, hu, ← mk_mk_cons]
    have hxulen : (x :: u).length = k + 1 := by rw [List.length_cons, hulen]
    have hred := ne_append_cancel_of_shortest (w := x :: u) fun w' hw' => by
      rw [hxulen]
      exact hmin w' (hw'.trans hxu)
    obtain ⟨j, e⟩ := x
    have hj : ∀ i : Fin (3 - 1), i = 0 ∨ i = 1 := by decide
    obtain rfl | rfl := hj j
    · -- the first letter is `σ_0` or its inverse
      rcases hcons with ⟨e', hne, hmem⟩ | ⟨c, hc⟩
      · by_cases he : e' = e
        · subst he
          refine ⟨(0, e') :: u, hxu, hxulen, Or.inl ⟨e', fun h => ?_, List.mem_cons_self⟩⟩
          rcases List.mem_cons.1 h with h | h
          · have h1 : (!e') = e' := congrArg Prod.snd h
            exact absurd h1 (by cases e' <;> decide)
          · exact hne h
        · -- `u` contains the inverse of the first letter: there is a handle
          have he' : e' = !e := Bool.eq_not.2 he
          subst he'
          rw [Bool.not_not] at hne
          obtain ⟨v, r, rfl, hv⟩ := List.eq_append_cons_of_mem hmem
          have hv1 : ∀ p ∈ v, p.1 = 1 := by
            intro p hp
            by_contra hp1
            have hp0 : p.1 = 0 := by
              have h2 : ∀ i : Fin (3 - 1), i ≠ 1 → i = 0 := by decide
              exact h2 _ hp1
            have hpe : p = (0, e) ∨ p = (0, !e) := by
              obtain ⟨i, b⟩ := p
              simp only at hp0
              subst hp0
              by_cases hb : b = e
              · exact Or.inl (by rw [hb])
              · exact Or.inr (by rw [Bool.eq_not.2 hb])
            rcases hpe with rfl | rfl
            · exact hne (List.mem_append_left _ hp)
            · exact hv hp
          rcases forall_eq_or_exists_cancel v hv1 with ⟨c, hc⟩ | ⟨p, s, b, rfl⟩
          · have hvrep : v = List.replicate v.length (1, c) :=
              List.eq_replicate_iff.2 ⟨rfl, hc⟩
            rcases Nat.eq_zero_or_pos v.length with h0 | hpos
            · rw [List.length_eq_zero_iff.1 h0] at hred
              exact absurd rfl (hred [] r 0 e)
            · have hid := mk_mk_handle_three e c v.length r
              rw [← hvrep] at hid
              by_cases hce : c = e
              · -- the reduced handle begins with a letter of index `1`: induction on the rest
                subst hce
                have hmin₂ : ∀ w' : List (Fin (3 - 1) × Bool),
                    mk 3 (FreeGroup.mk w') =
                      mk 3 (FreeGroup.mk (List.replicate v.length (0, c) ++ (1, c) :: r)) →
                    k ≤ w'.length := by
                  intro w' hw'
                  have h := hmin ((1, !c) :: w') (by
                    rw [mk_mk_cons, hw', ← mk_mk_cons, ← hid, hxu])
                  simpa using h
                have hlen₂ : (List.replicate v.length (0, c) ++ (1, c) :: r).length = k := by
                  rw [← hulen]
                  simp
                obtain ⟨u₂, hu₂, hu₂len, hcons₂⟩ := ih _ hlen₂ hmin₂
                have hyu : mk 3 (FreeGroup.mk ((1, !c) :: u₂)) =
                    mk 3 (FreeGroup.mk ((0, c) :: w)) := by
                  rw [mk_mk_cons, hu₂, ← mk_mk_cons, ← hid, hxu]
                have hyulen : ((1, !c) :: u₂).length = k + 1 := by
                  rw [List.length_cons, hu₂len]
                have hred₂ := ne_append_cancel_of_shortest (w := (1, !c) :: u₂) fun w' hw' => by
                  rw [hyulen]
                  exact hmin w' (hw'.trans hyu)
                refine ⟨(1, !c) :: u₂, hyu, hyulen,
                  consistent_cons_one_three (fun s hs => ?_) hcons₂⟩
                exact hred₂ [] s 1 (!c) (by rw [hs]; rfl)
              · -- the reduced handle has the sign of the other letters of index `0`
                have hce' : c = !e := Bool.eq_not.2 hce
                subst hce'
                refine ⟨(1, !e) :: (List.replicate v.length (0, !e) ++ (1, e) :: r),
                  by rw [← hid, hxu], ?_, Or.inl ⟨!e, ?_, ?_⟩⟩
                · rw [← hxulen]
                  simp
                · rw [Bool.not_not]
                  intro h
                  simp only [List.mem_cons, List.mem_append, List.mem_replicate, Prod.mk.injEq]
                    at h
                  rcases h with h | h | h | h
                  · exact absurd h.1 (by decide)
                  · exact absurd h.2.2 (by cases e <;> decide)
                  · exact absurd h.1 (by decide)
                  · exact hne (List.mem_append_right _ (List.mem_cons_of_mem _ h))
                · exact List.mem_cons_of_mem _
                    (List.mem_append_left _ (List.mem_replicate.2 ⟨hpos.ne', rfl⟩))
          · -- the letters between the two ends of the handle do not cancel
            exact absurd (by simp only [List.cons_append, List.append_assoc])
              (hred ((0, e) :: p) (s ++ (0, !e) :: r) 1 b)
      · refine ⟨(0, e) :: u, hxu, hxulen, Or.inl ⟨e, fun h => ?_, List.mem_cons_self⟩⟩
        rcases List.mem_cons.1 h with h | h
        · have h1 : (!e) = e := congrArg Prod.snd h
          exact absurd h1 (by cases e <;> decide)
        · have h0 : (0 : Fin (3 - 1)) = 1 := congrArg Prod.fst (hc _ h)
          exact absurd h0 (by decide)
    · -- the first letter is `σ_1` or its inverse
      refine ⟨(1, e) :: u, hxu, hxulen, consistent_cons_one_three (fun s hs => ?_) hcons⟩
      exact hred [] s 1 e (by rw [hs]; rfl)

/-- A letter occurs in the formal inverse of a word exactly when its inverse occurs in the
word. -/
theorem mem_invRev_iff {j : Fin (n - 1)} {b : Bool} {w : List (Fin (n - 1) × Bool)} :
    (j, b) ∈ FreeGroup.invRev w ↔ (j, !b) ∈ w := by
  rw [FreeGroup.invRev, List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨⟨i, c⟩, hp, h⟩
    rw [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rwa [Bool.not_not]
  · intro h
    exact ⟨(j, !b), h, by rw [Bool.not_not]⟩

/-- A word that repeats one letter `σ_j` or `σ_j⁻¹` is empty, or `σ_j`-positive, or the formal
inverse of a `σ_j`-positive word. -/
theorem consistent_of_forall_eq {j : Fin (n - 1)} {c : Bool} {w : List (Fin (n - 1) × Bool)}
    (h : ∀ p ∈ w, p = (j, c)) :
    w = [] ∨ ((j, true) ∈ w ∧ (j, false) ∉ w ∧ ∀ p ∈ w, j ≤ p.1) ∨
      ((j, true) ∈ FreeGroup.invRev w ∧ (j, false) ∉ FreeGroup.invRev w ∧
        ∀ p ∈ FreeGroup.invRev w, j ≤ p.1) := by
  rcases w with _ | ⟨z, w⟩
  · exact Or.inl rfl
  · have hz : (j, c) ∈ z :: w := by
      rw [← h z List.mem_cons_self]
      exact List.mem_cons_self
    cases c
    · refine Or.inr (Or.inr ⟨mem_invRev_iff.2 hz, fun h' => ?_, fun p hp => ?_⟩)
      · have h1 : (true : Bool) = false := congrArg Prod.snd (h _ (mem_invRev_iff.1 h'))
        exact absurd h1 (by decide)
      · have hp' : (p.1, p.2) ∈ FreeGroup.invRev (z :: w) := hp
        have h1 : p.1 = j := congrArg Prod.fst (h _ (mem_invRev_iff.1 hp'))
        exact h1.ge
    · refine Or.inr (Or.inl ⟨hz, fun h' => ?_, fun p hp => ?_⟩)
      · have h1 : (false : Bool) = true := congrArg Prod.snd (h _ h')
        exact absurd h1 (by decide)
      · have h1 : p.1 = j := congrArg Prod.fst (h p hp)
        exact h1.ge

/-- **Shortest consistent words on two strands.** Every braid on two strands has a word that is
shortest among its words and is empty, or `σ_0`-positive, or the formal inverse of a
`σ_0`-positive word. -/
theorem exists_shortest_consistent_word_two (β : BraidGroup 2) :
    ∃ w : List (Fin (2 - 1) × Bool), mk 2 (FreeGroup.mk w) = β ∧
      (∀ w' : List (Fin (2 - 1) × Bool), mk 2 (FreeGroup.mk w') = β → w.length ≤ w'.length) ∧
      (w = [] ∨ (∃ i, (i, true) ∈ w ∧ (i, false) ∉ w ∧ ∀ p ∈ w, i ≤ p.1) ∨
        ∃ i, (i, true) ∈ FreeGroup.invRev w ∧ (i, false) ∉ FreeGroup.invRev w ∧
          ∀ p ∈ FreeGroup.invRev w, i ≤ p.1) := by
  obtain ⟨w, hw, hmin⟩ := exists_shortest_word β
  refine ⟨w, hw, hmin, ?_⟩
  have h0 : ∀ i : Fin (2 - 1), i = 0 := by decide
  rcases forall_eq_or_exists_cancel (j := 0) w fun p _ => h0 p.1 with ⟨c, hc⟩ | ⟨p, s, b, rfl⟩
  · rcases consistent_of_forall_eq hc with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨0, h⟩)
    · exact Or.inr (Or.inr ⟨0, h⟩)
  · exact absurd rfl (ne_append_cancel_of_shortest (fun w' hw' => hmin w' (hw'.trans hw)) p s 0 b)

/-- **Shortest consistent words on three strands.** Every braid on three strands has a word that
is shortest among its words and is empty, or `σ_i`-positive for some `i`, or the formal inverse
of a `σ_i`-positive word. -/
theorem exists_shortest_consistent_word_three (β : BraidGroup 3) :
    ∃ w : List (Fin (3 - 1) × Bool), mk 3 (FreeGroup.mk w) = β ∧
      (∀ w' : List (Fin (3 - 1) × Bool), mk 3 (FreeGroup.mk w') = β → w.length ≤ w'.length) ∧
      (w = [] ∨ (∃ i, (i, true) ∈ w ∧ (i, false) ∉ w ∧ ∀ p ∈ w, i ≤ p.1) ∨
        ∃ i, (i, true) ∈ FreeGroup.invRev w ∧ (i, false) ∉ FreeGroup.invRev w ∧
          ∀ p ∈ FreeGroup.invRev w, i ≤ p.1) := by
  obtain ⟨w₀, hw₀, hmin₀⟩ := exists_shortest_word β
  obtain ⟨w, hw, hlen, hcons⟩ := exists_consistent_of_shortest_three w₀.length w₀ rfl
    fun w' hw' => hmin₀ w' (hw'.trans hw₀)
  refine ⟨w, hw.trans hw₀, fun w' hw' => hlen ▸ hmin₀ w' hw', ?_⟩
  rcases hcons with ⟨e, hne, hmem⟩ | ⟨c, hc⟩
  · cases e
    · exact Or.inr (Or.inr ⟨0, mem_invRev_iff.2 hmem, fun h => hne (mem_invRev_iff.1 h),
        fun p _ => Fin.zero_le _⟩)
    · exact Or.inr (Or.inl ⟨0, hmem, hne, fun p _ => Fin.zero_le _⟩)
  · rcases consistent_of_forall_eq hc with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨1, h⟩)
    · exact Or.inr (Or.inr ⟨1, h⟩)

end BraidGroup

end Braid
