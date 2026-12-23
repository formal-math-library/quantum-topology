/-
The common points of the generators of a counted polygon.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Polygons

/-!
# Common points

A counted polygon has no corner at a crossing in both of its generators.  Otherwise the crossing
is on the boundary, one of the two curves there runs along the boundary, and its jumps are a cycle:
the generators have no other point on this curve.  In a disc such a cycle is the whole boundary,
which could not turn.

## Main results

* `BorderedFloer.RigidPolygons.of_jump_ne_zero`: the jumps along one curve are all jumps or none.
* `BorderedFloer.RigidPolygons.cornerCount_eq_zero`: there is no corner at a common point.
-/

open HeegaardFloer BorderedFloer.CodeGluing

namespace BorderedFloer.RigidPolygons

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P S : Finset (Fin m × ZMod 4)}
  {x y : Finset (Fin m)}

/-- **In a disc, the jumps along a closed curve are all jumps or none.**  The ends `A` of the
curve are exchanged by the arcs, and its jumps cancel at each crossing other than the extra
point. -/
theorem of_jump_ne_zero (h : IsLoopCode p₀ edge low P) (hS : IsFaceUnion edge P S)
    (hdisc : IsEmbeddedDisc edge S) {A : Fin m × ZMod 4 → Prop} [DecidablePred A]
    (hA : ∀ d, A (edge d) ↔ A d)
    (hsum : ∀ q, q ≠ p₀ → (∑ k, if A (q, k) then jump S (q, k) else 0) = 0)
    {c d : Fin m × ZMod 4} (hc : A c) (hcj : jump S c ≠ 0) (hd : jump S d ≠ 0) : A d := by
  let z : Fin m × ZMod 4 → ZMod 2 := fun d => ((if A d then jump S d else 0 : ℤ) : ZMod 2)
  have hcast : ∀ d, (jump S d : ZMod 2) =
      (if d ∈ S then 1 else 0) + if (d.1, d.2 - 1) ∈ S then 1 else 0 := fun d => by
    unfold jump
    split_ifs <;> decide
  have hodd : ∀ d, jump S d ≠ 0 → (jump S d : ZMod 2) = 1 := fun d => by
    unfold jump
    split_ifs <;> decide
  have hsymm : ∀ d, z (edge d) = z d := fun d => by
    simp only [z, hA, jump_edge h.edge_edge hS.1]
    split_ifs
    · rw [Int.cast_neg, ZMod.neg_eq_self_mod_two]
    · rfl
  have hcycle : ∀ q, q ≠ p₀ → ∑ k, z (q, k) = 0 := fun q hq => by
    rw [← Int.cast_sum, hsum q hq, Int.cast_zero]
  have htotal : ∑ d, z d = 0 := Finset.sum_involution (fun d _ => edge d)
    (fun d _ => by rw [hsymm]; exact CharTwo.add_self_eq_zero _) (fun d _ _ => h.edge_ne d)
    (fun d _ => Finset.mem_univ _) fun d _ => h.edge_edge d
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem p₀ (Finset.mem_univ _)
    fun q _ hq => hcycle q hq] at htotal
  obtain ⟨T, hT, hT0, hTz⟩ := exists_faces_of_cycle h.edge_edge h.edge_ne hS.1 hdisc
    ⟨c, fun hiff => hcj (by simp [jump, hiff])⟩ hsymm
    (fun d hd => by
      simp only [ends, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hd
      simp [z, jump, hd.1, hd.2])
    (fun q => by
      by_cases hq : q = p₀
      exacts [hq ▸ htotal, hcycle q hq])
  have hinner : ∀ d, d ∈ S → (d.1, d.2 - 1) ∈ S → T d = T (d.1, d.2 - 1) := fun d ha hb =>
    CharTwo.add_eq_zero.1 ((hTz d).symm.trans (by simp [z, jump, ha, hb]))
  obtain ⟨a, ha, haT⟩ : ∃ a ∈ S, T a = 1 := by
    have hz : T c + T (c.1, c.2 - 1) = 1 := by
      rw [← hTz, ← hodd c hcj]
      simp [z, hc]
    by_contra hno
    push Not at hno
    have bit : ∀ i : ZMod 2, i ≠ 1 → i = 0 := by decide
    have hzero : ∀ a, T a = 0 := fun a => by
      by_cases ha : a ∈ S
      exacts [bit _ (hno a ha), hT0 a ha]
    simp [hzero] at hz
  have hone : ∀ b ∈ S, T b = 1 := ((isEmbeddedDisc_iff h.edge_edge hS.1).1 hdisc).2.2.2
    (fun b => T b = 1) (fun b hb e he hbe h1 => by
      rcases hbe with rfl | rfl | rfl
      · rw [← h1, hinner _ hb (by simpa using he), add_sub_cancel_right]
      · rw [← h1, ← hinner e he hb]
      · rw [hT, h1]) a ha haT
  by_contra hdA
  have hT1 : ∀ b, (if b ∈ S then (1 : ZMod 2) else 0) = T b := fun b => by
    split_ifs with hb
    exacts [(hone b hb).symm, (hT0 b hb).symm]
  have := hcast d
  rw [hodd d hd, hT1, hT1, ← hTz] at this
  simp [z, hdA] at this

/-- Two points of a generator lie on different lower curves, the two loops counting as one. -/
theorem eq_of_low_eq (hx : IsBorderedGenerator p₀ low up x) {p q : Fin m} (hp : p ∈ x)
    (hq : q ∈ x) (h : low q = low p) : q = p := by
  rcases hl : low p with i | s
  · exact Finset.card_le_one.1 (hx.2.2.1 i).le q (Finset.mem_filter.2 ⟨hq, h.trans hl⟩) p
      (Finset.mem_filter.2 ⟨hp, hl⟩)
  · exact Finset.card_le_one.1 hx.2.2.2.le q (Finset.mem_filter.2 ⟨hq, s, h.trans hl⟩) p
      (Finset.mem_filter.2 ⟨hp, s, hl⟩)

/-- They lie on different upper circles. -/
theorem eq_of_up_eq (hx : IsBorderedGenerator p₀ low up x) {p q : Fin m} (hp : p ∈ x)
    (hq : q ∈ x) (h : up q = up p) : q = p :=
  Finset.card_le_one.1 (hx.2.1 (up p)).le q (Finset.mem_filter.2 ⟨hq, h⟩) p
    (Finset.mem_filter.2 ⟨hp, rfl⟩)

/-- **A counted polygon has no corner at a common point of its generators.** -/
theorem cornerCount_eq_zero (h : IsLoopCode p₀ edge low P)
    (hup : ∀ d, ¬IsAlphaEnd p₀ d → up (edge d).1 = up d.1)
    (hx : IsBorderedGenerator p₀ low up x) (hy : IsBorderedGenerator p₀ low up y)
    (hS : IsFaceUnion edge P S) (hc : IsCountedPolygon p₀ edge S x y) {p : Fin m}
    (hpx : p ∈ x) (hpy : p ∈ y) : cornerCount S p = 0 := by
  obtain ⟨hloc, hdisc, ht⟩ := (isCountedPolygon_iff h hS).1 hc
  obtain ⟨q, hq⟩ := Finset.card_pos.1 (by split_ifs at ht <;> omega : 0 < (turns p₀ S).card)
  obtain ⟨-, hq₀, hq1⟩ := Finset.mem_filter.1 hq
  by_contra hp0
  have hp₀ : p ≠ p₀ := fun e => hx.1 (e ▸ hpx)
  have hj : ∀ d, jump S d = 0 ↔ (d ∈ S ↔ (d.1, d.2 - 1) ∈ S) := fun d => by
    unfold jump
    split_ifs <;> simp_all
  -- at a turn both curves jump
  have hturn : ∀ T : Finset (ZMod 4), T.card = 1 →
      (∃ a : ZMod 4, (a = 0 ∨ a = 2) ∧ ¬(a ∈ T ↔ a - 1 ∈ T)) ∧
        ∃ b : ZMod 4, ¬(b = 0 ∨ b = 2) ∧ ¬(b ∈ T ↔ b - 1 ∈ T) := by decide
  obtain ⟨⟨a, ha, haT⟩, b, hb, hbT⟩ := hturn _ hq1
  -- at the common point one curve does
  have hside : ∀ T : Finset (ZMod 4), T.card ≠ 0 → T.card ≠ 4 → ∃ j, ¬(j ∈ T ↔ j - 1 ∈ T) := by
    decide
  obtain ⟨j, hjT⟩ := hside _ hp0 (hloc.empty p (Finset.mem_union_left _ hpx))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at haT hbT hjT
  rw [← hj (q, _)] at haT hbT
  rw [← hj (p, _)] at hjT
  have hsum : ∀ F : ZMod 4 → ℤ, ∑ k, F k = F 0 + F 1 + F 2 + F 3 := fun F => Fin.sum_univ_four F
  have hend : ∀ d, IsAlphaEnd p₀ (edge d) ↔ IsAlphaEnd p₀ d := fun d =>
    ⟨fun hd => h.edge_edge d ▸ h.isAlphaEnd_edge _ hd, h.isAlphaEnd_edge d⟩
  have hzero : ∀ r, r ≠ p₀ → (r ∈ x → r = p) → (r ∈ y → r = p) →
      jump S (r, 0) + jump S (r, 2) = 0 := fun r hr hrx hry => by
    rw [hloc.domain r hr, if_congr (⟨fun hm => hrx hm ▸ hpy, fun hm => hry hm ▸ hpx⟩ :
      r ∈ x ↔ r ∈ y) rfl rfl, sub_self]
  have h12 : ¬((1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 2) := by decide
  have h32 : ¬((3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 2) := by decide
  by_cases hα : j = 0 ∨ j = 2
  · refine absurd (of_jump_ne_zero h hS hdisc
      (A := fun d => IsAlphaEnd p₀ d ∧ alphaLabel p₀ low d = low p) (fun d => ?_) (fun r hr => ?_)
      (c := (p, j)) (by simp [IsAlphaEnd, alphaLabel, hp₀, hα]) hjT hbT).1
      (by simpa [IsAlphaEnd, hq₀] using hb)
    · rw [hend]
      exact and_congr_right fun hd => by rw [h.alphaLabel_edge d hd]
    · by_cases hl : low r = low p
      · simpa [hsum, IsAlphaEnd, alphaLabel, hr, hl, h12, h32] using
          hzero r hr (fun hm => eq_of_low_eq hx hpx hm hl) fun hm => eq_of_low_eq hy hpy hm hl
      · simp [alphaLabel, hr, hl]
  · refine (of_jump_ne_zero h hS hdisc
      (A := fun d => ¬IsAlphaEnd p₀ d ∧ up d.1 = up p) (fun d => ?_) (fun r hr => ?_)
      (c := (p, j)) (by simpa [IsAlphaEnd, hp₀] using hα) hjT haT).1 (Or.inr ha)
    · rw [hend]
      exact and_congr_right fun hd => by rw [hup d hd]
    · by_cases hl : up r = up p
      · have := hzero r hr (fun hm => eq_of_up_eq hx hpx hm hl)
          fun hm => eq_of_up_eq hy hpy hm hl
        have e : (0 : ZMod 4) - 1 = 3 ∧ (2 : ZMod 4) - 1 = 1 ∧ (1 : ZMod 4) - 1 = 0 ∧
          (3 : ZMod 4) - 1 = 2 := by decide
        simp only [jump, e] at this
        simp only [hsum, IsAlphaEnd, hr, hl, h12, h32, jump, e, false_or, true_or, or_true,
          not_true, not_false_eq_true, and_self, if_true, if_false, false_and]
        linarith
      · simp [hl]

end BorderedFloer.RigidPolygons
