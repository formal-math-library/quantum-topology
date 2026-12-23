/-
Counted polygons with two labels against the idempotents.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Polygons

/-!
# Two labels

A counted polygon with the corners `{j, j + 1}` at the extra point has a point of its generators
on the loop through the end `j`.  Otherwise the jumps along that loop would be a cycle in a disc,
hence its whole boundary, and the boundary could not turn.  So the structure matrix of a code has
no coefficient at `ρ₁₂` or `ρ₂₃`.

## Main statements

* `BorderedFloer.CodeGluing.false_of_two_labels`: no polygon has two labels and avoids the loop.
* `BorderedFloer.CodeGluing.block_02_eq_zero`, `BorderedFloer.CodeGluing.block_13_eq_zero`.
-/

namespace BorderedFloer.CodeGluing

open Finset Function HeegaardFloer CurveClassification CurveTwist

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P S : Finset (Fin m × ZMod 4)}
  {x y : Finset (Fin m)}

/-- The loop through an end at the extra point. -/
def endLoop (k : ZMod 4) : Fin 2 :=
  if k = 0 ∨ k = 2 then 0 else 1

/-- The ends on a loop, spelt out. -/
theorem mem_loopEnds {s : Fin 2} {d : Fin m × ZMod 4} :
    d ∈ loopEnds p₀ low s ↔ IsAlphaEnd p₀ d ∧ alphaLabel p₀ low d = Sum.inr s :=
  Finset.mem_filter.trans ⟨And.right, fun h => ⟨Finset.mem_univ d, h⟩⟩

/-- **No counted polygon has two labels and no point on the loop between them.** -/
theorem false_of_two_labels (h : IsLoopCode p₀ edge low P) (hS : IsFaceUnion edge P S)
    (hc : IsCountedPolygon p₀ edge S x y) {j : ZMod 4} (hJ : pointLabels p₀ S = {j, j + 1})
    (hoff : ∀ p ∈ x ∪ y, low p ≠ Sum.inr (endLoop j)) : False := by
  obtain ⟨hloc, hdisc, ht⟩ := (isCountedPolygon_iff h hS).1 hc
  have hmemJ : ∀ k, (p₀, k) ∈ S ↔ k = j ∨ k = j + 1 := fun k => by
    simpa [pointLabels] using Finset.ext_iff.1 hJ k
  rw [if_neg (by rw [hJ]; simp)] at ht
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (by omega : 0 < (turns p₀ S).card)
  obtain ⟨-, hp₀, hp1⟩ := Finset.mem_filter.1 hp
  let z : Fin m × ZMod 4 → ZMod 2 := fun d =>
    if d ∈ loopEnds p₀ low (endLoop j) ∧ jump S d ≠ 0 then 1 else 0
  have hzout : ∀ q, q ≠ p₀ → ∀ k : ZMod 4, k = 1 ∨ k = 3 → z (q, k) = 0 := fun q hq k hk =>
    if_neg fun hc => by
      have := (Finset.mem_filter.1 hc.1).2.1
      simp only [IsAlphaEnd, hq, false_or] at this
      rcases hk with rfl | rfl <;> revert this <;> decide
  have hjumpzero : ∀ d, jump S d = 0 ↔ (d ∈ S ↔ (d.1, d.2 - 1) ∈ S) := fun d => by
    unfold jump
    split_ifs <;> simp_all
  have hsymm : ∀ d, z (edge d) = z d := fun d => if_congr (and_congr
    ⟨fun hd => by
      have := edge_mem_loopEnds h hd
      rwa [h.edge_edge] at this, edge_mem_loopEnds h⟩
    (by rw [jump_edge h.edge_edge hS.1, neg_ne_zero])) rfl rfl
  have hzero : ∀ d, d ∉ ends S → z d = 0 := fun d hd => if_neg fun hz => hz.2 <| by
    simp only [ends, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hd
    exact (hjumpzero d).2 (iff_of_false hd.1 hd.2)
  have hcycle : ∀ q, ∑ k, z (q, k) = 0 := fun q => by
    by_cases hq : q = p₀
    · subst hq
      have key : ∀ j : ZMod 4, ∑ k : ZMod 4,
          (if endLoop k = endLoop j ∧
            ¬((k = j ∨ k = j + 1) ↔ (k - 1 = j ∨ k - 1 = j + 1)) then (1 : ZMod 2) else 0) = 0 := by
        decide
      refine Eq.trans (Finset.sum_congr rfl fun k _ => if_congr (and_congr ?_ ?_) rfl rfl) (key j)
      · simp [mem_loopEnds, IsAlphaEnd, alphaLabel, endLoop]
      · rw [ne_eq, hjumpzero]
        simp [hmemJ]
    · have hsum : ∀ F : ZMod 4 → ZMod 2, ∑ k, F k = F 0 + F 1 + F 2 + F 3 :=
        fun F => Fin.sum_univ_four F
      have he : z (q, 0) = z (q, 2) := by
        by_cases hl : low q = Sum.inr (endLoop j)
        · have hd := hloc.domain q hq
          have hqx : q ∉ x := fun hm => hoff q (Finset.mem_union_left _ hm) hl
          have hqy : q ∉ y := fun hm => hoff q (Finset.mem_union_right _ hm) hl
          simp only [hqx, hqy, if_false, sub_zero] at hd
          refine if_congr (and_congr ?_ ?_) rfl rfl
          · simp [mem_loopEnds, IsAlphaEnd, alphaLabel, hq, hl]
          · exact ⟨fun hne h2 => hne (by rw [h2] at hd; linarith),
              fun hne h0 => hne (by rw [h0] at hd; linarith)⟩
        · simp [z, mem_loopEnds, IsAlphaEnd, alphaLabel, hq, hl]
      rw [hsum, he, hzout q hq 1 (Or.inl rfl), hzout q hq 3 (Or.inr rfl), add_zero, add_zero,
        CharTwo.add_self_eq_zero]
  have hjm : ¬((p₀, j) ∈ S ↔ (p₀, j - 1) ∈ S) := fun hiff => by
    have key : ∀ j : ZMod 4, ¬(j - 1 = j ∨ j - 1 = j + 1) := by decide
    exact key j ((hmemJ _).1 (hiff.1 ((hmemJ j).2 (Or.inl rfl))))
  obtain ⟨T, hT, hT0, hTz⟩ := exists_faces_of_cycle h.edge_edge h.edge_ne hS.1 hdisc ⟨(p₀, j), hjm⟩
    hsymm hzero hcycle
  obtain ⟨-, -, d₀, hd₀, hgrow⟩ := hdisc
  have hinner : ∀ d, d ∈ S → (d.1, d.2 - 1) ∈ S → T d = T (d.1, d.2 - 1) := fun d ha hb =>
    CharTwo.add_eq_zero.1 ((hTz d).symm.trans
      (if_neg fun hz => hz.2 ((hjumpzero d).2 (iff_of_true ha hb))))
  have hconst : ∀ a ∈ S, T a = T d₀ := by
    refine (iterate_grow_eq_iff_forall hd₀).1 hgrow (fun a => T a = T d₀) rfl
      fun a ha b hb hab h0 => ?_
    rcases hab with e | e | e
    · subst e
      rw [← h0, hinner _ ha (by simpa using hb), add_sub_cancel_right]
    · subst e
      rw [← h0, ← hinner b hb ha]
    · rw [← h0, ← e, hT]
  have hj1 : T (p₀, j) = 1 := by
    have hz : z (p₀, j) = 1 := if_pos ⟨by simp [mem_loopEnds, IsAlphaEnd, alphaLabel, endLoop],
      fun h0 => hjm ((hjumpzero _).1 h0)⟩
    rwa [hTz, hT0 (p₀, j - 1) fun hm => hjm (iff_of_true ((hmemJ j).2 (Or.inl rfl)) hm),
      add_zero] at hz
  have hone : ∀ a ∈ S, T a = 1 := fun a ha =>
    (hconst a ha).trans ((hconst _ ((hmemJ j).2 (Or.inl rfl))).symm.trans hj1)
  -- a turn has a boundary end on an upper circle
  obtain ⟨k, hk⟩ := Finset.card_eq_one.1 hp1
  have hmemk : ∀ i, (p, i) ∈ S ↔ i = k := fun i => by
    simpa using Finset.ext_iff.1 hk i
  have hvert : ∀ k : ZMod 4, ∃ i : ZMod 4, (i = 1 ∨ i = 3) ∧ (i = k ↔ ¬(i - 1 = k)) := by decide
  obtain ⟨i, hi, hik⟩ := hvert k
  have hsum := hTz (p, i)
  rw [hzout p hp₀ i hi] at hsum
  by_cases hii : i = k
  · rw [hone _ ((hmemk i).2 hii), hT0 (p, i - 1) fun hm => (hik.1 hii) ((hmemk _).1 hm)] at hsum
    exact zero_ne_one (hsum.trans (add_zero 1))
  · rw [hT0 (p, i) fun hm => hii ((hmemk i).1 hm),
      hone _ ((hmemk (i - 1)).2 (not_not.1 fun hn => hii (hik.2 hn)))] at hsum
    exact zero_ne_one (hsum.trans (zero_add 1))

/-- The labels `{j, j + 1}` count nothing between generators off the loop through the end `j`. -/
theorem labelCount_two_labels (h : IsLoopCode p₀ edge low P)
    (hx : IsBorderedGenerator p₀ low up x) (hy : IsBorderedGenerator p₀ low up y) {j : ZMod 4}
    {i : ZMod 2} (hi : ∀ s : Fin 2, s = endLoop j → ((s = 0) ↔ i ≠ 0))
    (hxi : generatorIdem low x = i) (hyi : generatorIdem low y = i) :
    labelCount p₀ edge P {j, j + 1} x y = 0 := by
  rw [labelCount, Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun S _ hS => ?_),
    Nat.cast_zero]
  refine false_of_two_labels h hS.1 hS.2.1 hS.2.2 fun p hp hl => ?_
  have hocc : ∀ z, IsBorderedGenerator p₀ low up z → generatorIdem low z = i → p ∈ z → False := by
    intro z hz hzi hpz
    obtain ⟨q, hq⟩ := Finset.card_eq_one.1 hz.2.2.2
    have hone : ∀ r, r ∈ z → (∃ s, low r = Sum.inr s) → r = q := fun r a b =>
      Finset.mem_singleton.1 (hq ▸ Finset.mem_filter.2 ⟨a, b⟩)
    have hex : (∃ r ∈ z, low r = Sum.inr 0) ↔ endLoop j = 0 := by
      refine ⟨fun ⟨r, hr, h0⟩ => ?_, fun h0 => ⟨p, hpz, h0 ▸ hl⟩⟩
      rw [hone r hr ⟨0, h0⟩, ← hone p hpz ⟨_, hl⟩] at h0
      exact Sum.inr_injective (hl.symm.trans h0)
    rw [← hzi, generatorIdem] at hi
    have := hi _ rfl
    simp only [hex] at this
    by_cases h0 : endLoop j = 0 <;> simp [h0] at this
  rcases Finset.mem_union.1 hp with hp | hp
  exacts [hocc x hx hxi hp, hocc y hy hyi hp]

/-- **There is no coefficient at `ρ₁₂`.** -/
theorem block_02_eq_zero (h : IsLoopCode p₀ edge low P) :
    block (typeDMatrix p₀ edge low up P) 0 2 = 0 := by
  ext x y
  rw [block_typeDMatrix h.edge_edge h.faceNext_mem, Matrix.zero_apply]
  split_ifs with hi
  · refine Finset.sum_eq_zero fun J _ => ?_
    have key : ∀ J : Finset (ZMod 4),
        (TorusAlgebra.ρ J).1 0 2 = if J = {1, 1 + 1} then 1 else 0 := by decide +kernel
    rw [key]
    split_ifs with hJ
    · subst hJ
      rw [labelCount_two_labels h x.2 y.2 (i := 0) (by decide) hi.1.symm hi.2.symm, mul_zero]
    · rw [zero_mul]
  · rfl

/-- **There is no coefficient at `ρ₂₃`.** -/
theorem block_13_eq_zero (h : IsLoopCode p₀ edge low P) :
    block (typeDMatrix p₀ edge low up P) 1 3 = 0 := by
  ext x y
  rw [block_typeDMatrix h.edge_edge h.faceNext_mem, Matrix.zero_apply]
  split_ifs with hi
  · refine Finset.sum_eq_zero fun J _ => ?_
    have key : ∀ J : Finset (ZMod 4),
        (TorusAlgebra.ρ J).1 1 3 = if J = {2, 2 + 1} then 1 else 0 := by decide +kernel
    rw [key]
    split_ifs with hJ
    · subst hJ
      rw [labelCount_two_labels h x.2 y.2 (i := 1) (by decide) hi.1.symm hi.2.symm, mul_zero]
    · rw [zero_mul]
  · rfl

end BorderedFloer.CodeGluing
