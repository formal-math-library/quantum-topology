/-
The loops of a bordered code in the boundary of a union of its faces.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Cycles

/-!
# The loops in the boundary of a union of faces

The jumps of a union of faces across the ends of one loop add up to zero.  So a domain changes the
idempotent as its corners at the extra point say.  No disc has two neighbouring corners at the
extra point and turns nowhere else: its boundary along the α-curves would be a cycle, hence the
whole boundary, and the other loop, which enters the disc at the extra point, could not leave it.

## Main definitions

* `BorderedFloer.CodeGluing.jump`: the jump of a set of corners across an end.

## Main statements

* `BorderedFloer.CodeGluing.idem_change`: the change of the idempotent along a domain.
* `BorderedFloer.CodeGluing.false_of_loop_disc`: no disc is bounded by one loop in this way.
-/

namespace BorderedFloer.CodeGluing

open Finset Function HeegaardFloer

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P S : Finset (Fin m × ZMod 4)}

/-- The multiplicity in `S` after an end minus that before it. -/
def jump (S : Finset (Fin m × ZMod 4)) (d : Fin m × ZMod 4) : ℤ :=
  (if d ∈ S then 1 else 0) - if (d.1, d.2 - 1) ∈ S then 1 else 0

instance (p₀ : Fin m) (d : Fin m × ZMod 4) : Decidable (IsAlphaEnd p₀ d) := by
  unfold IsAlphaEnd
  infer_instance

/-- The two ends of an arc see opposite jumps. -/
theorem jump_edge (hedge : ∀ d, edge (edge d) = d) (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S)
    (d : Fin m × ZMod 4) : jump S (edge d) = -jump S d := by
  have h1 : ((edge d).1, (edge d).2 - 1) ∈ S ↔ d ∈ S := hS d
  have h2 : edge d ∈ S ↔ (d.1, d.2 - 1) ∈ S := by
    rw [← hS (edge d), faceNext, hedge]
  simp only [jump, h1, h2, neg_sub]

/-- The ends on one loop. -/
def loopEnds (p₀ : Fin m) (low : Fin m → Fin g ⊕ Fin 2) (s : Fin 2) : Finset (Fin m × ZMod 4) :=
  Finset.univ.filter fun d => IsAlphaEnd p₀ d ∧ alphaLabel p₀ low d = Sum.inr s

/-- The ends on a loop are exchanged by the arcs. -/
theorem edge_mem_loopEnds (h : IsLoopCode p₀ edge low P) {s : Fin 2} {d : Fin m × ZMod 4}
    (hd : d ∈ loopEnds p₀ low s) : edge d ∈ loopEnds p₀ low s := by
  simp only [loopEnds, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
  exact ⟨h.isAlphaEnd_edge d hd.1, (h.alphaLabel_edge d hd.1).trans hd.2⟩

/-- A sum over the ends of a loop, crossing by crossing. -/
theorem sum_loopEnds {A : Type*} [AddCommMonoid A] (s : Fin 2) (f : Fin m × ZMod 4 → A) :
    ∑ d ∈ loopEnds p₀ low s, f d =
      (if s = 0 then f (p₀, 0) + f (p₀, 2) else f (p₀, 1) + f (p₀, 3)) +
        ∑ p ∈ Finset.univ.filter (fun p => p ≠ p₀ ∧ low p = Sum.inr s), (f (p, 0) + f (p, 2)) := by
  have h4 : ∀ F : ZMod 4 → A, ∑ k, F k = F 0 + F 1 + F 2 + F 3 := fun F => Fin.sum_univ_four F
  rw [loopEnds, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ p₀),
    ← Finset.add_sum_erase _ (fun p => if p ≠ p₀ ∧ low p = Sum.inr s then _ else 0)
      (Finset.mem_univ p₀)]
  have h31 : ¬((3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 2) := by decide
  have h11 : ¬((1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 2) := by decide
  congr 1
  · fin_cases s <;> simp +decide [h4, IsAlphaEnd, alphaLabel]
  · simp only [ne_eq, not_true, false_and, if_false, zero_add]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finset.ne_of_mem_erase hp
    by_cases hl : low p = Sum.inr s <;>
      simp [h4, IsAlphaEnd, alphaLabel, hp', hl, h31, h11]

/-- A generator occupies the first loop exactly when it lies in the idempotent `ι₀`. -/
theorem sum_occupancy {x : Finset (Fin m)} (hx : IsBorderedGenerator p₀ low up x) :
    ∑ p ∈ Finset.univ.filter (fun p => p ≠ p₀ ∧ low p = Sum.inr 0),
        (if p ∈ x then 1 else 0 : ℤ) = if generatorIdem low x = 0 then 1 else 0 := by
  rw [Finset.sum_boole, generatorIdem]
  obtain ⟨q, hq⟩ := Finset.card_eq_one.1 hx.2.2.2
  have hq' : ∀ p, p ∈ x ∧ (∃ s, low p = Sum.inr s) ↔ p = q := fun p => by
    rw [← Finset.mem_singleton, ← hq, Finset.mem_filter]
  by_cases h : ∃ p ∈ x, low p = Sum.inr 0
  · obtain ⟨p, hp, hl⟩ := h
    obtain rfl := (hq' p).1 ⟨hp, 0, hl⟩
    have hset : ((Finset.univ.filter fun r => r ≠ p₀ ∧ low r = Sum.inr 0).filter (· ∈ x)) =
        {p} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hr => (hq' r).1 ⟨hr.2, 0, hr.1.2⟩,
        fun hr => by subst hr; exact ⟨⟨fun e => hx.1 (e ▸ hp), hl⟩, hp⟩⟩
    rw [hset, if_pos (⟨p, hp, hl⟩ : ∃ r ∈ x, low r = Sum.inr 0), if_pos rfl]
    simp
  · have hset : ((Finset.univ.filter fun r => r ≠ p₀ ∧ low r = Sum.inr 0).filter (· ∈ x)) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun r hr hrx => h ⟨r, hrx, (Finset.mem_filter.1 hr).2.2⟩
    rw [hset, if_neg h, if_neg (by decide)]
    simp

/-- **A domain changes the idempotent as its corners at the extra point say.** -/
theorem idem_change (h : IsLoopCode p₀ edge low P) (hS : IsFaceUnion edge P S)
    {x y : Finset (Fin m)} (hx : IsBorderedGenerator p₀ low up x)
    (hy : IsBorderedGenerator p₀ low up y)
    (hD : ∀ p, p ≠ p₀ → jump S (p, 0) + jump S (p, 2) =
      (if p ∈ x then 1 else 0) - (if p ∈ y then 1 else 0)) :
    (if generatorIdem low y = 0 then 1 else 0 : ℤ) - (if generatorIdem low x = 0 then 1 else 0) =
      (if (p₀, 2) ∈ S then 1 else 0) - (if (p₀, 1) ∈ S then 1 else 0) -
        (if (p₀, 3) ∈ S then 1 else 0) := by
  have hzero : ∑ d ∈ loopEnds p₀ low 0, jump S d = 0 :=
    Finset.sum_involution (fun d _ => edge d)
      (fun d _ => by rw [jump_edge h.edge_edge hS.1]; exact add_neg_cancel _)
      (fun d _ _ => h.edge_ne d) (fun d hd => edge_mem_loopEnds h hd) (fun d _ => h.edge_edge d)
  rw [sum_loopEnds, if_pos rfl, Finset.sum_congr rfl fun p hp => hD p (Finset.mem_filter.1 hp).2.1,
    Finset.sum_sub_distrib, sum_occupancy hx, sum_occupancy hy] at hzero
  have h0 : (p₀, (0 : ZMod 4)) ∉ S := fun hm => hS.2 _ hm h.base_mem
  have e0 : (0 : ZMod 4) - 1 = 3 := by decide
  have e2 : (2 : ZMod 4) - 1 = 1 := by decide
  simp only [jump, e0, e2, h0, if_false] at hzero
  linarith

/-- Where the boundary does not turn, both ends of the α-curve jump or neither does. -/
theorem jump_straight {p : Fin m} (h1 : cornerCount S p ≠ 1) (h3 : cornerCount S p ≠ 3)
    (hopp : ∀ j, (p, j) ∈ S → (p, j + 2) ∈ S → (p, j + 1) ∈ S ∨ (p, j + 3) ∈ S) :
    (jump S (p, 0) = 0 ↔ jump S (p, 2) = 0) ∧
      (jump S (p, 1) = 0 → jump S (p, 3) = 0 →
        (((p, 0) ∈ S ∧ (p, 3) ∈ S) ↔ ((p, 2) ∈ S ∧ (p, 1) ∈ S))) := by
  have key : ∀ T : Finset (ZMod 4), T.card ≠ 1 → T.card ≠ 3 →
      (∀ j ∈ T, j + 2 ∈ T → j + 1 ∈ T ∨ j + 3 ∈ T) →
      ((0 ∈ T ↔ (3 : ZMod 4) ∈ T) ↔ ((2 : ZMod 4) ∈ T ↔ 1 ∈ T)) ∧
      ((1 ∈ T ↔ 0 ∈ T) → ((3 : ZMod 4) ∈ T ↔ 2 ∈ T) →
        ((0 ∈ T ∧ (3 : ZMod 4) ∈ T) ↔ ((2 : ZMod 4) ∈ T ∧ 1 ∈ T))) := by decide
  have hj : ∀ k : ZMod 4, jump S (p, k) = 0 ↔ ((p, k) ∈ S ↔ (p, k - 1) ∈ S) := fun k => by
    simp only [jump]
    split_ifs <;> simp_all
  have := key (Finset.univ.filter fun j => (p, j) ∈ S) h1 h3
    fun j a b => by simpa using hopp j (by simpa using a) (by simpa using b)
  simp only [hj, Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
  exact this

/-- **No disc has two neighbouring corners at the extra point and turns nowhere else.** -/
theorem false_of_loop_disc (h : IsLoopCode p₀ edge low P) (hS : IsFaceUnion edge P S)
    (hdisc : IsEmbeddedDisc edge S) (hturn : turns p₀ S = ∅)
    (h3 : ∀ p, p ≠ p₀ → cornerCount S p ≠ 3) {j : ZMod 4}
    (hJ : pointLabels p₀ S = {j, j + 1}) : False := by
  have hmemJ : ∀ k, (p₀, k) ∈ S ↔ k = j ∨ k = j + 1 := fun k => by
    simpa [pointLabels] using Finset.ext_iff.1 hJ k
  have hstraight : ∀ p, p ≠ p₀ → _ := fun p hp => jump_straight
    (fun h1 => Finset.notMem_empty p
      (hturn ▸ Finset.mem_filter.2 ⟨Finset.mem_univ p, hp, h1⟩)) (h3 p hp) (hdisc.2.1 p)
  have hfour : ∀ F : ZMod 4 → ZMod 2, ∑ k, F k = F 0 + F 1 + F 2 + F 3 :=
    fun F => Fin.sum_univ_four F
  let z : Fin m × ZMod 4 → ZMod 2 := fun d =>
    if IsAlphaEnd p₀ d ∧ jump S d ≠ 0 then 1 else 0
  have hzj : ∀ k, z (p₀, k) = if k = j ∨ k = j + 2 then 1 else 0 := fun k => by
    have key : ∀ j k : ZMod 4,
        ((k = j ∨ k = j + 1) ↔ (k - 1 = j ∨ k - 1 = j + 1)) ↔ ¬(k = j ∨ k = j + 2) := by decide
    refine if_congr ⟨fun hk => by_contra fun hne => hk.2 ?_, fun hk => ⟨Or.inl rfl, ?_⟩⟩ rfl rfl
    · have := (key j k).2 hne
      simp only [jump, hmemJ]
      split_ifs <;> simp_all
    · have := mt (key j k).1 (not_not.2 hk)
      simp only [jump, hmemJ]
      split_ifs <;> simp_all
  obtain ⟨T, hT, hT0, hTz⟩ := exists_faces_of_cycle h.edge_edge h.edge_ne hS.1 hdisc
    ⟨(p₀, j), fun hiff => by
      have key : ∀ j : ZMod 4, ¬(j - 1 = j ∨ j - 1 = j + 1) := by decide
      exact key j ((hmemJ _).1 (hiff.1 ((hmemJ j).2 (Or.inl rfl))))⟩ (z := z)
    (fun d => if_congr (by
      rw [jump_edge h.edge_edge hS.1, neg_ne_zero]
      exact and_congr_left fun _ => ⟨fun hd => by
        have := h.isAlphaEnd_edge _ hd
        rwa [h.edge_edge] at this, h.isAlphaEnd_edge d⟩) rfl rfl)
    (fun d hd => by
      simp only [ends, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hd
      simp [z, jump, hd.1, hd.2])
    (fun p => by
      by_cases hp : p = p₀
      · subst hp
        have key : ∀ j : ZMod 4, ∑ k, (if k = j ∨ k = j + 2 then (1 : ZMod 2) else 0) = 0 := by
          decide
        simp only [hzj]
        exact key j
      · have he : z (p, 0) = z (p, 2) := by
          simp only [z, IsAlphaEnd, hp, ne_eq, (hstraight p hp).1]
          simp
        have h1 : z (p, 1) = 0 := if_neg fun hc => by
          simp only [IsAlphaEnd, hp, false_or] at hc
          exact absurd hc.1 (by decide)
        have h3 : z (p, 3) = 0 := if_neg fun hc => by
          simp only [IsAlphaEnd, hp, false_or] at hc
          exact absurd hc.1 (by decide)
        rw [hfour, he, h1, h3, add_zero, add_zero, CharTwo.add_self_eq_zero])
  obtain ⟨-, -, d₀, hd₀, hgrow⟩ := hdisc
  have hzero : ∀ d, d ∈ S → (d.1, d.2 - 1) ∈ S → T d = T (d.1, d.2 - 1) := fun d ha hb => by
    refine CharTwo.add_eq_zero.1 ((hTz d).symm.trans (if_neg fun hc => hc.2 ?_))
    simp [jump, ha, hb]
  have hconst : ∀ a ∈ S, T a = T d₀ := by
    refine (iterate_grow_eq_iff_forall hd₀).1 hgrow (fun a => T a = T d₀) rfl
      fun a ha b hb hab h0 => ?_
    rcases hab with e | e | e
    · subst e
      rw [← h0, hzero _ ha (by simpa using hb), add_sub_cancel_right]
    · subst e
      rw [← h0, ← hzero b hb ha]
    · rw [← h0, ← e, hT]
  have hone : ∀ a ∈ S, T a = 1 := by
    have hj := hTz (p₀, j)
    rw [hzj, if_pos (Or.inl rfl), hT0 (p₀, j - 1) fun hm => by
      have key : ∀ j : ZMod 4, ¬(j - 1 = j ∨ j - 1 = j + 1) := by decide
      exact key j ((hmemJ _).1 hm), add_zero, hconst _ ((hmemJ j).2 (Or.inl rfl))] at hj
    exact fun a ha => (hconst a ha).trans hj.symm
  have hbeta : ∀ p, p ≠ p₀ → ∀ k : ZMod 4, k = 1 ∨ k = 3 → jump S (p, k) = 0 := by
    intro p hp k hk
    by_contra hne
    have hz : z (p, k) = 0 := if_neg fun hc => by
      simp only [IsAlphaEnd, hp, false_or] at hc
      revert hc hk
      rintro (rfl | rfl) ⟨h0, -⟩ <;> revert h0 <;> decide
    rw [hTz] at hz
    simp only [jump] at hne
    by_cases ha : (p, k) ∈ S <;> by_cases hb : (p, k - 1) ∈ S <;>
      simp_all
  -- the other loop cannot leave the disc
  let χ : Fin m × ZMod 4 → ZMod 2 := fun d => if d ∈ S ∧ (d.1, d.2 - 1) ∈ S then 1 else 0
  have hχ : ∀ d, χ (edge d) = χ d := fun d => if_congr (by
    have h1 : ((edge d).1, (edge d).2 - 1) ∈ S ↔ d ∈ S := hS.1 d
    have h2 : edge d ∈ S ↔ (d.1, d.2 - 1) ∈ S := by
      rw [← hS.1 (edge d), faceNext, h.edge_edge]
    rw [h1, h2, and_comm]) rfl rfl
  let s : Fin 2 := if j + 1 = 0 ∨ j + 1 = 2 then 0 else 1
  have hsum : ∑ d ∈ loopEnds p₀ low s, χ d = 0 :=
    Finset.sum_involution (fun d _ => edge d)
      (fun d _ => by rw [hχ]; exact CharTwo.add_self_eq_zero _)
      (fun d _ _ => h.edge_ne d) (fun d hd => edge_mem_loopEnds h hd) (fun d _ => h.edge_edge d)
  rw [sum_loopEnds, Finset.sum_eq_zero (s := Finset.univ.filter _) fun p hp => by
    obtain ⟨hp, -⟩ := (Finset.mem_filter.1 hp).2
    have := (hstraight p hp).2 (hbeta p hp 1 (Or.inl rfl)) (hbeta p hp 3 (Or.inr rfl))
    have e0 : (0 : ZMod 4) - 1 = 3 := by decide
    have e2 : (2 : ZMod 4) - 1 = 1 := by decide
    simp only [χ, e0, e2, this, CharTwo.add_self_eq_zero]] at hsum
  have key : ∀ j : ZMod 4,
      ((if (if j + 1 = 0 ∨ j + 1 = 2 then 0 else 1 : Fin 2) = 0 then
          (if (0 = j ∨ 0 = j + 1) ∧ (0 - 1 = j ∨ 0 - 1 = j + 1) then 1 else 0) +
            if (2 = j ∨ 2 = j + 1) ∧ (2 - 1 = j ∨ 2 - 1 = j + 1) then 1 else 0
        else (if (1 = j ∨ 1 = j + 1) ∧ (1 - 1 = j ∨ 1 - 1 = j + 1) then 1 else 0) +
            if (3 = j ∨ 3 = j + 1) ∧ (3 - 1 = j ∨ 3 - 1 = j + 1) then 1 else 0) : ZMod 2) ≠ 0 := by
    decide
  simp only [χ, hmemJ, s, add_zero] at hsum
  exact key j hsum

end BorderedFloer.CodeGluing
