/-
The loads of the slab regions at the generators of the pieces.
-/
import Canon.BorderedKnot.Minimum
import Canon.Lemmas.BorderedKnot.Regions.Balance

/-!
# The loads at partial Kauffman states

A corner of a crossing completes two states to a partial Kauffman state exactly when every slab
region receives one in all: by its load or by holding the corner.  At a maximum and at a minimum
every region receives one.

## Main results

* `BorderedKnot.Regions.crossing_load_iff`: crossings.
* `BorderedKnot.Regions.maximum_load`, `BorderedKnot.Regions.minimum_load`: extrema.
-/

namespace BorderedKnot.Regions

open Diagram Diagram.Sliced Finset

/-- The slab region of a corner of a crossing at `p`. -/
def cornerNode (p : ℕ) : Corner → ℕ
  | .north => p + 1
  | .south => p + 2
  | .west => p
  | .east => p + 3

/-- A fibre with one interval. -/
theorem card_filter_eq_one {m k : ℕ} (hk : k ≤ m) {f : ℕ → ℕ} {n : ℕ}
    (h : ∀ a, f a = n ↔ a = k) (P : ℕ → Prop) [DecidablePred P] :
    ((range (m + 1)).filter fun a => f a = n ∧ P a).card = if P k then 1 else 0 := by
  have : ((range (m + 1)).filter fun a => f a = n ∧ P a) = if P k then {k} else ∅ := by
    ext a
    simp only [mem_filter, mem_range, h]
    split_ifs with hP
    · simp only [mem_singleton]
      exact ⟨fun h => h.2.1, fun h => ⟨by omega, h, h ▸ hP⟩⟩
    · simp only [notMem_empty, iff_false, not_and]
      exact fun _ h => h ▸ hP
  rw [this]
  split_ifs <;> simp

/-- A fibre without intervals. -/
theorem card_filter_eq_zero {m : ℕ} {f : ℕ → ℕ} {n : ℕ} (h : ∀ a, f a ≠ n) (P : ℕ → Prop)
    [DecidablePred P] : ((range (m + 1)).filter fun a => f a = n ∧ P a).card = 0 := by
  simp [h]

/-- The load with the regions of the intervals given by `f` above and `g` below. -/
theorem load_eq {e : Elementary} {p mt mb : ℕ} {f g : ℕ → ℕ} (hf : ∀ a, topNode e p a = f a)
    (hg : ∀ a, botNode e p a = g a) (y x : Finset ℕ) (n : ℕ) :
    load e p mt mb y x n = ((range (mt + 1)).filter fun a => f a = n ∧ a ∉ y).card +
      ((range (mb + 1)).filter fun a => g a = n ∧ a ∈ x).card := by
  simp only [load, hf, hg]

/-- The loads at a crossing. -/
theorem load_crossing {e : Elementary} (he : e.isCross = true) {p m : ℕ} (hp : p + 2 ≤ m)
    (y x : Finset ℕ) (n : ℕ) (hn : n ≤ m + 1) :
    load e p m m y x n =
      (if n = p + 2 then 0 else if (if n ≤ p + 1 then n else n - 1) ∉ y then 1 else 0) +
        (if n = p + 1 then 0 else if (if n ≤ p then n else n - 1) ∈ x then 1 else 0) := by
  have hnode : ∀ a, topNode e p a = (if a ≤ p + 1 then a else a + 1) ∧
      botNode e p a = (if a ≤ p then a else a + 1) := fun a => by
    cases e <;> simp [Elementary.isCross, topNode, botNode] at he ⊢
  unfold load
  simp only [hnode]
  congr 1
  · by_cases h : n = p + 2
    · rw [if_pos h, card_filter_eq_zero (fun a => by split_ifs <;> omega)]
    · rw [if_neg h, card_filter_eq_one (k := if n ≤ p + 1 then n else n - 1)
        (by split_ifs <;> omega) (fun a => by split_ifs <;> omega)]
  · by_cases h : n = p + 1
    · rw [if_pos h, card_filter_eq_zero (fun a => by split_ifs <;> omega)]
    · rw [if_neg h, card_filter_eq_one (k := if n ≤ p then n else n - 1)
        (by split_ifs <;> omega) (fun a => by split_ifs <;> omega)]

/-- Exactly one of a free interval above, an occupied interval below and a corner. -/
theorem one_iff (P Q C : Prop) [Decidable P] [Decidable Q] [Decidable C] :
    ((if ¬P then 1 else 0) + (if Q then 1 else 0) + if C then 1 else 0) = 1 ↔
      (C → P ∧ ¬Q) ∧ (¬C → (Q ↔ P)) := by
  by_cases P <;> by_cases Q <;> by_cases C <;> simp [*]

/-- **The partial Kauffman states of a crossing are given by the loads.** -/
theorem crossing_load_iff {e : Elementary} (he : e.isCross = true) {p m : ℕ} (hp : p + 2 ≤ m)
    {y x : Finset ℕ} (hy : y ⊆ range (m + 1)) (hx : x ⊆ range (m + 1)) (q : Corner) :
    (∀ n ≤ m + 1, load e p m m y x n + (if n = cornerNode p q then 1 else 0) = 1) ↔
      q.Fits (p + 1) y ∧ q.lowerState (p + 1) y = x := by
  -- a corner is at most at the node of one outer interval or at one of the two middle nodes
  have hout : ∀ a ≤ m, a ≠ p + 1 →
      (load e p m m y x (if a ≤ p then a else a + 1) +
          (if (if a ≤ p then a else a + 1) = cornerNode p q then 1 else 0) = 1 ↔
        ((a = p ∧ q = .west ∨ a = p + 2 ∧ q = .east) → a ∈ y ∧ a ∉ x) ∧
          (¬(a = p ∧ q = .west ∨ a = p + 2 ∧ q = .east) → (a ∈ x ↔ a ∈ y))) := by
    intro a ha h₁
    have hc : ((if a ≤ p then a else a + 1) = cornerNode p q) ↔
        (a = p ∧ q = .west ∨ a = p + 2 ∧ q = .east) := by
      cases q <;> simp [cornerNode] <;> split_ifs <;> omega
    rw [← one_iff, load_crossing he hp y x _ (by split_ifs <;> omega), if_congr hc rfl rfl]
    rcases lt_or_gt_of_ne h₁ with hlt | hgt
    · simp [show a ≤ p by omega, show a ≠ p + 2 by omega, show a ≤ p + 1 by omega, h₁]
    · simp [show ¬a ≤ p by omega, show ¬a + 1 ≤ p + 1 by omega,
        show ¬a + 1 ≤ p by omega, h₁]
      simp [show a ≠ p by omega]
  have htop : load e p m m y x (p + 1) + (if p + 1 = cornerNode p q then 1 else 0) = 1 ↔
      (p + 1 ∈ y ↔ q = .north) := by
    rw [load_crossing he hp y x _ (by omega)]
    by_cases p + 1 ∈ y <;> cases q <;> simp [*, cornerNode]
  have hbot : load e p m m y x (p + 2) + (if p + 2 = cornerNode p q then 1 else 0) = 1 ↔
      (p + 1 ∈ x ↔ q ≠ .south) := by
    rw [load_crossing he hp y x _ (by omega)]
    by_cases p + 1 ∈ x <;> cases q <;>
      simp [*, cornerNode, show ¬p + 2 ≤ p by omega]
  have hall : (∀ n ≤ m + 1, load e p m m y x n + (if n = cornerNode p q then 1 else 0) = 1) ↔
      (∀ a ≤ m, a ≠ p + 1 → ((a = p ∧ q = .west ∨ a = p + 2 ∧ q = .east) → a ∈ y ∧ a ∉ x) ∧
          (¬(a = p ∧ q = .west ∨ a = p + 2 ∧ q = .east) → (a ∈ x ↔ a ∈ y))) ∧
        (p + 1 ∈ y ↔ q = .north) ∧ (p + 1 ∈ x ↔ q ≠ .south) := by
    rw [← htop, ← hbot]
    constructor
    · exact fun h => ⟨fun a ha h₁ => (hout a ha h₁).1 (h _ (by split_ifs <;> omega)),
        h _ (by omega), h _ (by omega)⟩
    · rintro ⟨h₁, h₂, h₃⟩ n hn
      rcases eq_or_ne n (p + 1) with rfl | hn₁
      · exact h₂
      rcases eq_or_ne n (p + 2) with rfl | hn₂
      · exact h₃
      rcases Nat.lt_or_gt_of_ne hn₁ with h | h
      · have := (hout n (by omega) hn₁).2 (h₁ n (by omega) hn₁)
        rwa [if_pos (by omega : n ≤ p)] at this
      · have := (hout (n - 1) (by omega) (by omega)).2 (h₁ _ (by omega) (by omega))
        rwa [if_neg (by omega : ¬n - 1 ≤ p), Nat.sub_add_cancel (by omega : 1 ≤ n)] at this
  rw [hall]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨?_, ext fun a => ?_⟩
    · cases q <;> simp [Corner.Fits] at h₂ ⊢
      · exact h₂
      · exact h₂
      · exact ⟨h₂, ((h₁ p (by omega) (by omega)).1 (Or.inl ⟨rfl, rfl⟩)).1⟩
      · exact ⟨h₂, ((h₁ (p + 2) hp (by omega)).1 (Or.inr ⟨rfl, rfl⟩)).1⟩
    · by_cases ha : a ≤ m
      · rcases eq_or_ne a (p + 1) with rfl | h₀
        · cases q <;> simp_all [Corner.lowerState]
        · obtain ⟨k₁, k₂⟩ := h₁ a ha h₀
          cases q <;> simp [Corner.lowerState, h₀] at k₁ k₂ ⊢
          · exact k₂.symm
          · exact k₂.symm
          · by_cases h : a = p <;> simp_all
          · by_cases h : a = p + 2 <;> simp_all
      · have : a ∉ x ∧ a ∉ y := ⟨fun h => ha (Nat.lt_succ_iff.1 (mem_range.1 (hx h))),
          fun h => ha (Nat.lt_succ_iff.1 (mem_range.1 (hy h)))⟩
        cases q <;> simp [Corner.lowerState, this, show a ≠ p + 1 by omega]
  · rintro ⟨hfit, rfl⟩
    refine ⟨fun a _ h₀ => ?_, ?_, ?_⟩
    · cases q <;> simp [Corner.Fits, Corner.lowerState, h₀] at hfit ⊢
      · by_cases h : a = p <;> simp_all
      · by_cases h : a = p + 2 <;> simp_all
    · cases q <;> simp_all [Corner.Fits]
    · cases q <;> simp_all [Corner.Fits, Corner.lowerState]

/-- A region that touches the line with the two ends of a turn in two intervals. -/
theorem card_filter_turn {m p : ℕ} (hp : p + 2 ≤ m) (P : ℕ → Prop) [DecidablePred P] :
    ((range (m + 1)).filter fun a => turnNode p a = p ∧ P a).card =
      (if P p then 1 else 0) + if P (p + 2) then 1 else 0 := by
  have hset : ((range (m + 1)).filter fun a => turnNode p a = p ∧ P a) =
      ({p, p + 2} : Finset ℕ).filter P := by
    ext a
    rw [mem_filter, mem_range, mem_filter, mem_insert, mem_singleton]
    unfold turnNode
    constructor
    · rintro ⟨-, h, hP⟩
      refine ⟨?_, hP⟩
      split_ifs at h <;> omega
    · rintro ⟨h, hP⟩
      refine ⟨by omega, ?_, hP⟩
      split_ifs <;> omega
  rw [hset, filter_insert, filter_singleton]
  by_cases h₁ : P p <;> by_cases h₂ : P (p + 2) <;> simp [h₁, h₂]

/-- The regions of a turn other than the one beside it. -/
theorem fibre_turn {p n : ℕ} (hn : n ≠ p) :
    (n = p + 1 → (∀ a, plainNode p a ≠ n) ∧ ∀ a, turnNode p a = n ↔ a = p + 1) ∧
      (n ≠ p + 1 → (∀ a, plainNode p a = n ↔ a = if n ≤ p then n else n - 1) ∧
        ∀ a, turnNode p a = n ↔ a = if n ≤ p then n else n + 1) := by
  unfold plainNode turnNode
  refine ⟨fun h => ⟨fun a => ?_, fun a => ?_⟩, fun h => ⟨fun a => ?_, fun a => ?_⟩⟩ <;>
    split_ifs <;> omega

/-- The region beside a turn on the line without its ends. -/
theorem plainNode_eq_self {p a : ℕ} : plainNode p a = p ↔ a = p := by
  unfold plainNode
  split_ifs <;> omega

/-- Where an interval goes when a turn is forgotten. -/
theorem mem_image_mergeInterval {p a : ℕ} {z : Finset ℕ} (hz : p + 1 ∉ z) :
    a ∈ z.image (mergeInterval (p + 1)) ↔
      if a = p then p ∈ z ∨ p + 2 ∈ z else (if a < p then a else a + 2) ∈ z := by
  simp only [mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have : t ≠ p + 1 := fun e => hz (e ▸ ht)
    rcases (show t < p ∨ t = p ∨ t = p + 2 ∨ p + 3 ≤ t by omega) with h | h | h | h
    · rw [show mergeInterval (p + 1) t = t by unfold mergeInterval; split_ifs <;> omega,
        if_neg h.ne, if_pos h]
      exact ht
    · rw [show mergeInterval (p + 1) t = p by unfold mergeInterval; split_ifs <;> omega, if_pos rfl]
      exact Or.inl (h ▸ ht)
    · rw [show mergeInterval (p + 1) t = p by unfold mergeInterval; split_ifs <;> omega, if_pos rfl]
      exact Or.inr (h ▸ ht)
    · rw [show mergeInterval (p + 1) t = t - 2 by unfold mergeInterval; split_ifs <;> omega,
        if_neg (by omega), if_neg (by omega), Nat.sub_add_cancel (by omega)]
      exact ht
  · split_ifs with h₁ h₂
    · rintro (h | h)
      · exact ⟨p, h, by unfold mergeInterval; split_ifs <;> omega⟩
      · exact ⟨p + 2, h, by unfold mergeInterval; split_ifs <;> omega⟩
    · exact fun h => ⟨a, h, by unfold mergeInterval; split_ifs <;> omega⟩
    · exact fun h => ⟨a + 2, h, by unfold mergeInterval; split_ifs <;> omega⟩

/-- **The loads at a maximum.** -/
theorem maximum_load {m p : ℕ} (hp : p ≤ m) {x : Finset ℕ}
    (hx : IsAllowedBelowMax m (p + 1) x) (n : ℕ) (hn : n ≤ m + 1) :
    load Elementary.max p m (m + 2) ((x.erase (p + 1)).image (mergeInterval (p + 1))) x n = 1 := by
  obtain ⟨-, hc, hone⟩ := hx
  simp only [Nat.add_sub_cancel, show p + 1 + 1 = p + 2 from rfl] at hone
  have hy : ∀ a, a ∈ (x.erase (p + 1)).image (mergeInterval (p + 1)) ↔
      if a = p then p ∈ x ∨ p + 2 ∈ x else (if a < p then a else a + 2) ∈ x := by
    intro a
    rw [mem_image_mergeInterval (notMem_erase _ _)]
    split_ifs <;> simp [mem_erase] <;> omega
  rw [load_eq (f := plainNode p) (g := turnNode p) (fun _ => rfl) (fun _ => rfl)]
  rcases eq_or_ne n p with rfl | hnp
  · rw [card_filter_eq_one (k := n) hp (fun a => plainNode_eq_self), card_filter_turn (by omega)]
    simp only [hy, if_true]
    by_cases n ∈ x <;> by_cases n + 2 ∈ x <;> simp_all
  obtain ⟨k₁, k₂⟩ := fibre_turn hnp
  rcases eq_or_ne n (p + 1) with rfl | hn₁
  · obtain ⟨f₁, f₂⟩ := k₁ rfl
    rw [card_filter_eq_zero f₁, card_filter_eq_one (k := p + 1) (by omega) f₂, if_pos hc]
  · obtain ⟨f₁, f₂⟩ := k₂ hn₁
    rw [card_filter_eq_one (by split_ifs <;> omega) f₁,
      card_filter_eq_one (by split_ifs <;> omega) f₂]
    simp only [hy]
    rcases Nat.lt_or_gt_of_ne hnp with h | h
    · by_cases n ∈ x <;> simp [*, h.le, h.ne]
    · by_cases n + 1 ∈ x <;>
        simp [*, show ¬n ≤ p by omega, show n - 1 ≠ p by omega, show ¬n - 1 < p by omega,
          show n - 1 + 2 = n + 1 by omega]

/-- **The loads at a minimum.** -/
theorem minimum_load {m p : ℕ} (hp : p + 2 ≤ m) {y : Finset ℕ} (hy : IsPreferred m (p + 1) y)
    (n : ℕ) (hn : n + 1 ≤ m) :
    load Elementary.min p m (m - 2) y
      ((y.erase (if p + 1 + 1 ∈ y then p + 1 + 1 else p + 1 - 1)).image
        (mergeInterval (p + 1))) n = 1 := by
  obtain ⟨-, hfree, hocc⟩ := hy
  simp only [Nat.add_sub_cancel, show p + 1 + 1 = p + 2 from rfl] at hocc ⊢
  set r := if p + 2 ∈ y then p + 2 else p with hr
  have hx : ∀ a, a ∈ (y.erase r).image (mergeInterval (p + 1)) ↔
      if a = p then p ∈ y ∧ p + 2 ∈ y else (if a < p then a else a + 2) ∈ y := by
    intro a
    rw [mem_image_mergeInterval fun h => hfree (mem_of_mem_erase h)]
    by_cases h₂ : p + 2 ∈ y <;> split_ifs with h₁ h₃ <;>
      simp [hr, h₂, mem_erase] <;> omega
  rw [load_eq (f := turnNode p) (g := plainNode p) (fun _ => rfl) (fun _ => rfl)]
  rcases eq_or_ne n p with rfl | hnp
  · rw [card_filter_turn hp, card_filter_eq_one (k := n) (by omega) (fun a => plainNode_eq_self)]
    simp only [hx, if_true]
    by_cases n ∈ y <;> by_cases n + 2 ∈ y <;> simp_all
  obtain ⟨k₁, k₂⟩ := fibre_turn hnp
  rcases eq_or_ne n (p + 1) with rfl | hn₁
  · obtain ⟨f₁, f₂⟩ := k₁ rfl
    rw [card_filter_eq_one (k := p + 1) (by omega) f₂, card_filter_eq_zero f₁, if_pos hfree]
  · obtain ⟨f₁, f₂⟩ := k₂ hn₁
    rw [card_filter_eq_one (by split_ifs <;> omega) f₂,
      card_filter_eq_one (by split_ifs <;> omega) f₁]
    simp only [hx]
    rcases Nat.lt_or_gt_of_ne hnp with h | h
    · by_cases n ∈ y <;> simp [*, h.le, h.ne]
    · by_cases n + 1 ∈ y <;>
        simp [*, show ¬n ≤ p by omega, show n - 1 ≠ p by omega, show ¬n - 1 < p by omega,
          show n - 1 + 2 = n + 1 by omega]

end BorderedKnot.Regions
