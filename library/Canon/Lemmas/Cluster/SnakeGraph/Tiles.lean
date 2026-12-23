/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.FinCases

/-!
# The tiles of a snake and the perfect matchings of its graph

A snake of `d` tiles is given by the Booleans `b j`: the tile `j` shares its edge `3` with the edge
`0` of the next tile if `b j` is false, its edge `2` with the edge `1` of the next if it is true.
The edge `i` of a tile joins its corners `i` and `i + 1`.  We describe which corners are one
vertex and show that the perfect matchings are exactly the edge sets of the height vectors in
which, after a turn `b j`, the heights `h j` and `h (j + 1)` agree or `h j = b j`.

## Main definitions

* `Cluster.Snake.canon`: the first corner of each vertex.
* `Cluster.Snake.Owned`, `Inc`, `IsMatching`: edges, incidence, perfect matchings.
* `Cluster.Snake.ofHeight`: the edge set of a height vector.

## Main results

* `Cluster.Snake.inc_three_iff`, `inc_two_iff`, `inc_zero_iff`: the edges at each vertex.
* `Cluster.Snake.IsMatching.edges`: a matching at the two last edges of each tile.
-/

namespace Cluster.Snake

variable (b : ℕ → Bool) (d : ℕ)

/-- The first corner at the vertex of a corner: a corner on the edge shared with the tile before
is moved there. -/
def canon : ℕ → Fin 4 → ℕ × Fin 4
  | 0, k => (0, k)
  | j + 1, k =>
    if b j then
      (if k = 1 then canon j 2 else if k = 2 then canon j 3 else (j + 1, k))
    else
      (if k = 0 then canon j 3 else if k = 1 then canon j 0 else (j + 1, k))

/-- The side of a tile that is shared with the tile before. -/
def inSide (j : ℕ) : Fin 4 :=
  bif b j then 1 else 0

/-- The other side of a tile on the common triangle: the edge crossed between the two tiles. -/
def crossSide : ℕ → Fin 4
  | 0 => 1
  | j + 1 => bif b j then 0 else 1

/-- An edge is counted in the first of its tiles. -/
def Owned : ℕ → Fin 4 → Prop
  | 0, _ => True
  | j + 1, k => k ≠ inSide b j

/-- An edge is incident to a vertex. -/
def Inc (p : ℕ × Fin 4) (v : ℕ × Fin 4) : Prop :=
  canon b p.1 p.2 = v ∨ canon b p.1 (p.2 + 1) = v

/-- The first corner of the last corner is itself. -/
theorem canon_three (j : ℕ) : canon b j 3 = (j, 3) := by
  cases j with
  | zero => rfl
  | succ j => cases h : b j <;> simp [canon, h]

/-- The first corner of the first corner of a later tile. -/
theorem canon_succ_zero (j : ℕ) :
    canon b (j + 1) 0 = bif b j then (j + 1, 0) else (j, 3) := by
  cases h : b j <;> simp [canon, h, canon_three]

/-- The first corner of the third corner of a later tile. -/
theorem canon_succ_two (j : ℕ) :
    canon b (j + 1) 2 = bif b j then (j, 3) else (j + 1, 2) := by
  cases h : b j <;> simp [canon, h, canon_three]

/-- The first corner of the second corner of a later tile. -/
theorem canon_succ_one (j : ℕ) :
    canon b (j + 1) 1 = bif b j then canon b j 2 else canon b j 0 := by
  cases h : b j <;> simp [canon, h]

/-- The corners of the first tile are first. -/
theorem canon_first (k : Fin 4) : canon b 0 k = (0, k) :=
  rfl

/-- The tile of a first corner is not later, and at most two earlier. -/
theorem canon_fst (j : ℕ) (k : Fin 4) :
    (canon b j k).1 ≤ j ∧ j ≤ (canon b j k).1 + 2 := by
  rcases j with _ | j
  · simp [canon_first]
  rcases j with _ | j
  · fin_cases k <;> cases h : b 0 <;>
      simp [canon_succ_zero, canon_succ_one, canon_succ_two, canon_three, canon_first, h]
  · fin_cases k <;> cases h : b (j + 1) <;> cases h' : b j <;>
      simp [canon_succ_zero, canon_succ_one, canon_succ_two, canon_three, h, h'] <;> omega

/-- A first corner is not in a later tile. -/
theorem canon_ne {j n : ℕ} (k k' : Fin 4) (h : j < n) : canon b j k ≠ (n, k') := by
  intro e
  have := (canon_fst b j k).1
  rw [e] at this
  exact absurd this (not_le.2 h)

/-- A set of owned edges is a perfect matching: every vertex is in exactly one of its edges. -/
def IsMatching (E : ℕ → Fin 4 → Prop) : Prop :=
  (∀ j k, E j k → j < d ∧ Owned b j k) ∧
    ∀ j < d, ∀ k, ∃! p : ℕ × Fin 4, E p.1 p.2 ∧ Inc b p (canon b j k)

/-- The height vector `h` uses the edge crossed between the tile `j` and the next one. -/
def Joins (h : ℕ → Bool) (j : ℕ) : Prop :=
  j + 1 < d ∧ h (j + 1) = h j ∧ h j = b j

/-- The edges of a height vector. -/
def ofHeight (h : ℕ → Bool) : ℕ → Fin 4 → Prop := fun j k =>
  j < d ∧ Owned b j k ∧
    if k = 2 then (h j = true ∧ ¬ Joins b d h j)
    else if k = 3 then (h j = false ∧ ¬ Joins b d h j)
    else if j = 0 then (h 0 = decide (k = 0))
    else Joins b d h (j - 1)

/-- A height vector is allowed when equal heights follow each other unless the turn permits a
change. -/
def Allowed (h : ℕ → Bool) : Prop :=
  ∀ j, j + 1 < d → h (j + 1) = h j ∨ h j = b j

variable {b d}

/-- The edges at the last corner of a tile: two of the tile, and one or two of the following
tiles. -/
theorem inc_three_iff {i : ℕ} {p : ℕ × Fin 4} (hp : Owned b p.1 p.2) :
    Inc b p (i, 3) ↔ p = (i, 2) ∨ p = (i, 3) ∨
      (b i = false ∧ (p = (i + 1, 3) ∨ (b (i + 1) = false ∧ p = (i + 2, 1)))) ∨
      (b i = true ∧ (p = (i + 1, 2) ∨ (b (i + 1) = true ∧ p = (i + 2, 0)))) := by
  obtain ⟨j, k⟩ := p
  simp only [Inc, Prod.mk.injEq]
  constructor
  · intro h
    have h1 := canon_fst b j k
    have h2 := canon_fst b j (k + 1)
    have : i ≤ j ∧ j ≤ i + 2 := by
      rcases h with h | h <;> simp only [h] at h1 h2 <;> omega
    obtain rfl | rfl | rfl : i = j ∨ i + 1 = j ∨ i + 2 = j := by omega
    all_goals
      revert h hp
      rcases i with _ | i
      · fin_cases k <;> cases e0 : b 0 <;> cases e1 : b 1 <;>
          simp [canon_succ_zero, canon_succ_one, canon_succ_two, canon_three, canon_first, e0,
            e1, Owned, inSide]
      · fin_cases k <;> cases e0 : b i <;> cases e1 : b (i + 1) <;> cases e2 : b (i + 2) <;>
          simp_all [canon_succ_zero, canon_succ_one, canon_succ_two, canon_three, Owned, inSide,
            canon_ne]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨e, ⟨rfl, rfl⟩ | ⟨e', rfl, rfl⟩⟩ |
      ⟨e, ⟨rfl, rfl⟩ | ⟨e', rfl, rfl⟩⟩)
    · right; exact canon_three b _
    · left; exact canon_three b _
    · right; simp [canon, e, canon_three]
    · left; simp [canon, e, e', canon_three]
    · left; simp [canon, e, canon_three]
    · right; simp [canon, e, e', canon_three]

/-- The edges at the second new corner of a tile. -/
theorem inc_two_iff {i : ℕ} (hi : i = 0 ∨ b (i - 1) = false) {p : ℕ × Fin 4}
    (hp : Owned b p.1 p.2) :
    Inc b p (i, 2) ↔ p = (i, 1) ∨ p = (i, 2) ∨ (b i = true ∧ p = (i + 1, 0)) := by
  obtain ⟨j, k⟩ := p
  simp only [Inc, Prod.mk.injEq]
  constructor
  · intro h
    have h1 := canon_fst b j k
    have h2 := canon_fst b j (k + 1)
    have : i ≤ j ∧ j ≤ i + 2 := by
      rcases h with h | h <;> simp only [h] at h1 h2 <;> omega
    obtain rfl | rfl | rfl : i = j ∨ i + 1 = j ∨ i + 2 = j := by omega
    all_goals
      revert h hp
      rcases i with _ | i
      · fin_cases k <;> cases e0 : b 0 <;> cases e1 : b 1 <;>
          simp [canon_succ_zero, canon_succ_one, canon_succ_two, canon_three, canon_first, e0,
            e1, Owned, inSide]
      · fin_cases k <;> cases e0 : b i <;> cases e1 : b (i + 1) <;> cases e2 : b (i + 2) <;>
          simp_all [canon_succ_zero, canon_succ_one, canon_succ_two, canon_three, Owned, inSide,
            canon_ne]
  · have hc : canon b i 2 = (i, 2) := by
      cases i with
      | zero => rfl
      | succ i => simp at hi; simp [canon, hi]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨e, rfl, rfl⟩)
    · right; exact hc
    · left; exact hc
    · right; simp [canon, e, hc]

/-- The edges at the first corner of a tile. -/
theorem inc_zero_iff {i : ℕ} (hi : i = 0 ∨ b (i - 1) = true) {p : ℕ × Fin 4}
    (hp : Owned b p.1 p.2) :
    Inc b p (i, 0) ↔ p = (i, 0) ∨ p = (i, 3) ∨ (b i = false ∧ p = (i + 1, 1)) := by
  obtain ⟨j, k⟩ := p
  simp only [Inc, Prod.mk.injEq]
  constructor
  · intro h
    have h1 := canon_fst b j k
    have h2 := canon_fst b j (k + 1)
    have : i ≤ j ∧ j ≤ i + 2 := by
      rcases h with h | h <;> simp only [h] at h1 h2 <;> omega
    obtain rfl | rfl | rfl : i = j ∨ i + 1 = j ∨ i + 2 = j := by omega
    all_goals
      revert h hp
      rcases i with _ | i
      · fin_cases k <;> cases e0 : b 0 <;> cases e1 : b 1 <;>
          simp [canon_succ_zero, canon_succ_one, canon_succ_two, canon_three, canon_first, e0,
            e1, Owned, inSide]
      · fin_cases k <;> cases e0 : b i <;> cases e1 : b (i + 1) <;> cases e2 : b (i + 2) <;>
          simp_all [canon_succ_zero, canon_succ_one, canon_succ_two, canon_three, Owned, inSide,
            canon_ne]
  · have hc : canon b i 0 = (i, 0) := by
      cases i with
      | zero => rfl
      | succ i => simp at hi; simp [canon, hi]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨e, rfl, rfl⟩)
    · left; exact hc
    · right; exact hc
    · left; simp [canon, e, hc]

/-- The edges at the corner `1` of the first tile. -/
theorem inc_first_iff {p : ℕ × Fin 4} (hp : Owned b p.1 p.2) :
    Inc b p (0, 1) ↔ p = (0, 0) ∨ p = (0, 1) := by
  obtain ⟨j, k⟩ := p
  simp only [Inc, Prod.mk.injEq]
  constructor
  · intro h
    have h1 := canon_fst b j k
    have h2 := canon_fst b j (k + 1)
    have : j ≤ 2 := by
      rcases h with h | h <;> simp only [h] at h1 h2 <;> omega
    revert h hp
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals
      fin_cases k <;> cases e0 : b 0 <;> cases e1 : b 1 <;>
        simp [canon, e0, e1, Owned, inSide]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [canon]

/-- Every first corner is of one of four kinds. -/
theorem canon_cases (j : ℕ) (k : Fin 4) :
    ∃ i ≤ j, canon b j k = (i, 3) ∨ (canon b j k = (i, 2) ∧ (i = 0 ∨ b (i - 1) = false)) ∨
      (canon b j k = (i, 0) ∧ (i = 0 ∨ b (i - 1) = true)) ∨ canon b j k = (0, 1) := by
  induction j generalizing k with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    fin_cases k <;> simp [canon]
  | succ j ih =>
    by_cases hk : canon b (j + 1) k = (j + 1, k)
    · refine ⟨j + 1, le_rfl, ?_⟩
      rw [hk]
      revert hk
      fin_cases k <;> cases e : b j <;> simp [canon, e] <;> intro h <;>
        (have := congrArg Prod.fst h; first
          | (have := (canon_fst b j 0).1; omega) | (have := (canon_fst b j 2).1; omega)
          | (have := (canon_fst b j 3).1; omega))
    · obtain ⟨k', hk'⟩ : ∃ k', canon b (j + 1) k = canon b j k' := by
        revert hk
        fin_cases k <;> cases e : b j <;> simp [canon, e]
      obtain ⟨i, hi, h⟩ := ih k'
      exact ⟨i, by omega, by rw [hk']; exact h⟩

/-- The first corner of a vertex is that of itself. -/
theorem canon_canon_cases {i : ℕ} :
    canon b i 3 = (i, 3) ∧ ((i = 0 ∨ b (i - 1) = false) → canon b i 2 = (i, 2)) ∧
      ((i = 0 ∨ b (i - 1) = true) → canon b i 0 = (i, 0)) := by
  rcases i with _ | i
  · simp [canon_first]
  · simp +contextual [canon_three, canon_succ_two, canon_succ_zero]

/-- The height read from an edge set at the crossed side of each tile. -/
noncomputable def heightOf (b : ℕ → Bool) (E : ℕ → Fin 4 → Prop) : ℕ → Bool
  | 0 => @decide (¬ E 0 1) (Classical.dec _)
  | j + 1 => bif b j then @decide (E (j + 1) 0) (Classical.dec _)
      else @decide (¬ E (j + 1) 1) (Classical.dec _)

/-- The edge set at a crossed side in terms of the height. -/
theorem crossSide_iff_heightOf (E : ℕ → Fin 4 → Prop) (j : ℕ) :
    E (j + 1) (crossSide b (j + 1)) ↔ heightOf b E (j + 1) = b j := by
  cases h : b j <;> simp [crossSide, heightOf, h]

/-- In a matching the two last edges of each tile are those of its height vector. -/
theorem IsMatching.edges {E : ℕ → Fin 4 → Prop} (hE : IsMatching b d E) {i : ℕ} (hi : i < d) :
    (E (i + 1) (crossSide b (i + 1)) → heightOf b E i = b i) ∧
      (E i 2 ↔ heightOf b E i = true ∧ ¬ E (i + 1) (crossSide b (i + 1))) ∧
      (E i 3 ↔ heightOf b E i = false ∧ ¬ E (i + 1) (crossSide b (i + 1))) := by
  obtain ⟨hown, hv⟩ := hE
  have one : ∀ {j k}, j < d → ∀ {v : ℕ × Fin 4}, canon b j k = v →
      ∃! p : ℕ × Fin 4, E p.1 p.2 ∧ Inc b p v := fun {j k} hj {v} e => e ▸ hv j hj k
  have amo : ∀ {v p q}, (∃! p : ℕ × Fin 4, E p.1 p.2 ∧ Inc b p v) → Inc b p v → Inc b q v →
      p ≠ q → E p.1 p.2 → ¬ E q.1 q.2 := fun {v p q} h hp hq hne e1 e2 =>
    hne (h.unique ⟨e1, hp⟩ ⟨e2, hq⟩)
  induction i with
  | zero =>
    obtain ⟨-, c2, c0⟩ := canon_canon_cases (b := b) (i := 0)
    have v1 := one (j := 0) (k := 1) hi (v := (0, 1)) rfl
    have v2 := one hi (c2 (Or.inl rfl))
    have v0 := one hi (c0 (Or.inl rfl))
    have own : ∀ k, Owned b 0 k := fun _ => trivial
    have ownS : ∀ k, k = crossSide b 1 → Owned b 1 k := by
      rintro k rfl
      cases h : b 0 <;> simp [crossSide, Owned, inSide, h]
    have f1 : (E 0 0 ∨ E 0 1) ∧ ¬ (E 0 0 ∧ E 0 1) := by
      refine ⟨?_, fun ⟨a, c⟩ => amo v1 (p := (0, 0)) (q := (0, 1))
        ((inc_first_iff (own 0)).2 (Or.inl rfl)) ((inc_first_iff (own 1)).2 (Or.inr rfl))
        (by simp) a c⟩
      obtain ⟨⟨j, k⟩, ⟨e, hp⟩, -⟩ := v1
      rcases (inc_first_iff (hown j k e).2).1 hp with h | h <;> cases h <;> simp [e]
    have f2 : (E 0 1 ∨ E 0 2 ∨ (b 0 = true ∧ E 1 (crossSide b 1))) ∧ ¬ (E 0 1 ∧ E 0 2) ∧
        (b 0 = true → ¬ (E 0 1 ∧ E 1 (crossSide b 1)) ∧ ¬ (E 0 2 ∧ E 1 (crossSide b 1))) := by
      have hin : ∀ {p : ℕ × Fin 4}, Owned b p.1 p.2 → (p = (0, 1) ∨ p = (0, 2) ∨
          (b 0 = true ∧ p = (0 + 1, 0))) → Inc b p (0, 2) :=
        fun hp => (inc_two_iff (Or.inl rfl) hp).2
      refine ⟨?_, fun ⟨a, c⟩ => amo v2 (p := (0, 1)) (q := (0, 2)) (hin (own 1) (Or.inl rfl))
        (hin (own 2) (Or.inr (Or.inl rfl))) (by simp) a c, fun hb => ?_⟩
      · obtain ⟨⟨j, k⟩, ⟨e, hp⟩, -⟩ := v2
        rcases (inc_two_iff (Or.inl rfl) (hown j k e).2).1 hp with h | h | ⟨hb, h⟩ <;>
          cases h <;> simp_all [crossSide]
      · have o := ownS 0 (by simp [crossSide, hb])
        simp only [crossSide, hb, cond_true]
        exact ⟨fun ⟨a, c⟩ => amo v2 (p := (0, 1)) (q := (1, 0)) (hin (own 1) (Or.inl rfl))
            (hin o (Or.inr (Or.inr ⟨hb, rfl⟩))) (by simp) a c,
          fun ⟨a, c⟩ => amo v2 (p := (0, 2)) (q := (1, 0)) (hin (own 2) (Or.inr (Or.inl rfl)))
            (hin o (Or.inr (Or.inr ⟨hb, rfl⟩))) (by simp) a c⟩
    have f0 : (E 0 0 ∨ E 0 3 ∨ (b 0 = false ∧ E 1 (crossSide b 1))) ∧ ¬ (E 0 0 ∧ E 0 3) ∧
        (b 0 = false → ¬ (E 0 0 ∧ E 1 (crossSide b 1)) ∧ ¬ (E 0 3 ∧ E 1 (crossSide b 1))) := by
      have hin : ∀ {p : ℕ × Fin 4}, Owned b p.1 p.2 → (p = (0, 0) ∨ p = (0, 3) ∨
          (b 0 = false ∧ p = (0 + 1, 1))) → Inc b p (0, 0) :=
        fun hp => (inc_zero_iff (Or.inl rfl) hp).2
      refine ⟨?_, fun ⟨a, c⟩ => amo v0 (p := (0, 0)) (q := (0, 3)) (hin (own 0) (Or.inl rfl))
        (hin (own 3) (Or.inr (Or.inl rfl))) (by simp) a c, fun hb => ?_⟩
      · obtain ⟨⟨j, k⟩, ⟨e, hp⟩, -⟩ := v0
        rcases (inc_zero_iff (Or.inl rfl) (hown j k e).2).1 hp with h | h | ⟨hb, h⟩ <;>
          cases h <;> simp_all [crossSide]
      · have o := ownS 1 (by simp [crossSide, hb])
        simp only [crossSide, hb, cond_false]
        exact ⟨fun ⟨a, c⟩ => amo v0 (p := (0, 0)) (q := (1, 1)) (hin (own 0) (Or.inl rfl))
            (hin o (Or.inr (Or.inr ⟨hb, rfl⟩))) (by simp) a c,
          fun ⟨a, c⟩ => amo v0 (p := (0, 3)) (q := (1, 1)) (hin (own 3) (Or.inr (Or.inl rfl)))
            (hin o (Or.inr (Or.inr ⟨hb, rfl⟩))) (by simp) a c⟩
    have hh : heightOf b E 0 = true ↔ ¬ E 0 1 := by simp [heightOf]
    show (E 1 (crossSide b 1) → _) ∧ (_ ↔ _ ∧ ¬ E 1 (crossSide b 1)) ∧
      (_ ↔ _ ∧ ¬ E 1 (crossSide b 1))
    clear one amo hown hv v0 v1 v2 ownS
    revert f0 f1 f2 hh
    generalize E 0 0 = A0, E 0 1 = A1, E 0 2 = A2, E 0 3 = A3, E 1 (crossSide b 1) = U,
      heightOf b E 0 = w
    intros
    grind
  | succ m ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih (by omega)
    obtain ⟨-, c2, c0⟩ := canon_canon_cases (b := b) (i := m + 1)
    have v3 := one (j := m) (k := 3) (by omega) (canon_three b m)
    have ownS : ∀ j, Owned b (j + 1) (crossSide b (j + 1)) := fun j => by
      cases h : b j <;> simp [crossSide, Owned, inSide, h]
    have own2 : ∀ j, (b j = false ∨ b j = true) → Owned b (j + 1) 2 ∧ Owned b (j + 1) 3 :=
      fun j _ => by cases h : b j <;> simp [Owned, inSide, h]
    have hh := crossSide_iff_heightOf (b := b) E m
    cases hb : b m with
    | false =>
      have v2 := one hi (c2 (Or.inr (by simpa using hb)))
      have hin : ∀ {p : ℕ × Fin 4}, Owned b p.1 p.2 → (p = (m + 1, 1) ∨ p = (m + 1, 2) ∨
          (b (m + 1) = true ∧ p = (m + 1 + 1, 0))) → Inc b p (m + 1, 2) :=
        fun hp => (inc_two_iff (Or.inr (by simpa using hb)) hp).2
      have o1 : Owned b (m + 1) 1 := by simp [Owned, inSide, hb]
      have f2 : (E (m + 1) 1 ∨ E (m + 1) 2 ∨ (b (m + 1) = true ∧ E (m + 2) (crossSide b (m + 2)))) ∧
          ¬ (E (m + 1) 1 ∧ E (m + 1) 2) ∧ (b (m + 1) = true →
            ¬ (E (m + 1) 1 ∧ E (m + 2) (crossSide b (m + 2))) ∧
            ¬ (E (m + 1) 2 ∧ E (m + 2) (crossSide b (m + 2)))) := by
        refine ⟨?_, fun ⟨a, c⟩ => amo v2 (p := (m + 1, 1)) (q := (m + 1, 2)) (hin o1 (Or.inl rfl))
          (hin (own2 m (Or.inl hb)).1 (Or.inr (Or.inl rfl))) (by simp) a c, fun hb' => ?_⟩
        · obtain ⟨⟨j, k⟩, ⟨e, hp⟩, -⟩ := v2
          rcases (inc_two_iff (Or.inr (by simpa using hb)) (hown j k e).2).1 hp with
            h | h | ⟨hb', h⟩ <;> cases h <;> simp_all [crossSide]
        · have o := ownS (m + 1)
          simp only [crossSide, hb', cond_true] at o ⊢
          exact ⟨fun ⟨a, c⟩ => amo v2 (p := (m + 1, 1)) (q := (m + 2, 0)) (hin o1 (Or.inl rfl))
              (hin o (Or.inr (Or.inr ⟨hb', rfl⟩))) (by simp) a c,
            fun ⟨a, c⟩ => amo v2 (p := (m + 1, 2)) (q := (m + 2, 0))
              (hin (own2 m (Or.inl hb)).1 (Or.inr (Or.inl rfl)))
              (hin o (Or.inr (Or.inr ⟨hb', rfl⟩))) (by simp) a c⟩
      have hin3 : ∀ {p : ℕ × Fin 4}, Owned b p.1 p.2 → (p = (m, 2) ∨ p = (m, 3) ∨
          p = (m + 1, 3) ∨ (b (m + 1) = false ∧ p = (m + 2, 1))) → Inc b p (m, 3) :=
        fun hp h => (inc_three_iff hp).2 (h.imp_right (Or.imp_right fun h => Or.inl ⟨hb, h⟩))
      have f3 : (E m 2 ∨ E m 3 ∨ E (m + 1) 3 ∨
          (b (m + 1) = false ∧ E (m + 2) (crossSide b (m + 2)))) ∧
          ¬ (E m 2 ∧ E (m + 1) 3) ∧ ¬ (E m 3 ∧ E (m + 1) 3) ∧
          (b (m + 1) = false → ¬ (E m 2 ∧ E (m + 2) (crossSide b (m + 2))) ∧
            ¬ (E m 3 ∧ E (m + 2) (crossSide b (m + 2))) ∧
            ¬ (E (m + 1) 3 ∧ E (m + 2) (crossSide b (m + 2)))) := by
        have o3 := (own2 m (Or.inl hb)).2
        refine ⟨?_, fun ⟨a, c⟩ => amo v3 (p := (m, 2)) (q := (m + 1, 3))
            (hin3 (hown m 2 a).2 (by simp)) (hin3 o3 (by simp)) (by simp) a c,
          fun ⟨a, c⟩ => amo v3 (p := (m, 3)) (q := (m + 1, 3))
            (hin3 (hown m 3 a).2 (by simp)) (hin3 o3 (by simp)) (by simp) a c, fun hb' => ?_⟩
        · obtain ⟨⟨j, k⟩, ⟨e, hp⟩, -⟩ := v3
          rcases (inc_three_iff (hown j k e).2).1 hp with
            h | h | ⟨-, h | ⟨hb', h⟩⟩ | ⟨hb'', -⟩
          all_goals first | (cases h; simp_all [crossSide]) | simp_all
        · have o := ownS (m + 1)
          simp only [crossSide, hb', cond_false] at o ⊢
          exact ⟨fun ⟨a, c⟩ => amo v3 (p := (m, 2)) (q := (m + 2, 1))
              (hin3 (hown m 2 a).2 (by simp)) (hin3 o (by simp [hb'])) (by simp) a c,
            fun ⟨a, c⟩ => amo v3 (p := (m, 3)) (q := (m + 2, 1))
              (hin3 (hown m 3 a).2 (by simp)) (hin3 o (by simp [hb'])) (by simp) a c,
            fun ⟨a, c⟩ => amo v3 (p := (m + 1, 3)) (q := (m + 2, 1))
              (hin3 o3 (by simp)) (hin3 o (by simp [hb'])) (by simp) a c⟩
      have hc : crossSide b (m + 1) = 1 := by simp [crossSide, hb]
      rw [hc, hb] at hh
      rw [hc] at ih1 ih2 ih3
      rw [hb] at ih1
      show (E (m + 2) (crossSide b (m + 2)) → _) ∧ (_ ↔ _ ∧ ¬ E (m + 2) (crossSide b (m + 2))) ∧
        (_ ↔ _ ∧ ¬ E (m + 2) (crossSide b (m + 2)))
      clear one amo hown hv v2 v3 hin hin3
      revert f2 f3 ih1 ih2 ih3 hh
      generalize E m 2 = A2, E m 3 = A3, E (m + 1) 1 = T, E (m + 1) 2 = B2, E (m + 1) 3 = B3,
        E (m + 2) (crossSide b (m + 2)) = U, heightOf b E m = u, heightOf b E (m + 1) = w
      intros
      grind
    | true =>
      have v0 := one hi (c0 (Or.inr (by simpa using hb)))
      have hin : ∀ {p : ℕ × Fin 4}, Owned b p.1 p.2 → (p = (m + 1, 0) ∨ p = (m + 1, 3) ∨
          (b (m + 1) = false ∧ p = (m + 1 + 1, 1))) → Inc b p (m + 1, 0) :=
        fun hp => (inc_zero_iff (Or.inr (by simpa using hb)) hp).2
      have o0 : Owned b (m + 1) 0 := by simp [Owned, inSide, hb]
      have f0 : (E (m + 1) 0 ∨ E (m + 1) 3 ∨
          (b (m + 1) = false ∧ E (m + 2) (crossSide b (m + 2)))) ∧
          ¬ (E (m + 1) 0 ∧ E (m + 1) 3) ∧ (b (m + 1) = false →
            ¬ (E (m + 1) 0 ∧ E (m + 2) (crossSide b (m + 2))) ∧
            ¬ (E (m + 1) 3 ∧ E (m + 2) (crossSide b (m + 2)))) := by
        refine ⟨?_, fun ⟨a, c⟩ => amo v0 (p := (m + 1, 0)) (q := (m + 1, 3)) (hin o0 (Or.inl rfl))
          (hin (own2 m (Or.inr hb)).2 (Or.inr (Or.inl rfl))) (by simp) a c, fun hb' => ?_⟩
        · obtain ⟨⟨j, k⟩, ⟨e, hp⟩, -⟩ := v0
          rcases (inc_zero_iff (Or.inr (by simpa using hb)) (hown j k e).2).1 hp with
            h | h | ⟨hb', h⟩ <;> cases h <;> simp_all [crossSide]
        · have o := ownS (m + 1)
          simp only [crossSide, hb', cond_false] at o ⊢
          exact ⟨fun ⟨a, c⟩ => amo v0 (p := (m + 1, 0)) (q := (m + 2, 1)) (hin o0 (Or.inl rfl))
              (hin o (Or.inr (Or.inr ⟨hb', rfl⟩))) (by simp) a c,
            fun ⟨a, c⟩ => amo v0 (p := (m + 1, 3)) (q := (m + 2, 1))
              (hin (own2 m (Or.inr hb)).2 (Or.inr (Or.inl rfl)))
              (hin o (Or.inr (Or.inr ⟨hb', rfl⟩))) (by simp) a c⟩
      have hin3 : ∀ {p : ℕ × Fin 4}, Owned b p.1 p.2 → (p = (m, 2) ∨ p = (m, 3) ∨
          p = (m + 1, 2) ∨ (b (m + 1) = true ∧ p = (m + 2, 0))) → Inc b p (m, 3) :=
        fun hp h => (inc_three_iff hp).2 (h.imp_right (Or.imp_right fun h => Or.inr ⟨hb, h⟩))
      have f3 : (E m 2 ∨ E m 3 ∨ E (m + 1) 2 ∨
          (b (m + 1) = true ∧ E (m + 2) (crossSide b (m + 2)))) ∧
          ¬ (E m 2 ∧ E (m + 1) 2) ∧ ¬ (E m 3 ∧ E (m + 1) 2) ∧
          (b (m + 1) = true → ¬ (E m 2 ∧ E (m + 2) (crossSide b (m + 2))) ∧
            ¬ (E m 3 ∧ E (m + 2) (crossSide b (m + 2))) ∧
            ¬ (E (m + 1) 2 ∧ E (m + 2) (crossSide b (m + 2)))) := by
        have o2 := (own2 m (Or.inr hb)).1
        refine ⟨?_, fun ⟨a, c⟩ => amo v3 (p := (m, 2)) (q := (m + 1, 2))
            (hin3 (hown m 2 a).2 (by simp)) (hin3 o2 (by simp)) (by simp) a c,
          fun ⟨a, c⟩ => amo v3 (p := (m, 3)) (q := (m + 1, 2))
            (hin3 (hown m 3 a).2 (by simp)) (hin3 o2 (by simp)) (by simp) a c, fun hb' => ?_⟩
        · obtain ⟨⟨j, k⟩, ⟨e, hp⟩, -⟩ := v3
          rcases (inc_three_iff (hown j k e).2).1 hp with
            h | h | ⟨hb'', -⟩ | ⟨-, h | ⟨hb', h⟩⟩
          all_goals first | (cases h; simp_all [crossSide]) | simp_all
        · have o := ownS (m + 1)
          simp only [crossSide, hb', cond_true] at o ⊢
          exact ⟨fun ⟨a, c⟩ => amo v3 (p := (m, 2)) (q := (m + 2, 0))
              (hin3 (hown m 2 a).2 (by simp)) (hin3 o (by simp [hb'])) (by simp) a c,
            fun ⟨a, c⟩ => amo v3 (p := (m, 3)) (q := (m + 2, 0))
              (hin3 (hown m 3 a).2 (by simp)) (hin3 o (by simp [hb'])) (by simp) a c,
            fun ⟨a, c⟩ => amo v3 (p := (m + 1, 2)) (q := (m + 2, 0))
              (hin3 o2 (by simp)) (hin3 o (by simp [hb'])) (by simp) a c⟩
      have hc : crossSide b (m + 1) = 0 := by simp [crossSide, hb]
      rw [hc, hb] at hh
      rw [hc] at ih1 ih2 ih3
      rw [hb] at ih1
      show (E (m + 2) (crossSide b (m + 2)) → _) ∧ (_ ↔ _ ∧ ¬ E (m + 2) (crossSide b (m + 2))) ∧
        (_ ↔ _ ∧ ¬ E (m + 2) (crossSide b (m + 2)))
      clear one amo hown hv v0 v3 hin hin3
      revert f0 f3 ih1 ih2 ih3 hh
      generalize E m 2 = A2, E m 3 = A3, E (m + 1) 0 = T, E (m + 1) 2 = B2, E (m + 1) 3 = B3,
        E (m + 2) (crossSide b (m + 2)) = U, heightOf b E m = u, heightOf b E (m + 1) = w
      intros
      grind

end Cluster.Snake
