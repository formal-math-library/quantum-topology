import Mathlib.Data.Finset.Max

/-!
# Pairings of the points on three consecutive blocks

Finitely many points lie on three consecutive blocks of a line, for instance on the three sides of a
triangle, and are divided into pairs that do not interleave, no pair lying in one block. Then the
points determine the pairs.

## Main definitions

* `IsThreeBlockPairing`: a division into pairs of this kind.

## Main results

* `IsThreeBlockPairing.eqOn`: two such divisions of the same points are equal.
-/

open Finset

variable {α β : Type*} [LinearOrder β]

/-- The map `p` divides the points `S` into pairs that do not interleave in the order of the places
`k`, and the two points of a pair belong to different blocks. -/
structure IsThreeBlockPairing (S : Finset α) (k : α → β) (b : α → ℕ) (p : α → α) : Prop where
  /-- The partner of a point is one of the points. -/
  mem : ∀ x ∈ S, p x ∈ S
  /-- Partners are partners of each other. -/
  apply_apply : ∀ x ∈ S, p (p x) = x
  /-- Partners are in different blocks. -/
  block_ne : ∀ x ∈ S, b (p x) ≠ b x
  /-- Two pairs do not interleave. -/
  noncrossing : ∀ x ∈ S, ∀ z ∈ S, k x < k z → k z < k (p x) → k x < k (p z) ∧ k (p z) < k (p x)

namespace IsThreeBlockPairing

variable {S : Finset α} {k : α → β} {b : α → ℕ} {p q : α → α}

/-- In each block the points with a partner in the block before it, cyclically, come first. -/
theorem block_before (hp : IsThreeBlockPairing S k b p) (hb : ∀ x ∈ S, b x < 3)
    (hkb : ∀ x ∈ S, ∀ y ∈ S, b x < b y → k x < k y) {x z : α} (hx : x ∈ S) (hz : z ∈ S)
    (hxz : b z = b x) (hlt : k z < k x) (h : b (p x) = (b x + 2) % 3) :
    b (p z) = (b z + 2) % 3 := by
  have mono : ∀ {x y}, x ∈ S → y ∈ S → k x < k y → b x ≤ b y := fun hx hy hlt =>
    not_lt.1 fun hb => lt_asymm hlt (hkb _ hy _ hx hb)
  have hpx := hp.mem x hx
  have hpz := hp.mem z hz
  have h1 := hb x hx
  have h2 := hb _ hpz
  have h3 := hp.block_ne z hz
  by_contra hne
  obtain h0 | h0 : b x = 0 ∨ 0 < b x := Nat.eq_zero_or_pos _
  · have hz1 : b (p z) = 1 := by omega
    have := mono hpx hpz (hp.noncrossing z hz x hx hlt (hkb _ hx _ hpz (by omega))).2
    omega
  · have := hp.noncrossing _ hpx z hz (hkb _ hpx _ hz (by omega)) (by rwa [hp.apply_apply x hx])
    rw [hp.apply_apply x hx] at this
    have h4 := mono hpx hpz this.1
    have h5 := mono hpz hx this.2
    omega

/-- The points of a block with a partner in the block before it are as many as those of that block
with a partner in the block after it. -/
theorem card_add_card (hp : IsThreeBlockPairing S k b p) (hb : ∀ x ∈ S, b x < 3) {i j : ℕ}
    (hi : i < 3) (hj : j = (i + 2) % 3) :
    #{x ∈ S | b x = i ∧ b (p x) = j} + #{x ∈ S | b x = j ∧ b (p x) = (j + 2) % 3} =
      #{x ∈ S | b x = j} := by
  classical
  have h : #{x ∈ S | b x = i ∧ b (p x) = j} = #{x ∈ S | b x = j ∧ b (p x) = i} := by
    refine card_nbij' p p (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_
    all_goals
      have hx' := mem_filter.1 hx
      have := hp.apply_apply x hx'.1
    · exact mem_filter.2 ⟨hp.mem x hx'.1, hx'.2.2, by rw [this, hx'.2.1]⟩
    · exact mem_filter.2 ⟨hp.mem x hx'.1, hx'.2.2, by rw [this, hx'.2.1]⟩
    · exact this
    · exact this
  rw [h, ← card_union_of_disjoint]
  · congr 1
    ext x
    simp only [mem_union, mem_filter]
    constructor
    · tauto
    · rintro ⟨hx, hxj⟩
      have h1 := hb _ (hp.mem x hx)
      have h2 := hp.block_ne x hx
      have : b (p x) = i ∨ b (p x) = (j + 2) % 3 := by omega
      tauto
  · rw [disjoint_filter]
    rintro x - ⟨-, h1⟩ ⟨-, h2⟩
    omega

/-- The block of the partner of a point is the same for all such pairings. -/
theorem block_eq (hp : IsThreeBlockPairing S k b p) (hq : IsThreeBlockPairing S k b q)
    (hk : Set.InjOn k S) (hb : ∀ x ∈ S, b x < 3) (hkb : ∀ x ∈ S, ∀ y ∈ S, b x < b y → k x < k y)
    {x : α} (hx : x ∈ S) : b (p x) = b (q x) := by
  classical
  have hcard : ∀ i < 3, #{x ∈ S | b x = i ∧ b (p x) = (i + 2) % 3} =
      #{x ∈ S | b x = i ∧ b (q x) = (i + 2) % 3} := by
    have p0 := hp.card_add_card hb (i := 0) (by omega) rfl
    have p1 := hp.card_add_card hb (i := 1) (by omega) rfl
    have p2 := hp.card_add_card hb (i := 2) (by omega) rfl
    have q0 := hq.card_add_card hb (i := 0) (by omega) rfl
    have q1 := hq.card_add_card hb (i := 1) (by omega) rfl
    have q2 := hq.card_add_card hb (i := 2) (by omega) rfl
    intro i hi
    simp only [Nat.reduceAdd, Nat.reduceMod] at p0 p1 p2 q0 q1 q2
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals
      simp only [Nat.reduceAdd, Nat.reduceMod]
      omega
  have key : ∀ {p q : α → α}, IsThreeBlockPairing S k b p → IsThreeBlockPairing S k b q →
      #{y ∈ S | b y = b x ∧ b (p y) = (b x + 2) % 3} =
        #{y ∈ S | b y = b x ∧ b (q y) = (b x + 2) % 3} →
      b (p x) = (b x + 2) % 3 → b (q x) = (b x + 2) % 3 := by
    intro p q hp hq hc h
    by_contra hne
    refine (card_lt_card ((ssubset_iff_of_subset fun y hy => ?_).2
      ⟨x, mem_filter.2 ⟨hx, rfl, h⟩, fun hx => hne (mem_filter.1 hx).2.2⟩)).ne hc.symm
    obtain ⟨hy, hyx, hqy⟩ := mem_filter.1 hy
    rcases lt_trichotomy (k x) (k y) with hlt | heq | hlt
    · exact absurd (hq.block_before hb hkb hy hx hyx.symm hlt (by rw [hqy, hyx])) hne
    · exact absurd (hk hx hy heq ▸ hqy) hne
    · exact mem_filter.2 ⟨hy, hyx, by rw [hp.block_before hb hkb hx hy hyx hlt h, hyx]⟩
  have h1 := key hp hq (hcard _ (hb x hx))
  have h2 := key hq hp (hcard _ (hb x hx)).symm
  have h3 := hb _ (hp.mem x hx)
  have h4 := hb _ (hq.mem x hx)
  have h5 := hp.block_ne x hx
  have h6 := hq.block_ne x hx
  have h7 := hb x hx
  omega

/-- **Uniqueness of the pairs.** Two divisions of the points on three consecutive blocks into pairs
that do not interleave and do not lie in one block are equal. -/
theorem eqOn (hp : IsThreeBlockPairing S k b p) (hq : IsThreeBlockPairing S k b q)
    (hk : Set.InjOn k S) (hb : ∀ x ∈ S, b x < 3)
    (hkb : ∀ x ∈ S, ∀ y ∈ S, b x < b y → k x < k y) : Set.EqOn p q S := by
  classical
  -- a pair of two different partners beyond `x` gives another one nearer to them
  have step : ∀ {p q : α → α}, IsThreeBlockPairing S k b p → IsThreeBlockPairing S k b q →
      ∀ x ∈ S, b x < b (p x) → k (p x) < k (q x) →
        ∃ y ∈ S, k x < k y ∧ b y < b (p y) ∧ p y ≠ q y := by
    intro p q hp hq x hx hlt h
    have hpx := hp.mem x hx
    have e : ∀ y ∈ S, b (p y) = b (q y) := fun y hy => hp.block_eq hq hk hb hkb hy
    have h1 := hq.noncrossing x hx _ hpx (hkb _ hx _ hpx hlt) h
    have hy := hq.mem _ hpx
    have hby : b (q (p x)) = b x := by rw [← e _ hpx, hp.apply_apply x hx]
    have h2 := hp.noncrossing x hx _ hy h1.1 (hkb _ hy _ hpx (by omega))
    have hqy : q (q (p x)) = p x := hq.apply_apply _ hpx
    refine ⟨q (p x), hy, h1.1, ?_, fun h => ?_⟩
    · rw [e _ hy, hqy, hby]
      exact hlt
    · rw [h, hqy] at h2
      exact lt_irrefl _ h2.2
  have main : ∀ x ∈ S, b x < b (p x) → p x = q x := by
    by_contra! h
    obtain ⟨x, hx, hmax⟩ := exists_max_image {x ∈ S | b x < b (p x) ∧ p x ≠ q x} k
      (let ⟨x, hx, h⟩ := h; ⟨x, mem_filter.2 ⟨hx, h⟩⟩)
    obtain ⟨hx, hlt, hne⟩ := mem_filter.1 hx
    have e : ∀ y ∈ S, b (p y) = b (q y) := fun y hy => hp.block_eq hq hk hb hkb hy
    have : ∃ y ∈ S, k x < k y ∧ b y < b (p y) ∧ p y ≠ q y := by
      rcases lt_or_gt_of_ne (fun h => hne (hk (hp.mem x hx) (hq.mem x hx) h)) with h | h
      · exact step hp hq x hx hlt h
      · obtain ⟨y, hy, h1, h2, h3⟩ := step hq hp x hx (e x hx ▸ hlt) h
        exact ⟨y, hy, h1, by rwa [e y hy], h3.symm⟩
    obtain ⟨y, hy, h1, h2⟩ := this
    exact absurd (hmax y (mem_filter.2 ⟨hy, h2⟩)) (not_le.2 h1)
  intro x hx
  rcases lt_or_gt_of_ne (hp.block_ne x hx) with h | h
  · have hpx := hp.mem x hx
    have := main _ hpx (by rwa [hp.apply_apply x hx])
    rw [hp.apply_apply x hx] at this
    rw [this, hq.apply_apply _ hpx]
    exact congrArg p this.symm
  · exact main x hx h

end IsThreeBlockPairing
