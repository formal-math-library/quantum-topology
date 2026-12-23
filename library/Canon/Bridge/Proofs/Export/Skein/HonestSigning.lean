import Canon.Bridge.Proofs.Export.Skein.StrandExchange
import Canon.Export.Surface.Signing
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma

/-!
# Signings from dominated signings

Simple positive permutations on the sides of the triangles turn the negative places of a dominated
signing into places without bad corner arcs, but they treat the two sides of an edge by themselves.
There is also a signing with as many negative places on each edge: the signs of parallel strands are
exchanged until no bad arc is left, while each corner keeps enough negative places on the side
before it.

## Main results

* `Export.exists_isColourSigning_of_chain`
-/

open Finset

namespace Export

variable {F E : Type*} {side : F → Fin 3 → E} {c : E → ℕ}

/-- Each place of a side is on an arc at one of its two corners. -/
theorem cornerArcNumber_add (hc : IsCornerColouring side c) (f : F) (k : Fin 3) :
    cornerArcNumber side c f k + cornerArcNumber side c f (k + 2) = c (side f k) := by
  have h1 := hc f k
  have h2 := hc f (k + 1)
  have h3 := hc f (k + 2)
  have e1 : k + 2 + 1 = k := by omega
  have e2 : k + 2 + 2 = k + 1 := by omega
  have e3 : k + 1 + 1 = k + 2 := by omega
  have e4 : k + 1 + 2 = k := by omega
  rw [cornerArcNumber, cornerArcNumber]
  simp only [e1, e2, e3, e4] at h1 h2 h3 ⊢
  obtain ⟨r, hr⟩ := h1.1
  omega

/-- The numbers of arcs at the corner after a side. -/
theorem cornerArcNumber_add_succ (hc : IsCornerColouring side c) (f : F) (k : Fin 3) :
    cornerArcNumber side c f (k + 1) + cornerArcNumber side c f k = c (side f (k + 1)) := by
  have h := cornerArcNumber_add hc f (k + 1)
  rwa [show k + 1 + 2 = k by omega] at h

theorem mem_negativePlaces {N : F → Fin 3 → ℕ → Prop} {f : F} {k : Fin 3} {r : ℕ} :
    r ∈ negativePlaces side c N f k ↔ r < c (side f k) ∧ N f k r := by
  simp only [negativePlaces, mem_filter, mem_range]

/-- The places of a diagram on the sides of the triangles. -/
abbrev SidePlace (side : F → Fin 3 → E) (c : E → ℕ) : Type _ :=
  {p : (F × Fin 3) × ℕ // p.2 < c (side p.1.1 p.1.2)}

instance [Finite F] : Finite (SidePlace side c) :=
  Finite.of_surjective (fun x : Σ σ : F × Fin 3, Fin (c (side σ.1 σ.2)) =>
    (⟨(x.1, x.2), x.2.2⟩ : SidePlace side c)) fun p => ⟨⟨p.1.1, p.1.2, p.2⟩, rfl⟩

namespace SidePlace

/-- The other end of the arc at a place. -/
def turn (hc : IsCornerColouring side c) (p : SidePlace side c) : SidePlace side c :=
  if h : p.1.2 < cornerArcNumber side c p.1.1.1 p.1.1.2 then
    ⟨((p.1.1.1, p.1.1.2 + 1), c (side p.1.1.1 (p.1.1.2 + 1)) - 1 - p.1.2), by
      have := cornerArcNumber_add_succ hc p.1.1.1 p.1.1.2
      dsimp only
      omega⟩
  else ⟨((p.1.1.1, p.1.1.2 + 2), c (side p.1.1.1 p.1.1.2) - 1 - p.1.2), by
      have h1 := cornerArcNumber_add hc p.1.1.1 p.1.1.2
      have h2 := cornerArcNumber_add hc p.1.1.1 (p.1.1.2 + 2)
      have := p.2
      dsimp only
      omega⟩

theorem turn_of_lt (hc : IsCornerColouring side c) {f : F} {k : Fin 3} {q : ℕ}
    (hq : q < c (side f k)) (h : q < cornerArcNumber side c f k) :
    (turn hc ⟨((f, k), q), hq⟩).1 = ((f, k + 1), c (side f (k + 1)) - 1 - q) := by
  rw [turn, dif_pos h]

theorem turn_of_le (hc : IsCornerColouring side c) {f : F} {k : Fin 3} {q : ℕ}
    (hq : q < c (side f k)) (h : cornerArcNumber side c f k ≤ q) :
    (turn hc ⟨((f, k), q), hq⟩).1 = ((f, k + 2), c (side f k) - 1 - q) := by
  rw [turn, dif_neg h.not_gt]

theorem turn_turn (hc : IsCornerColouring side c) (p : SidePlace side c) :
    turn hc (turn hc p) = p := by
  obtain ⟨⟨⟨f, k⟩, q⟩, hq⟩ := p
  dsimp only at hq
  have h1 := cornerArcNumber_add hc f k
  have h2 := cornerArcNumber_add_succ hc f k
  have e1 : k + 2 + 1 = k := by omega
  have e2 : k + 1 + 2 = k := by omega
  obtain h | h := lt_or_ge q (cornerArcNumber side c f k)
  · have ht : turn hc ⟨((f, k), q), hq⟩ = ⟨((f, k + 1), c (side f (k + 1)) - 1 - q), by
      dsimp only; omega⟩ := Subtype.ext (turn_of_lt hc hq h)
    refine Subtype.ext ?_
    rw [ht, turn_of_le hc _ (by omega), e2, Nat.sub_sub_self (by omega)]
  · have h3 := cornerArcNumber_add hc f (k + 2)
    have ht : turn hc ⟨((f, k), q), hq⟩ = ⟨((f, k + 2), c (side f k) - 1 - q), by
      dsimp only; omega⟩ := Subtype.ext (turn_of_le hc hq h)
    refine Subtype.ext ?_
    rw [ht, turn_of_lt hc _ (by omega), e1, Nat.sub_sub_self (by omega)]

open Classical in
/-- The other side of an edge, or the side itself if its edge is on the boundary. -/
noncomputable def opposite (side : F → Fin 3 → E) (σ : F × Fin 3) : F × Fin 3 :=
  if h : ∃ τ : F × Fin 3, τ ≠ σ ∧ side τ.1 τ.2 = side σ.1 σ.2 then h.choose else σ

theorem side_opposite (σ : F × Fin 3) :
    side (opposite side σ).1 (opposite side σ).2 = side σ.1 σ.2 := by
  rw [opposite]
  split_ifs with h
  exacts [h.choose_spec.2, rfl]

theorem opposite_eq
    (hside : ∀ a b d : F × Fin 3, side a.1 a.2 = side b.1 b.2 → side b.1 b.2 = side d.1 d.2 →
      a = b ∨ b = d ∨ a = d) {σ τ : F × Fin 3} (h : τ ≠ σ) (hs : side τ.1 τ.2 = side σ.1 σ.2) :
    opposite side σ = τ := by
  have h' : ∃ τ : F × Fin 3, τ ≠ σ ∧ side τ.1 τ.2 = side σ.1 σ.2 := ⟨τ, h, hs⟩
  rw [opposite, dif_pos h']
  obtain h1 | h1 | h1 := hside h'.choose σ τ h'.choose_spec.2 hs.symm
  exacts [absurd h1 h'.choose_spec.1, absurd h1.symm h, h1]

theorem opposite_opposite
    (hside : ∀ a b d : F × Fin 3, side a.1 a.2 = side b.1 b.2 → side b.1 b.2 = side d.1 d.2 →
      a = b ∨ b = d ∨ a = d) (σ : F × Fin 3) : opposite side (opposite side σ) = σ := by
  by_cases h : opposite side σ = σ
  · rw [h, h]
  · exact opposite_eq hside (Ne.symm h) (side_opposite σ).symm

/-- The place on the other side of the edge. -/
noncomputable def cross (p : SidePlace side c) : SidePlace side c :=
  ⟨(opposite side p.1.1, c (side p.1.1.1 p.1.1.2) - 1 - p.1.2), by
    have := p.2
    dsimp only
    rw [side_opposite (side := side)]
    omega⟩

open Classical in
/-- The places of a diagram in normal position. The sums of the weights compare the negative places
of the last arcs at a corner on the two sides there. -/
noncomputable def strandSystem
    (hside : ∀ a b d : F × Fin 3, side a.1 a.2 = side b.1 b.2 → side b.1 b.2 = side d.1 d.2 →
      a = b ∨ b = d ∨ a = d) (hc : IsCornerColouring side c) :
    StrandSystem (SidePlace side c) (F × Fin 3)
      {i : (F × Fin 3) × ℕ // i.2 ≤ cornerArcNumber side c i.1.1 i.1.2} where
  turn := turn hc
  cross := cross
  side p := p.1.1
  place p := p.1.2
  weight i p := (if p.1.1 = i.1.1 ∧ p.1.2 < i.1.2 then 1 else 0) -
    if p.1.1 = (i.1.1.1, i.1.1.2 + 1) ∧ c (side i.1.1.1 (i.1.1.2 + 1)) ≤ p.1.2 + i.1.2 then 1 else 0
  kind p := if p.1.2 < cornerArcNumber side c p.1.1.1 p.1.1.2 then 1 else 0
  turn_turn := turn_turn hc
  cross_cross p := by
    have := p.2
    refine Subtype.ext (Prod.ext (opposite_opposite hside p.1.1) ?_)
    simp only [cross, side_opposite]
    omega
  side_turn_ne p := by
    obtain ⟨⟨⟨f, k⟩, q⟩, hq⟩ := p
    obtain h | h := lt_or_ge q (cornerArcNumber side c f k)
    · rw [turn_of_lt hc hq h]
      exact fun hk => absurd (congrArg Prod.snd hk) (by dsimp only; omega)
    · rw [turn_of_le hc hq h]
      exact fun hk => absurd (congrArg Prod.snd hk) (by dsimp only; omega)
  side_cross {p q} h := by simp only [cross, h]
  place_cross {p q} h hlt := by
    have := q.2
    simp only [cross, h]
    omega
  place_turn {p q} h h' hlt := by
    obtain ⟨⟨⟨f, k⟩, q⟩, hq⟩ := q
    obtain ⟨⟨σ, p⟩, hp⟩ := p
    obtain rfl : σ = (f, k) := h
    dsimp only at hp hq hlt
    have h1 := cornerArcNumber_add hc f k
    have h2 := cornerArcNumber_add_succ hc f k
    obtain h3 | h3 := lt_or_ge p (cornerArcNumber side c f k) <;>
    obtain h4 | h4 := lt_or_ge q (cornerArcNumber side c f k)
    · rw [turn_of_lt hc hp h3, turn_of_lt hc hq h4]
      dsimp only
      omega
    · rw [turn_of_lt hc hp h3, turn_of_le hc hq h4] at h'
      exact absurd (congrArg Prod.snd h') (by dsimp only; omega)
    · omega
    · rw [turn_of_le hc hp h3, turn_of_le hc hq h4]
      dsimp only
      omega
  weight_turn i p := by
    obtain ⟨⟨⟨f, k⟩, q⟩, hq⟩ := p
    obtain ⟨⟨⟨g, l⟩, t⟩, ht⟩ := i
    dsimp only at hq ht
    by_cases hfg : f = g
    · subst hfg
      have h1 := cornerArcNumber_add hc f k
      have h2 := cornerArcNumber_add_succ hc f k
      have h3 := cornerArcNumber_add_succ hc f (k + 1)
      rw [show k + 1 + 1 = k + 2 by omega] at h3
      have hl : l = k ∨ l = k + 1 ∨ l = k + 2 := by omega
      obtain h | h := lt_or_ge q (cornerArcNumber side c f k)
      · rw [turn_of_lt hc hq h]
        simp only [Prod.mk.injEq, true_and]
        obtain rfl | rfl | rfl := hl
        · split_ifs <;> omega
        · split_ifs <;> omega
        · rw [show k + 2 + 1 = k by omega]
          split_ifs <;> omega
      · rw [turn_of_le hc hq h]
        simp only [Prod.mk.injEq, true_and]
        obtain rfl | rfl | rfl := hl
        · split_ifs <;> omega
        · rw [show k + 1 + 1 = k + 2 by omega]
          split_ifs <;> omega
        · rw [show k + 2 + 1 = k by omega]
          split_ifs <;> omega
    · obtain h | h := lt_or_ge q (cornerArcNumber side c f k)
      · rw [turn_of_lt hc hq h]
        simp [hfg]
      · rw [turn_of_le hc hq h]
        simp [hfg]
  weight_le {p q} i h hlt := by
    rw [h]
    refine sub_le_sub ?_ ?_
    · split_ifs with h1 h2
      exacts [le_rfl, absurd ⟨h1.1, hlt.trans h1.2⟩ h2, zero_le_one, le_rfl]
    · split_ifs with h1 h2
      exacts [le_rfl, absurd ⟨h1.1, by omega⟩ h2, zero_le_one, le_rfl]
  weight_le_add_one {p q} i h := by
    rw [h]
    by_cases hq : q.1.1 = i.1.1
    · have h1 : q.1.1 ≠ (i.1.1.1, i.1.1.2 + 1) := fun h1 =>
        absurd (congrArg Prod.snd (hq.symm.trans h1)) (by dsimp only; omega)
      simp only [h1, false_and, if_false]
      split_ifs <;> omega
    · simp only [hq, false_and, if_false]
      split_ifs <;> omega
  kind_le {p q} h hlt := by
    rw [h]
    split_ifs <;> omega
  kind_eq_iff {p q} h := by
    obtain ⟨⟨⟨f, k⟩, q⟩, hq⟩ := q
    obtain ⟨⟨σ, p⟩, hp⟩ := p
    obtain rfl : σ = (f, k) := h
    obtain h3 | h3 := lt_or_ge p (cornerArcNumber side c f k) <;>
    obtain h4 | h4 := lt_or_ge q (cornerArcNumber side c f k)
    · rw [turn_of_lt hc hp h3, turn_of_lt hc hq h4, if_pos h3, if_pos h4]
      exact iff_of_true rfl rfl
    · rw [turn_of_lt hc hp h3, turn_of_le hc hq h4, if_pos h3, if_neg h4.not_gt]
      exact iff_of_false one_ne_zero fun h5 =>
        absurd (congrArg Prod.snd h5) (by dsimp only; omega)
    · rw [turn_of_le hc hp h3, turn_of_lt hc hq h4, if_neg h3.not_gt, if_pos h4]
      exact iff_of_false zero_ne_one fun h5 =>
        absurd (congrArg Prod.snd h5) (by dsimp only; omega)
    · rw [turn_of_le hc hp h3, turn_of_le hc hq h4, if_neg h3.not_gt, if_neg h4.not_gt]
      exact iff_of_true rfl rfl

open Classical in
/-- A sum over the negative places of a side. -/
theorem sum_side_eq {N : F → Fin 3 → ℕ → Prop} {A : Finset (SidePlace side c)}
    (hA : ∀ p, p ∈ A ↔ N p.1.1.1 p.1.1.2 p.1.2) (f : F) (k : Fin 3) (g : ℕ → ℤ) :
    ∑ p ∈ A, (if p.1.1 = (f, k) then g p.1.2 else 0) = ∑ r ∈ negativePlaces side c N f k, g r := by
  rw [← sum_filter]
  refine sum_nbij (fun p => p.1.2) (fun p hp => ?_) (fun p hp q hq h => ?_) (fun r hr => ?_)
    fun _ _ => rfl
  · obtain ⟨⟨σ, r⟩, hr⟩ := p
    obtain ⟨hp, rfl : σ = (f, k)⟩ := mem_filter.mp hp
    exact mem_negativePlaces.mpr ⟨hr, (hA _).mp hp⟩
  · exact Subtype.ext (Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) h)
  · obtain ⟨hr, hN⟩ := mem_negativePlaces.mp hr
    exact ⟨⟨((f, k), r), hr⟩, mem_filter.mpr ⟨(hA _).mpr hN, rfl⟩, rfl⟩

end SidePlace

/-- A sum of values that increase along a side does not get smaller under a simple positive
permutation. -/
theorem IsSimplePositiveMove.sum_le {n : ℕ} {A B : Finset ℕ} (h : IsSimplePositiveMove n A B)
    {g : ℕ → ℤ} (hg : Monotone g) : ∑ r ∈ A, g r ≤ ∑ r ∈ B, g r := by
  obtain ⟨p, -, hp, hp', rfl⟩ := h
  rw [StrandSystem.sum_insert_erase g hp' hp]
  linarith [hg p.le_succ]

/-- A sum of values that increase along a side does not get smaller under simple positive
permutations. -/
theorem sum_le_of_reflTransGen {n : ℕ} {A B : Finset ℕ}
    (h : Relation.ReflTransGen (IsSimplePositiveMove n) A B) {g : ℕ → ℤ} (hg : Monotone g) :
    ∑ r ∈ A, g r ≤ ∑ r ∈ B, g r := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans (h.sum_le hg)

/-- At a corner without bad arcs, the last arcs have at least as many negative places on the side
before the corner as on the side after it. -/
theorem HasNoBadCorner.sum_le {N : F → Fin 3 → ℕ → Prop} (hN : HasNoBadCorner side c N)
    (hc : IsCornerColouring side c) (f : F) (k : Fin 3) {t : ℕ}
    (ht : t ≤ cornerArcNumber side c f k) :
    ∑ r ∈ negativePlaces side c N f (k + 1), (if c (side f (k + 1)) ≤ r + t then (1 : ℤ) else 0) ≤
      ∑ r ∈ negativePlaces side c N f k, if r < t then 1 else 0 := by
  have h1 := cornerArcNumber_add hc f k
  have h2 := cornerArcNumber_add_succ hc f k
  rw [sum_boole, sum_boole, Nat.cast_le]
  refine card_le_card_of_injOn (fun r => c (side f (k + 1)) - 1 - r) (fun r hr => ?_)
    fun r hr s hs h => ?_
  · obtain ⟨hr, hr'⟩ := mem_filter.mp hr
    obtain ⟨hr, hr''⟩ := mem_negativePlaces.mp hr
    simp only [coe_filter, Set.mem_ofPred_eq, mem_negativePlaces]
    refine ⟨⟨by omega, hN f k _ (by omega) ?_⟩, by omega⟩
    rwa [Nat.sub_sub_self (by omega)]
  · have hr := (mem_negativePlaces.mp (mem_filter.mp hr).1).1
    have hs := (mem_negativePlaces.mp (mem_filter.mp hs).1).1
    dsimp only at h
    omega

namespace SidePlace

variable
  {hside : ∀ a b d : F × Fin 3, side a.1 a.2 = side b.1 b.2 → side b.1 b.2 = side d.1 d.2 →
    a = b ∨ b = d ∨ a = d} {hc : IsCornerColouring side c} {N N' : F → Fin 3 → ℕ → Prop}
  {A : Finset (SidePlace side c)}

/-- A sum of weights compares the negative places of the last arcs at a corner. -/
theorem sum_weight_eq (hA : ∀ p, p ∈ A ↔ N p.1.1.1 p.1.1.2 p.1.2)
    (i : {i : (F × Fin 3) × ℕ // i.2 ≤ cornerArcNumber side c i.1.1 i.1.2}) :
    ∑ p ∈ A, (strandSystem hside hc).weight i p =
      ∑ r ∈ negativePlaces side c N i.1.1.1 i.1.1.2, (if r < i.1.2 then 1 else 0) -
        ∑ r ∈ negativePlaces side c N i.1.1.1 (i.1.1.2 + 1),
          if c (side i.1.1.1 (i.1.1.2 + 1)) ≤ r + i.1.2 then 1 else 0 := by
  simp only [strandSystem, ite_and, sum_sub_distrib]
  exact congrArg₂ _ (sum_side_eq hA _ _ fun r => if r < i.1.2 then 1 else 0)
    (sum_side_eq hA _ _ fun r => if c (side i.1.1.1 (i.1.1.2 + 1)) ≤ r + i.1.2 then 1 else 0)

/-- On an edge with a single side there are no negative places. -/
theorem opposite_ne (hP : IsPositiveOnBoundary side c N) {f : F} {k : Fin 3} {q : ℕ}
    (hq : q < c (side f k)) (hN : N f k q)
    (hside : ∀ a b d : F × Fin 3, side a.1 a.2 = side b.1 b.2 → side b.1 b.2 = side d.1 d.2 →
      a = b ∨ b = d ∨ a = d) : opposite side (f, k) ≠ (f, k) := by
  intro h
  refine hP f k (fun g l hgl => ?_) q hq hN
  by_contra hn
  have h1 : (g, l) ≠ (f, k) := fun h2 => hn (Prod.mk.inj h2)
  exact h1 ((opposite_eq hside h1 hgl).symm.trans h)

open Classical in
/-- The negative places of a state that simple positive permutations turn into places without bad
corner arcs are steady. -/
theorem isSteady (hA : ∀ p, p ∈ A ↔ N p.1.1.1 p.1.1.2 p.1.2) (hE : IsEdgeCompatible side c N)
    (hP : IsPositiveOnBoundary side c N) (hN' : HasNoBadCorner side c N')
    (hle : ∀ f k, Relation.ReflTransGen (IsSimplePositiveMove (c (side f k)))
      (negativePlaces side c N f k) (negativePlaces side c N' f k)) :
    (strandSystem hside hc).IsSteady (fun σ => (negativePlaces side c N σ.1 σ.2).card) A where
  cross_mem_iff p := by
    obtain ⟨⟨⟨f, k⟩, q⟩, hq⟩ := p
    rw [hA, hA]
    change N (opposite side (f, k)).1 (opposite side (f, k)).2 (c (side f k) - 1 - q) ↔ N f k q
    by_cases h : opposite side (f, k) = (f, k)
    · dsimp only at hq
      rw [h]
      exact iff_of_false (fun hN => opposite_ne hP (by dsimp only; omega) hN hside h)
        fun hN => opposite_ne hP hq hN hside h
    · exact (hE f k _ _ (side_opposite (f, k)).symm (Ne.symm h) q hq).symm
  side_cross_ne {p} hp := by
    obtain ⟨⟨⟨f, k⟩, q⟩, hq⟩ := p
    exact opposite_ne hP hq ((hA _).mp hp) hside
  sum_weight i := by
    rw [sum_weight_eq hA, sub_nonneg]
    refine le_trans ?_ ((hN'.sum_le hc i.1.1.1 i.1.1.2 i.2).trans ?_)
    · exact sum_le_of_reflTransGen (hle _ _) fun r s h => by
        split_ifs <;> omega
    · have := sum_le_of_reflTransGen (hle i.1.1.1 i.1.1.2)
        (g := fun r => -if r < i.1.2 then 1 else 0) fun r s h => by
          dsimp only
          split_ifs <;> omega
      simpa only [sum_neg_distrib, neg_le_neg_iff] using this
  sum_side σ := by
    exact (sum_side_eq hA σ.1 σ.2 fun _ => 1).trans (by simp)

open Classical in
/-- The sum of the weights at a corner changes by the signs of the next arc. -/
theorem sum_weight_succ {f : F} {k : Fin 3} {t : ℕ} (ht : t < c (side f k))
    (ht' : t < c (side f (k + 1))) :
    ∑ r ∈ negativePlaces side c N f k, (if r < t + 1 then (1 : ℤ) else 0) -
        ∑ r ∈ negativePlaces side c N f (k + 1),
          (if c (side f (k + 1)) ≤ r + (t + 1) then 1 else 0) =
      ∑ r ∈ negativePlaces side c N f k, (if r < t then 1 else 0) -
        ∑ r ∈ negativePlaces side c N f (k + 1), (if c (side f (k + 1)) ≤ r + t then 1 else 0) +
      ((if N f k t then 1 else 0) - if N f (k + 1) (c (side f (k + 1)) - 1 - t) then 1 else 0) := by
  have h1 : ∀ r, (if r < t + 1 then (1 : ℤ) else 0) =
      (if r < t then 1 else 0) + if r = t then 1 else 0 := fun r => by
    split_ifs <;> omega
  have h2 : ∀ r, (if c (side f (k + 1)) ≤ r + (t + 1) then (1 : ℤ) else 0) =
      (if c (side f (k + 1)) ≤ r + t then 1 else 0) +
        if r = c (side f (k + 1)) - 1 - t then 1 else 0 := fun r => by
    split_ifs <;> omega
  rw [sum_congr rfl fun r _ => h1 r, sum_congr rfl fun r _ => h2 r, sum_add_distrib,
    sum_add_distrib, sum_ite_eq', sum_ite_eq']
  have h3 : c (side f (k + 1)) - 1 - t < c (side f (k + 1)) := by omega
  simp only [mem_negativePlaces, ht, h3, true_and]
  ring

open Classical in
/-- Steady negative places without defects have no bad corner arcs. -/
theorem hasNoBadCorner {m : F × Fin 3 → ℤ} (hA : ∀ p, p ∈ A ↔ N p.1.1.1 p.1.1.2 p.1.2)
    (h : (strandSystem hside hc).IsSteady m A)
    (hd : ∀ x y, ¬ (strandSystem hside hc).IsDefect A x y) : HasNoBadCorner side c N := by
  intro f k j hj hN
  by_contra hN'
  have h1 := cornerArcNumber_add hc f k
  have h2 := cornerArcNumber_add_succ hc f k
  let D : ℕ → ℤ := fun t =>
    ∑ r ∈ negativePlaces side c N f k, (if r < t then (1 : ℤ) else 0) -
      ∑ r ∈ negativePlaces side c N f (k + 1), if c (side f (k + 1)) ≤ r + t then 1 else 0
  have hD : ∀ t (ht : t ≤ cornerArcNumber side c f k),
      ∑ p ∈ A, (strandSystem hside hc).weight ⟨((f, k), t), ht⟩ p = D t := fun t ht =>
    sum_weight_eq hA _
  have hD' : ∀ t ≤ cornerArcNumber side c f k, 0 ≤ D t := fun t ht => hD t ht ▸ h.sum_weight _
  have hs : ∀ t < cornerArcNumber side c f k, D (t + 1) = D t +
      ((if N f k t then 1 else 0) -
        if N f (k + 1) (c (side f (k + 1)) - 1 - t) then 1 else 0) := fun t ht =>
    sum_weight_succ (by omega) (by omega)
  have hD0 : D 0 = 0 := by
    have h3 : ∀ r ∈ negativePlaces side c N f (k + 1), (if c (side f (k + 1)) ≤ r + 0 then (1 : ℤ)
        else 0) = 0 := fun r hr => if_neg (mem_negativePlaces.mp hr).1.not_ge
    simp only [D, sum_congr rfl h3, not_lt_zero, if_false, sum_const_zero, sub_zero]
  have hDj : 0 < D j := by
    have h3 := hs j hj
    have h4 := hD' (j + 1) hj
    rw [if_neg hN', if_pos hN] at h3
    omega
  obtain ⟨i, hij, hi, hit⟩ : ∃ i < j, D i = 0 ∧ ∀ t, i < t → t ≤ j → 0 < D t := by
    have h3 : D (Nat.findGreatest (fun t => D t = 0) j) = 0 :=
      Nat.findGreatest_spec (P := fun t => D t = 0) j.zero_le hD0
    refine ⟨_, (Nat.findGreatest_le j).lt_of_ne fun h4 => ?_, h3, fun t ht htj => ?_⟩
    · rw [h4] at h3
      omega
    · exact (hD' t (by omega)).lt_of_ne' (Nat.findGreatest_is_greatest ht htj)
  have hNi : N f k i ∧ ¬ N f (k + 1) (c (side f (k + 1)) - 1 - i) := by
    have h3 := hs i (by omega)
    have h4 := hit (i + 1) i.lt_succ_self hij
    rw [h3, hi] at h4
    split_ifs at h4 with h5 h6
    all_goals first | omega | exact ⟨h5, h6⟩
  have ht : ∀ t (ht : t < cornerArcNumber side c f k),
      (turn hc ⟨((f, k + 1), c (side f (k + 1)) - 1 - t), by dsimp only; omega⟩).1 = ((f, k), t) :=
    fun t ht => by
      rw [turn_of_le hc _ (by omega), show k + 1 + 2 = k by omega, Nat.sub_sub_self (by omega)]
  refine hd ⟨((f, k + 1), c (side f (k + 1)) - 1 - i), by dsimp only; omega⟩
    ⟨((f, k + 1), c (side f (k + 1)) - 1 - j), by dsimp only; omega⟩
    ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg Prod.fst (ht i (by omega))).trans (congrArg Prod.fst (ht j hj)).symm
  · change c (side f (k + 1)) - 1 - j < c (side f (k + 1)) - 1 - i
    omega
  · exact fun h3 => hNi.2 ((hA _).mp h3)
  · exact (hA _).mpr hN
  · refine (hA _).mpr ?_
    change N (turn hc _).1.1.1 (turn hc _).1.1.2 (turn hc _).1.2
    rw [ht i (by omega)]
    exact hNi.1
  · refine fun h3 => hN' ?_
    have h4 : N (turn hc _).1.1.1 (turn hc _).1.1.2 (turn hc _).1.2 := (hA _).mp h3
    rwa [ht j hj] at h4
  · rintro ⟨⟨⟨g, l⟩, t⟩, hta⟩ hlt
    simp only [strandSystem] at hlt
    dsimp only at hta
    by_cases hgl : f = g ∧ k = l
    · obtain ⟨rfl, rfl⟩ := hgl
      rw [hD]
      have hk : ¬ k + 1 = k := by omega
      simp only [Prod.mk.injEq, hk, and_false, false_and, if_false, true_and] at hlt
      refine hit t ?_ ?_ <;> split_ifs at hlt <;> omega
    · have hk : ¬ (f = g ∧ k + 1 = l + 1) := fun h3 => hgl ⟨h3.1, by omega⟩
      have h3 : ¬ ((f = g ∧ k + 1 = l) ∧ c (side f (k + 1)) - 1 - j < t) := by
        rintro ⟨⟨rfl, rfl⟩, h3⟩
        omega
      simp only [Prod.mk.injEq, hk, h3, false_and, if_false] at hlt
      split_ifs at hlt <;> omega

end SidePlace

/-- Dominated signings can be exchanged for signings with as many negative places on each side. -/
theorem exists_isColourSigning_of_chain [Finite F] {N N' : F → Fin 3 → ℕ → Prop}
    (hside : ∀ a b d : F × Fin 3, side a.1 a.2 = side b.1 b.2 → side b.1 b.2 = side d.1 d.2 →
      a = b ∨ b = d ∨ a = d)
    (hc : IsCornerColouring side c) (hE : IsEdgeCompatible side c N)
    (hP : IsPositiveOnBoundary side c N) (hN' : HasNoBadCorner side c N')
    (hle : ∀ f k, Relation.ReflTransGen (IsSimplePositiveMove (c (side f k)))
      (negativePlaces side c N f k) (negativePlaces side c N' f k)) :
    ∃ N'' : F → Fin 3 → ℕ → Prop, IsColourSigning side c N'' ∧ IsPositiveOnBoundary side c N'' ∧
      ∀ f k, (negativePlaces side c N'' f k).card = (negativePlaces side c N f k).card := by
  classical
  have := Fintype.ofFinite (SidePlace side c)
  obtain ⟨B, hB, hd⟩ := StrandSystem.exists_isSteady_forall_not_isDefect
    (SidePlace.isSteady (hside := hside) (hc := hc) (N := N)
      (A := univ.filter fun p => N p.1.1.1 p.1.1.2 p.1.2) (by simp) hE hP hN' hle)
  refine ⟨fun f k q => ∃ h : q < c (side f k), ⟨((f, k), q), h⟩ ∈ B,
    ⟨hc, fun f k g l hs hne q hq => ?_,
      SidePlace.hasNoBadCorner (fun p => ⟨fun h => ⟨p.2, h⟩, fun h => h.2⟩) hB hd⟩,
    fun f k hb q hq ⟨_, h⟩ => ?_, fun f k => ?_⟩
  · have h1 : (SidePlace.strandSystem hside hc).cross ⟨((f, k), q), hq⟩ =
        ⟨((g, l), c (side f k) - 1 - q), by dsimp only; rw [← hs]; omega⟩ :=
      Subtype.ext (Prod.ext (SidePlace.opposite_eq hside hne.symm hs.symm) rfl)
    have h := hB.cross_mem_iff ⟨((f, k), q), hq⟩
    rw [h1] at h
    exact ⟨fun h2 => ⟨_, h.mpr h2.2⟩, fun h2 => ⟨hq, h.mp h2.2⟩⟩
  · exact hB.side_cross_ne h (Prod.ext_iff.mpr (hb _ _ (SidePlace.side_opposite (f, k))))
  · have h1 := SidePlace.sum_side_eq
      (N := fun f k q => ∃ h : q < c (side f k), ⟨((f, k), q), h⟩ ∈ B)
      (fun p => ⟨fun h => ⟨p.2, h⟩, fun h => h.2⟩) f k fun _ => 1
    simpa using h1.symm.trans (hB.sum_side (f, k))

end Export
