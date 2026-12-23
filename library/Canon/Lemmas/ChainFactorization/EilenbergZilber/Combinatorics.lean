/-
The boundary of a signed sum over shuffles.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# The boundary of a sum over shuffles

A shuffle is the set of steps of a lattice path in the first direction.  In the boundary of the
signed sum over shuffles the faces at corners cancel in pairs and the others give the shuffles of
the faces of the two factors.

## Main results

* `ChainFactorization.EilenbergZilber.EZ.shuffle_boundary`: the boundary identity.
-/

namespace ChainFactorization.EilenbergZilber

open Finset

namespace EZ

/-- The level `#{x ∈ S | x < k}` of the vertex `k` of the lattice path with horizontal steps `S`. -/
def lv (S : Finset ℕ) (k : ℕ) : ℕ := (S.filter (· < k)).card

/-- `x ↦ x` below `i`, `x ↦ x + 1` from `i` on. -/
def skp (i x : ℕ) : ℕ := if x < i then x else x + 1

/-- `x ↦ x` below `r`, `x ↦ x - 1` from `r` on. -/
def unskp (r x : ℕ) : ℕ := if x < r then x else x - 1

/-- The sign of the `(p, q)`-shuffle with horizontal steps `S`. -/
def sgn (p : ℕ) (S : Finset ℕ) : ℤ := (-1) ^ (∑ x ∈ S, x + ∑ m ∈ range p, m)

/-- Powers of minus one depend on the parity only. -/
theorem negpow {a b : ℕ} (h : a % 2 = b % 2) : (-1 : ℤ) ^ a = (-1) ^ b := by
  rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

/-- The level grows by one at a member. -/
theorem lv_succ (S : Finset ℕ) (k : ℕ) : lv S (k + 1) = lv S k + if k ∈ S then 1 else 0 := by
  unfold lv
  have e : S.filter (· < k + 1) = S.filter (· < k) ∪ S.filter (· = k) := by
    ext x; by_cases hx : x ∈ S <;> simp [hx] <;> omega
  rw [e, card_union_of_disjoint (disjoint_filter.2 fun x _ h1 h2 => by omega), filter_eq' S k]
  split_ifs <;> simp

/-- The level is monotone. -/
theorem lv_mono (S : Finset ℕ) : Monotone (lv S) := fun a b h =>
  card_le_card fun x hx => by simp only [mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩

/-- The level grows at most at unit speed. -/
theorem lv_le_add (S : Finset ℕ) {x y : ℕ} (h : x ≤ y) : lv S y ≤ lv S x + (y - x) := by
  induction y, h using Nat.le_induction with
  | base => simp
  | succ y hy ih => rw [lv_succ]; split_ifs <;> omega

/-- The level is at most the vertex. -/
theorem lv_le (S : Finset ℕ) (k : ℕ) : lv S k ≤ k := by
  have h0 : lv S 0 = 0 := by simp [lv]
  have := lv_le_add S (Nat.zero_le k); omega

/-- The level is at most the number of members. -/
theorem lv_le_card (S : Finset ℕ) (k : ℕ) : lv S k ≤ S.card := card_le_card (filter_subset _ _)

/-- Beyond the set the level is its size. -/
theorem lv_of_subset {S : Finset ℕ} {n k : ℕ} (h : S ⊆ range n) (hk : n ≤ k) : lv S k = S.card := by
  unfold lv; congr 1; ext x; simp only [mem_filter, and_iff_left_iff_imp]
  intro hx; have := mem_range.1 (h hx); omega

/-- The level of a set moved past a skipped step. -/
theorem lv_image_skp (S : Finset ℕ) (r y : ℕ) :
    lv (S.image (skp r)) y = lv S (if y ≤ r then y else y - 1) := by
  unfold lv
  rw [filter_image,
    card_image_of_injective _ (fun a b h => by unfold skp at h; split_ifs at h <;> omega)]
  congr 1
  exact filter_congr fun x _ => by simp only [skp]; split_ifs <;> omega

/-- A skipped step is no value. -/
theorem skp_ne (r x : ℕ) : skp r x ≠ r := by unfold skp; split_ifs <;> omega

/-- The level after inserting the skipped step. -/
theorem lv_insert_image_skp (S : Finset ℕ) (r y : ℕ) :
    lv (insert r (S.image (skp r))) y =
      lv S (if y ≤ r then y else y - 1) + if r < y then 1 else 0 := by
  rw [← lv_image_skp]; unfold lv
  rw [filter_insert]; split_ifs with h
  · rw [card_insert_of_notMem]; simp [skp_ne]
  · rfl

/-- Rank: `k ↦ lv S k` enumerates `S` as `0, …, #S - 1`. -/
theorem sum_lv {G : Type*} [AddCommMonoid G] (S : Finset ℕ) (H : ℕ → G) :
    ∑ k ∈ S, H (lv S k) = ∑ j ∈ range S.card, H j := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert M T hM ih =>
    have hMT : M ∉ T := fun h => lt_irrefl _ (hM M h)
    rw [sum_insert hMT, card_insert_of_notMem hMT, sum_range_succ, add_comm]
    have e1 : lv (insert M T) M = T.card := by
      unfold lv; congr 1; ext x; simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨h | h, h'⟩ <;> [omega; exact h]
      · intro h; exact ⟨Or.inr h, hM x h⟩
    rw [e1, ← ih]; congr 1
    refine sum_congr rfl fun k hk => ?_
    congr 1; unfold lv; congr 1; ext x; simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨h | h, h'⟩
      · have := hM k hk; omega
      · exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨Or.inr h, h'⟩

/-- Removing undoes skipping. -/
theorem unskp_skp (r x : ℕ) : unskp r (skp r x) = x := by unfold unskp skp; split_ifs <;> omega

/-- Skipping undoes removing, away from the step. -/
theorem skp_unskp {r x : ℕ} (h : x ≠ r) : skp r (unskp r x) = x := by
  unfold unskp skp; split_ifs <;> omega

/-- Skipping is injective. -/
theorem skp_injective (r : ℕ) : Function.Injective (skp r) := fun a b h => by
  rw [← unskp_skp r a, h, unskp_skp]

/-- Removing undoes skipping on sets. -/
theorem image_unskp_image_skp (T : Finset ℕ) (r : ℕ) : (T.image (skp r)).image (unskp r) = T := by
  rw [image_image]; conv_rhs => rw [← image_id (s := T)]
  exact image_congr fun x _ => unskp_skp r x

/-- Skipping undoes removing on sets, apart from the step. -/
theorem image_skp_image_unskp (S : Finset ℕ) (r : ℕ) :
    ((S.erase r).image (unskp r)).image (skp r) = S.erase r := by
  rw [image_image]; conv_rhs => rw [← image_id (s := S.erase r)]
  exact image_congr fun x hx => skp_unskp (ne_of_mem_erase hx)

/-- The sum of a set moved past a skipped step. -/
theorem sum_skp (S : Finset ℕ) (r : ℕ) :
    ∑ y ∈ S, skp r y = ∑ y ∈ S, y + (S.card - lv S r) := by
  have e : ∀ y ∈ S, skp r y = y + if y < r then 0 else 1 := fun y _ => by
    unfold skp; split_ifs <;> rfl
  rw [sum_congr rfl e, sum_add_distrib]
  congr 1
  have h1 := card_filter_add_card_filter_not (s := S) (fun y => y < r)
  rw [sum_ite, sum_const_zero, sum_const, smul_eq_mul, mul_one, zero_add]
  unfold lv; omega

/-- The levels of a set and of its complement add up to the vertex. -/
theorem lv_compl (S : Finset ℕ) {n : ℕ} : ∀ k ≤ n, lv (range n \ S) k + lv S k = k := by
  intro k hk
  induction k with
  | zero => simp [lv]
  | succ k ih =>
    rw [lv_succ, lv_succ]
    have := ih (by omega)
    have hm : k ∈ range n \ S ↔ k ∉ S := by
      simp only [mem_sdiff, mem_range]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    by_cases h : k ∈ S
    · rw [if_pos h, if_neg (by rw [hm]; exact not_not.2 h)]; omega
    · rw [if_neg h, if_pos (hm.2 h)]; omega

/-- Membership in a swapped set. -/
theorem mem_image_swap (S : Finset ℕ) (a b y : ℕ) :
    y ∈ S.image (Equiv.swap a b) ↔ Equiv.swap a b y ∈ S := by
  constructor
  · rintro h
    obtain ⟨z, hz, rfl⟩ := mem_image.1 h
    rwa [Equiv.swap_apply_self]
  · intro h; exact mem_image.2 ⟨_, h, Equiv.swap_apply_self _ _ _⟩

/-- A swap of neighbours changes no other level. -/
theorem lv_image_swap (S : Finset ℕ) {i y : ℕ} (hi : 1 ≤ i) (hy : y ≠ i) :
    lv (S.image (Equiv.swap (i - 1) i)) y = lv S y := by
  unfold lv
  rw [filter_image, card_image_of_injective _ (Equiv.injective _)]
  congr 1
  exact filter_congr fun x _ => by rw [Equiv.swap_apply_def]; split_ifs <;> omega

/-- A swap changes the sum by the difference. -/
theorem sum_image_swap (S : Finset ℕ) {a b : ℕ} (ha : a ∈ S) (hb : b ∉ S) :
    ∑ x ∈ S.image (Equiv.swap a b), x + a = ∑ x ∈ S, x + b := by
  rw [sum_image fun x _ y _ h => (Equiv.injective _) h]
  conv_lhs => rw [← insert_erase ha]
  conv_rhs => rw [← insert_erase ha]
  rw [sum_insert (notMem_erase a S), sum_insert (notMem_erase a S), Equiv.swap_apply_left,
    sum_congr rfl fun x hx => Equiv.swap_apply_of_ne_of_ne (ne_of_mem_erase hx)
      (by rintro rfl; exact hb (mem_of_mem_erase hx))]
  omega

/-- All faces of all `(p, q)`-shuffles of total degree `n + 1`. -/
def P (n p : ℕ) : Finset (Finset ℕ × ℕ) := (range (n + 1)).powersetCard p ×ˢ range (n + 2)

/-- A face at a corner of the lattice path. -/
def isC (n : ℕ) (x : Finset ℕ × ℕ) : Prop := 1 ≤ x.2 ∧ x.2 ≤ n ∧ (x.2 - 1 ∈ x.1 ↔ x.2 ∉ x.1)

/-- A face inside a horizontal run. -/
def isH (n : ℕ) (x : Finset ℕ × ℕ) : Prop := x.2 - 1 ∈ x.1 ∧ (x.2 = n + 1 ∨ x.2 ∈ x.1)

/-- A face inside a vertical run. -/
def isV (n : ℕ) (x : Finset ℕ × ℕ) : Prop := x.2 - 1 ∉ x.1 ∧ (x.2 = n + 1 ∨ x.2 ∉ x.1)

instance (n : ℕ) : DecidablePred (isC n) := fun _ => by unfold isC; infer_instance
instance (n : ℕ) : DecidablePred (isH n) := fun _ => by unfold isH; infer_instance
instance (n : ℕ) : DecidablePred (isV n) := fun _ => by unfold isV; infer_instance

section Core

variable {G : Type*} [AddCommGroup G]

/-- The term of face `i` of the shuffle `S` in the boundary of the shuffle sum. -/
def w (p : ℕ) (F : (ℕ → ℕ) → (ℕ → ℕ) → G) (x : Finset ℕ × ℕ) : G :=
  (sgn p x.1 * (-1) ^ x.2) •
    F (fun y => lv x.1 (skp x.2 y)) (fun y => skp x.2 y - lv x.1 (skp x.2 y))

/-- The first-factor face index of a horizontal face. -/
def jH (x : Finset ℕ × ℕ) : ℕ := if x.2 = 0 then 0 else lv x.1 (x.2 - 1) + 1

/-- The second-factor face index of a vertical face. -/
def jV (x : Finset ℕ × ℕ) : ℕ := if x.2 = 0 then 0 else (x.2 - 1) - lv x.1 (x.2 - 1) + 1

/-- The term of a face of the first simplex. -/
def wH (p : ℕ) (F : (ℕ → ℕ) → (ℕ → ℕ) → G) (x : Finset ℕ × ℕ) : G :=
  ((-1) ^ jH x * sgn (p - 1) x.1) • F (fun y => skp (jH x) (lv x.1 y)) (fun y => y - lv x.1 y)

/-- The term of a face of the second simplex. -/
def wV (p : ℕ) (F : (ℕ → ℕ) → (ℕ → ℕ) → G) (x : Finset ℕ × ℕ) : G :=
  ((-1) ^ p * (-1) ^ jV x * sgn p x.1) • F (fun y => lv x.1 y) (fun y => skp (jV x) (y - lv x.1 y))

variable (n : ℕ) {F : (ℕ → ℕ) → (ℕ → ℕ) → G}
  (hF : ∀ f f' g g', (∀ x ≤ n, f x = f' x) → (∀ x ≤ n, g x = g' x) → F f g = F f' g')
include hF

/-- A horizontal face is the face of a shorter shuffle. -/
theorem wH_eq {p : ℕ} (hp : 1 ≤ p) (x : Finset ℕ × ℕ) (hx : x.1 ⊆ range n) (hc : x.1.card = p - 1)
    (hi : x.2 ≤ n + 1) (hx2 : x.2 = 0 ∨ x.2 = n + 1 ∨ x.2 - 1 ∈ x.1) :
    wH p F x = w p F (insert (x.2 - 1) (x.1.image (skp (x.2 - 1))), x.2) := by
  obtain ⟨S', i⟩ := x
  simp only at hx hc hi hx2 ⊢
  unfold w wH jH
  dsimp only
  set r := i - 1 with hr
  have hL := lv_mono S'
  congr 1
  · have hnot : r ∉ S'.image (skp r) := by simp [skp_ne]
    unfold sgn
    rw [sum_insert hnot, sum_image fun a _ b _ h => skp_injective r h, sum_skp, hc,
      show p = (p - 1) + 1 by omega, sum_range_succ, ← pow_add, ← pow_add, Nat.add_sub_cancel]
    apply negpow
    have := lv_le_card S' r
    split_ifs with h0
    · have : lv S' r = 0 := by have := lv_le S' r; omega
      omega
    · omega
  · have C : i = 0 ∨ i = n + 1 ∨ lv S' (r + 1) = lv S' r + 1 := by
      rcases hx2 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by rw [lv_succ, if_pos h]))
    apply hF
    · intro y hy
      have A : r < y ∨ lv S' y ≤ lv S' r := by
        rcases Nat.lt_or_ge r y with h | h
        · exact Or.inl h
        · exact Or.inr (hL h)
      have B : y < r + 1 ∨ lv S' (r + 1) ≤ lv S' y := by
        rcases Nat.lt_or_ge y (r + 1) with h | h
        · exact Or.inl h
        · exact Or.inr (hL h)
      have D := lv_le S' y
      rw [lv_insert_image_skp]
      simp only [skp]
      split_ifs <;> (try simp only [Nat.add_sub_cancel]) <;> omega
    · intro y hy
      rw [lv_insert_image_skp]
      have D := lv_le S' y
      simp only [skp]
      split_ifs <;> (try simp only [Nat.add_sub_cancel]) <;> omega

/-- A vertical face is the face of a shorter shuffle. -/
theorem wV_eq {p : ℕ} (x : Finset ℕ × ℕ) (hx : x.1 ⊆ range n) (hc : x.1.card = p)
    (hi : x.2 ≤ n + 1) (hx2 : x.2 = 0 ∨ x.2 = n + 1 ∨ x.2 - 1 ∉ x.1) :
    wV p F x = w p F (x.1.image (skp (x.2 - 1)), x.2) := by
  obtain ⟨S', i⟩ := x
  simp only at hx hc hi hx2 ⊢
  unfold w wV jV
  dsimp only
  set r := i - 1 with hr
  have hL := lv_mono S'
  congr 1
  · unfold sgn
    rw [sum_image fun a _ b _ h => skp_injective r h, sum_skp, hc, ← pow_add, ← pow_add,
      ← pow_add]
    apply negpow
    have := lv_le_card S' r
    have := lv_le S' r
    split_ifs with h0
    · have : lv S' r = 0 := by omega
      omega
    · omega
  · have C : i = 0 ∨ i = n + 1 ∨ lv S' (r + 1) = lv S' r := by
      rcases hx2 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by rw [lv_succ, if_neg h]; rfl))
    apply hF
    · intro y hy
      rw [lv_image_skp]
      simp only [skp]
      split_ifs <;> (try simp only [Nat.add_sub_cancel]) <;> omega
    · intro y hy
      have A : r < y ∨ lv S' r ≤ lv S' y + (r - y) := by
        rcases Nat.lt_or_ge r y with h | h
        · exact Or.inl h
        · exact Or.inr (lv_le_add S' h)
      have B : y < r + 1 ∨ lv S' y ≤ lv S' (r + 1) + (y - (r + 1)) := by
        rcases Nat.lt_or_ge y (r + 1) with h | h
        · exact Or.inl h
        · exact Or.inr (lv_le_add S' h)
      have D := lv_le S' y
      have E := lv_le S' r
      rw [lv_image_skp]
      simp only [skp]
      split_ifs <;> (try simp only [Nat.add_sub_cancel]) <;> omega

omit hF in
/-- The faces at corners cancel. -/
theorem sum_corner (p : ℕ) : ∑ x ∈ (P n p).filter (isC n), w p F x = 0 := by
  refine sum_involution (fun x _ => (x.1.image (Equiv.swap (x.2 - 1) x.2), x.2)) ?_ ?_ ?_ ?_
  · rintro ⟨S, i⟩ hx
    simp only [P, isC, mem_filter, mem_product, mem_powersetCard, mem_range] at hx
    obtain ⟨-, hi1, hin, hc⟩ := hx
    unfold w
    dsimp only
    have hF' : ∀ y, lv (S.image (Equiv.swap (i - 1) i)) (skp i y) = lv S (skp i y) :=
      fun y => lv_image_swap S hi1 (skp_ne i y)
    simp only [hF']
    have key : sgn p (S.image (Equiv.swap (i - 1) i)) = - sgn p S := by
      unfold sgn
      by_cases h : i - 1 ∈ S
      · have := sum_image_swap S h (hc.1 h)
        rw [show ∑ x ∈ S.image (Equiv.swap (i - 1) i), x + ∑ m ∈ range p, m =
          (∑ x ∈ S, x + ∑ m ∈ range p, m) + 1 by omega, pow_succ]
        ring
      · have hiS : i ∈ S := by by_contra h'; exact h (hc.2 h')
        have := sum_image_swap S hiS h
        rw [Equiv.swap_comm] at this
        rw [show ∑ x ∈ S, x + ∑ m ∈ range p, m =
          (∑ x ∈ S.image (Equiv.swap (i - 1) i), x + ∑ m ∈ range p, m) + 1 by omega, pow_succ]
        ring
    rw [key, neg_mul, neg_smul, add_neg_cancel]
  · rintro ⟨S, i⟩ hx _ h
    simp only [P, isC, mem_filter, mem_product, mem_powersetCard, mem_range] at hx
    obtain ⟨-, hi1, hin, hc⟩ := hx
    simp only [Prod.mk.injEq, and_true] at h
    by_cases h1 : i - 1 ∈ S
    · apply hc.1 h1
      rw [← h, mem_image_swap, Equiv.swap_apply_right]; exact h1
    · have hiS : i ∈ S := by by_contra h'; exact h1 (hc.2 h')
      apply h1
      rw [← h, mem_image_swap, Equiv.swap_apply_left]; exact hiS
  · rintro ⟨S, i⟩ hx
    simp only [P, isC, mem_filter, mem_product, mem_powersetCard, mem_range] at hx ⊢
    obtain ⟨⟨⟨hS, hcard⟩, hi⟩, hi1, hin, hc⟩ := hx
    refine ⟨⟨⟨fun y hy => ?_, ?_⟩, hi⟩, hi1, hin, ?_⟩
    · rw [mem_image_swap] at hy
      have := mem_range.1 (hS hy)
      rw [Equiv.swap_apply_def] at this
      rw [mem_range]; split_ifs at this <;> omega
    · rw [card_image_of_injective _ (Equiv.injective _), hcard]
    · rw [mem_image_swap, mem_image_swap, Equiv.swap_apply_left, Equiv.swap_apply_right]
      tauto
  · rintro ⟨S, i⟩ _
    simp only [Prod.mk.injEq, and_true, image_image]
    conv_rhs => rw [← image_id (s := S)]
    exact image_congr fun x _ => Equiv.swap_apply_self _ _ _

/-- Delete the step `x.2 - 1` of the path. -/
def φ (x : Finset ℕ × ℕ) : Finset ℕ × ℕ := ((x.1.erase (x.2 - 1)).image (unskp (x.2 - 1)), x.2)

/-- The shorter shuffles with a horizontal face. -/
def QH (n p : ℕ) : Finset (Finset ℕ × ℕ) :=
  ((range n).powersetCard (p - 1) ×ˢ range (n + 2)).filter
    fun x => x.2 = 0 ∨ x.2 = n + 1 ∨ x.2 - 1 ∈ x.1

/-- The shorter shuffles with a vertical face. -/
def QV (n p : ℕ) : Finset (Finset ℕ × ℕ) :=
  ((range n).powersetCard p ×ˢ range (n + 2)).filter
    fun x => x.2 = 0 ∨ x.2 = n + 1 ∨ x.2 - 1 ∉ x.1

omit hF in
/-- Deleting a step gives steps of a shorter path. -/
theorem φ_sub {S : Finset ℕ} {i : ℕ} (hS : S ⊆ range (n + 1)) (hi : i < n + 2) :
    (S.erase (i - 1)).image (unskp (i - 1)) ⊆ range n := by
  intro y hy
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
  have h1 := ne_of_mem_erase hz
  have h2 := mem_range.1 (hS (mem_of_mem_erase hz))
  rw [mem_range]; unfold unskp; split_ifs <;> omega

omit hF in
/-- Deleting a step counts as erasing it. -/
theorem φ_card (S : Finset ℕ) (r : ℕ) : ((S.erase r).image (unskp r)).card = (S.erase r).card :=
  card_image_of_injOn fun a ha b hb h => by
    rw [← skp_unskp (ne_of_mem_erase ha), ← skp_unskp (ne_of_mem_erase hb)]
    exact congrArg (skp r) h

/-- The horizontal faces are indexed by shorter shuffles. -/
theorem sum_H {p : ℕ} (hp : 1 ≤ p) :
    ∑ x ∈ (P n p).filter (isH n), w p F x = ∑ x ∈ QH n p, wH p F x := by
  have hi : ∀ x ∈ (P n p).filter (isH n), φ x ∈ QH n p := by
    rintro ⟨S, i⟩ hx
    simp only [P, isH, mem_filter, mem_product, mem_powersetCard, mem_range] at hx
    obtain ⟨⟨⟨hS, hc⟩, hi⟩, hr, hn⟩ := hx
    simp only [φ, QH, mem_filter, mem_product, mem_powersetCard, mem_range]
    refine ⟨⟨⟨φ_sub n hS hi, by rw [φ_card, card_erase_of_mem hr, hc]⟩, hi⟩, ?_⟩
    by_cases h0 : i = 0
    · exact Or.inl h0
    rcases hn with hn | hn
    · exact Or.inr (Or.inl hn)
    · refine Or.inr (Or.inr (mem_image.2 ⟨i, mem_erase.2 ⟨by omega, hn⟩, ?_⟩))
      unfold unskp; rw [if_neg (by omega)]
  have hj : ∀ x ∈ QH n p, (insert (x.2 - 1) (x.1.image (skp (x.2 - 1))), x.2) ∈
      (P n p).filter (isH n) := by
    rintro ⟨S, i⟩ hx
    simp only [QH, mem_filter, mem_product, mem_powersetCard, mem_range] at hx
    obtain ⟨⟨⟨hS, hc⟩, hi⟩, h3⟩ := hx
    simp only [P, isH, mem_filter, mem_product, mem_powersetCard, mem_range]
    refine ⟨⟨⟨?_, ?_⟩, hi⟩, mem_insert_self _ _, ?_⟩
    · intro y hy
      rcases mem_insert.1 hy with rfl | hy
      · rw [mem_range]; omega
      · obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
        have := mem_range.1 (hS hz)
        rw [mem_range]; unfold skp; split_ifs <;> omega
    · rw [card_insert_of_notMem (by simp [skp_ne]), card_image_of_injective _ (skp_injective _), hc]
      omega
    · by_cases h0 : i = 0
      · right; rw [h0]; exact mem_insert_self _ _
      rcases h3 with h | h | h
      · exact absurd h h0
      · left; exact h
      · right; refine mem_insert_of_mem (mem_image.2 ⟨_, h, ?_⟩)
        unfold skp; rw [if_neg (by omega)]; omega
  have linv : ∀ x ∈ (P n p).filter (isH n),
      (insert ((φ x).2 - 1) ((φ x).1.image (skp ((φ x).2 - 1))), (φ x).2) = x := by
    rintro ⟨S, i⟩ hx
    simp only [P, isH, mem_filter] at hx
    simp only [φ, image_skp_image_unskp, insert_erase hx.2.1]
  refine sum_nbij' φ (fun x => (insert (x.2 - 1) (x.1.image (skp (x.2 - 1))), x.2)) hi hj linv
    ?_ ?_
  · rintro ⟨S, i⟩ _
    simp only [φ]
    rw [erase_insert (by simp [skp_ne]), image_unskp_image_skp]
  · intro x hx
    have h := hi x hx
    simp only [QH, mem_filter, mem_product, mem_powersetCard, mem_range] at h
    rw [wH_eq n hF hp (φ x) h.1.1.1 h.1.1.2 (by omega) h.2, linv x hx]

/-- The vertical faces are indexed by shorter shuffles. -/
theorem sum_V (p : ℕ) :
    ∑ x ∈ (P n p).filter (isV n), w p F x = ∑ x ∈ QV n p, wV p F x := by
  have hi : ∀ x ∈ (P n p).filter (isV n), φ x ∈ QV n p := by
    rintro ⟨S, i⟩ hx
    simp only [P, isV, mem_filter, mem_product, mem_powersetCard, mem_range] at hx
    obtain ⟨⟨⟨hS, hc⟩, hi⟩, hr, hn⟩ := hx
    simp only [φ, QV, mem_filter, mem_product, mem_powersetCard, mem_range]
    refine ⟨⟨⟨φ_sub n hS hi, by rw [φ_card, erase_eq_of_notMem hr, hc]⟩, hi⟩, ?_⟩
    by_cases h0 : i = 0
    · exact Or.inl h0
    rcases hn with hn | hn
    · exact Or.inr (Or.inl hn)
    · refine Or.inr (Or.inr fun h => ?_)
      obtain ⟨z, hz, e⟩ := mem_image.1 h
      have h1 := ne_of_mem_erase hz
      unfold unskp at e
      split_ifs at e with h2
      · omega
      · exact hn (by rw [show i = z by omega]; exact mem_of_mem_erase hz)
  have hj : ∀ x ∈ QV n p, (x.1.image (skp (x.2 - 1)), x.2) ∈ (P n p).filter (isV n) := by
    rintro ⟨S, i⟩ hx
    simp only [QV, mem_filter, mem_product, mem_powersetCard, mem_range] at hx
    obtain ⟨⟨⟨hS, hc⟩, hi⟩, h3⟩ := hx
    simp only [P, isV, mem_filter, mem_product, mem_powersetCard, mem_range]
    refine ⟨⟨⟨?_, ?_⟩, hi⟩, by simp [skp_ne], ?_⟩
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
      have := mem_range.1 (hS hz)
      rw [mem_range]; unfold skp; split_ifs <;> omega
    · rw [card_image_of_injective _ (skp_injective _), hc]
    · rcases h3 with h | h | h
      · right; rw [h]; simp [skp_ne]
      · left; exact h
      · right; intro h'
        obtain ⟨z, hz, e⟩ := mem_image.1 h'
        unfold skp at e
        split_ifs at e with h2
        · omega
        · exact h (by rw [show i - 1 = z by omega]; exact hz)
  have linv : ∀ x ∈ (P n p).filter (isV n), ((φ x).1.image (skp ((φ x).2 - 1)), (φ x).2) = x := by
    rintro ⟨S, i⟩ hx
    simp only [P, isV, mem_filter] at hx
    simp only [φ]; rw [image_skp_image_unskp, erase_eq_of_notMem hx.2.1]
  refine sum_nbij' φ (fun x => (x.1.image (skp (x.2 - 1)), x.2)) hi hj linv ?_ ?_
  · rintro ⟨S, i⟩ _
    simp only [φ]
    rw [erase_eq_of_notMem (by simp [skp_ne]), image_unskp_image_skp]
  · intro x hx
    have h := hi x hx
    simp only [QV, mem_filter, mem_product, mem_powersetCard, mem_range] at h
    rw [wV_eq n hF (φ x) h.1.1.1 h.1.1.2 (by omega) h.2, linv x hx]

end Core

section Reindex

variable {G : Type*} [AddCommGroup G]

/-- The horizontal face indices run through all faces. -/
theorem reindex_H (n : ℕ) (S' : Finset ℕ) (hS : S' ⊆ range n) (Gf : ℕ → G) :
    ∑ i ∈ (range (n + 2)).filter (fun i => i = 0 ∨ i = n + 1 ∨ i - 1 ∈ S'), Gf (jH (S', i)) =
      ∑ j ∈ range (S'.card + 2), Gf j := by
  have e : (range (n + 2)).filter (fun i => i = 0 ∨ i = n + 1 ∨ i - 1 ∈ S') =
      insert 0 (insert (n + 1) (S'.image (· + 1))) := by
    ext i
    simp only [mem_filter, mem_range, mem_insert, mem_image]
    constructor
    · rintro ⟨h1, h | h | h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · by_cases h0 : i = 0
        · exact Or.inl h0
        · exact Or.inr (Or.inr ⟨i - 1, h, by omega⟩)
    · rintro (h | h | ⟨k, hk, rfl⟩)
      · exact ⟨by omega, Or.inl h⟩
      · exact ⟨by omega, Or.inr (Or.inl h)⟩
      · have := mem_range.1 (hS hk)
        exact ⟨by omega, Or.inr (Or.inr (by rw [Nat.add_sub_cancel]; exact hk))⟩
  have h1 : (n + 1) ∉ S'.image (· + 1) := by
    intro h; obtain ⟨k, hk, e⟩ := mem_image.1 h
    have := mem_range.1 (hS hk); omega
  have h0 : 0 ∉ insert (n + 1) (S'.image (· + 1)) := by
    simp only [mem_insert, mem_image]; omega
  rw [e, sum_insert h0, sum_insert h1, sum_image fun a _ b _ h => by simpa using h]
  have e1 : ∀ k ∈ S', Gf (jH (S', k + 1)) = Gf (lv S' k + 1) := fun k _ => by simp [jH]
  rw [sum_congr rfl e1, sum_lv S' (fun j => Gf (j + 1)), sum_range_succ', sum_range_succ]
  simp only [jH, if_true, Nat.add_sub_cancel, lv_of_subset hS le_rfl]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
  abel

/-- The vertical face indices run through all faces. -/
theorem reindex_V (n : ℕ) (S' : Finset ℕ) (hS : S' ⊆ range n) (Gf : ℕ → G) :
    ∑ i ∈ (range (n + 2)).filter (fun i => i = 0 ∨ i = n + 1 ∨ i - 1 ∉ S'), Gf (jV (S', i)) =
      ∑ j ∈ range (n - S'.card + 2), Gf j := by
  have e : (range (n + 2)).filter (fun i => i = 0 ∨ i = n + 1 ∨ i - 1 ∉ S') =
      insert 0 (insert (n + 1) ((range n \ S').image (· + 1))) := by
    ext i
    simp only [mem_filter, mem_range, mem_insert, mem_image, mem_sdiff]
    constructor
    · rintro ⟨h1, h | h | h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · by_cases h0 : i = 0
        · exact Or.inl h0
        · by_cases h2 : i = n + 1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨i - 1, ⟨by omega, h⟩, by omega⟩)
    · rintro (h | h | ⟨k, ⟨hk, hk'⟩, rfl⟩)
      · exact ⟨by omega, Or.inl h⟩
      · exact ⟨by omega, Or.inr (Or.inl h)⟩
      · exact ⟨by omega, Or.inr (Or.inr (by rw [Nat.add_sub_cancel]; exact hk'))⟩
  have h1 : (n + 1) ∉ (range n \ S').image (· + 1) := by
    intro h; obtain ⟨k, hk, e⟩ := mem_image.1 h
    have := mem_range.1 (mem_sdiff.1 hk).1; omega
  have h0 : 0 ∉ insert (n + 1) ((range n \ S').image (· + 1)) := by
    simp only [mem_insert, mem_image]; omega
  rw [e, sum_insert h0, sum_insert h1, sum_image fun a _ b _ h => by simpa using h]
  have e1 : ∀ k ∈ range n \ S', Gf (jV (S', k + 1)) = Gf (lv (range n \ S') k + 1) := fun k hk => by
    have := lv_compl S' k (le_of_lt (mem_range.1 (mem_sdiff.1 hk).1))
    simp only [jV, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel]
    congr 1; omega
  have hc : (range n \ S').card = n - S'.card := by rw [card_sdiff_of_subset hS, card_range]
  rw [sum_congr rfl e1, sum_lv _ (fun j => Gf (j + 1)), hc, sum_range_succ', sum_range_succ]
  simp only [jV, if_true, Nat.add_sub_cancel, lv_of_subset hS le_rfl]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
  have : n - S'.card + 1 = n - S'.card + 1 := rfl
  abel

end Reindex

end EZ

namespace EZ

section Main

variable {G : Type*} [AddCommGroup G] (n : ℕ) {F : (ℕ → ℕ) → (ℕ → ℕ) → G}
  (hF : ∀ f f' g g', (∀ x ≤ n, f x = f' x) → (∀ x ≤ n, g x = g' x) → F f g = F f' g')
include hF

/-- The boundary of the shuffle sum: the faces at corners cancel in pairs, the faces inside a
horizontal (vertical) run are the shuffles of a face of the first (second) simplex. -/
theorem shuffle_boundary {p q : ℕ} (hpq : p + q = n + 1) :
    ∑ x ∈ P n p, w p F x =
      (if p = 0 then 0 else ∑ j ∈ range (p + 1), (-1 : ℤ) ^ j •
        ∑ S' ∈ (range n).powersetCard (p - 1), sgn (p - 1) S' •
          F (fun y => skp j (lv S' y)) (fun y => y - lv S' y)) +
      (-1 : ℤ) ^ p • (if q = 0 then 0 else ∑ j ∈ range (q + 1), (-1 : ℤ) ^ j •
        ∑ S' ∈ (range n).powersetCard p, sgn p S' •
          F (fun y => lv S' y) (fun y => skp j (y - lv S' y))) := by
  rw [← sum_filter_add_sum_filter_not (P n p) (isC n), sum_corner, zero_add,
    ← sum_filter_add_sum_filter_not _ (isH n), filter_filter, filter_filter]
  have eH : (P n p).filter (fun x => ¬isC n x ∧ isH n x) = (P n p).filter (isH n) := by
    refine filter_congr fun x _ => ⟨fun h => h.2, fun h => ⟨fun hc => ?_, h⟩⟩
    unfold isC at hc; unfold isH at h
    rcases h.2 with h2 | h2
    · omega
    · exact hc.2.2.1 h.1 h2
  have eV : (P n p).filter (fun x => ¬isC n x ∧ ¬isH n x) = (P n p).filter (isV n) := by
    refine filter_congr fun x hx => ?_
    obtain ⟨S, i⟩ := x
    simp only [P, mem_product, mem_range] at hx
    unfold isC isH isV
    dsimp only
    rcases i with _ | i
    · simp only [Nat.zero_sub]; tauto
    · simp only [Nat.add_sub_cancel]
      by_cases h1 : i ∈ S <;> by_cases h2 : i + 1 ∈ S <;> simp [h1, h2] <;> omega
  rw [eH, eV]
  congr 1
  · by_cases hp : p = 0
    · rw [if_pos hp]
      refine sum_eq_zero fun x hx => ?_
      simp only [P, isH, mem_filter, mem_product, mem_powersetCard] at hx
      rw [hp, card_eq_zero] at hx
      rw [hx.1.1.2] at hx
      exact absurd hx.2.1 (notMem_empty _)
    · rw [sum_H n hF (by omega), if_neg hp, QH, sum_filter, sum_product]
      simp only [smul_sum, smul_smul]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun S' hS' => ?_
      rw [← sum_filter]
      have hS := mem_powersetCard.1 hS'
      have := reindex_H n S' hS.1 (fun j => ((-1 : ℤ) ^ j * sgn (p - 1) S') •
        F (fun y => skp j (lv S' y)) (fun y => y - lv S' y))
      rw [hS.2, show p - 1 + 2 = p + 1 by omega] at this
      exact this
  · rw [sum_V n hF p]
    by_cases hq : q = 0
    · rw [if_pos hq, smul_zero]
      have : (range n).powersetCard p = ∅ := powersetCard_eq_empty.2 (by simp; omega)
      simp [QV, this]
    · rw [if_neg hq, QV, sum_filter, sum_product]
      simp only [smul_sum, smul_smul, ← mul_assoc]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun S' hS' => ?_
      rw [← sum_filter]
      have hS := mem_powersetCard.1 hS'
      have := reindex_V n S' hS.1 (fun j => ((-1 : ℤ) ^ p * (-1 : ℤ) ^ j * sgn p S') •
        F (fun y => lv S' y) (fun y => skp j (y - lv S' y)))
      rw [hS.2, show n - p + 2 = q + 1 by omega] at this
      exact this

end Main

end EZ

end ChainFactorization.EilenbergZilber
