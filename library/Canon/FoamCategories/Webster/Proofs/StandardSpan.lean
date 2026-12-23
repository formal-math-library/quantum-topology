/-
Spanning of diagrams cut at their last red strand.
-/
import Canon.Other.Proofs.Lemmas.Algebra.CrossingFamily
import Mathlib.Algebra.Algebra.Subalgebra.MulOpposite
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Ring

/-!
# Diagrams through a cut at the last red strand

An algebra of dots, vertical strands and crossings in which a red strand carries no dot. A cut of
a row at `r` says that the strand in position `r` is red and that those between it and `n` are
not. Every element of the first `n` strands below such a row is a combination of elements that
keep to the two sides of the cut followed by the words that take some of the strands right of
the red one across it, and of elements in which a strand right of the red one crosses it at the
top. The mirror statement is the same statement in the opposite algebra.

## Main statements

* `FloerLinks.Webster.CutSetting.e_mul_mem_cutSpan`: the spanning.
-/

noncomputable section

namespace FloerLinks.Webster

open Canon Canon.IsCrossingFamily MulOpposite

/-- Dots, vertical strands and crossings on `size` positions, with rows of type `W`. -/
structure CutSetting (k A W : Type*) [CommRing k] [Ring A] [Algebra k A] where
  /-- The number of strands. -/
  size : ℕ
  /-- The vertical strands of a row. -/
  e : W → A
  /-- The dots. -/
  x : ℕ → A
  /-- The crossings. -/
  τ : ℕ → A
  /-- The strand in a position of a row is red. -/
  red : W → ℕ → Prop
  /-- A row with two neighbouring strands interchanged. -/
  swap : W → ℕ → W
  swap_swap : ∀ w a, swap (swap w a) a = w
  red_swap : ∀ w a i, a + 1 < size → (red (swap w a) i ↔ red w (Equiv.swap a (a + 1) i))
  e_mul_self : ∀ w, e w * e w = e w
  e_mul_of_ne : ∀ w z, w ≠ z → e w * e z = 0
  x_mul_e : ∀ a w, x a * e w = e w * x a
  x_mul_x : ∀ a b, x a * x b = x b * x a
  tau_mul_e : ∀ a w, τ a * e w = e (swap w a) * τ a
  tau_comm : ∀ a b, a + 1 < b → τ a * τ b = τ b * τ a
  tau_mul_x : ∀ a b, b ≠ a → b ≠ a + 1 → τ a * x b = x b * τ a
  sq : ∀ a, τ a * τ a ∈ Algebra.adjoin k (Set.range x ∪ Set.range e)
  braid : ∀ a, τ a * τ (a + 1) * τ a - τ (a + 1) * τ a * τ (a + 1) ∈
    Algebra.adjoin k (Set.range x ∪ Set.range e)
  tau_x_left : ∀ a, τ a * x a - x (a + 1) * τ a ∈ Algebra.adjoin k (Set.range x ∪ Set.range e)
  tau_x_right : ∀ a, x a * τ a - τ a * x (a + 1) ∈ Algebra.adjoin k (Set.range x ∪ Set.range e)
  tau_x_red : ∀ w a, red w a ∨ red w (a + 1) →
    e w * (τ a * x a - x (a + 1) * τ a) = 0 ∧ e w * (x a * τ a - τ a * x (a + 1)) = 0
  tau_red : ∀ w a, a + 1 < size → red w a → red w (a + 1) → e w * τ a = 0

namespace CutSetting

variable {k A W : Type*} [CommRing k] [Ring A] [Algebra k A] (S : CutSetting k A W)

/-- The algebra of dots and vertical strands. -/
def dots : Subalgebra k A := Algebra.adjoin k (Set.range S.x ∪ Set.range S.e)

lemma x_mem_dots (a : ℕ) : S.x a ∈ S.dots := Algebra.subset_adjoin (.inl ⟨a, rfl⟩)

lemma e_mem_dots (w : W) : S.e w ∈ S.dots := Algebra.subset_adjoin (.inr ⟨w, rfl⟩)

/-- Dots and vertical strands commute with vertical strands. -/
lemma commute_e {p : A} (hp : p ∈ S.dots) (w : W) : Commute (S.e w) p := by
  induction hp using Algebra.adjoin_induction with
  | mem p hp =>
    rcases hp with ⟨a, rfl⟩ | ⟨z, rfl⟩
    · exact (S.x_mul_e a w).symm
    · by_cases h : w = z
      · subst h; exact Commute.refl _
      · exact (S.e_mul_of_ne _ _ h).trans (S.e_mul_of_ne _ _ (Ne.symm h)).symm
  | algebraMap c => exact (Algebra.commutes c _).symm
  | add p q _ _ hp hq => exact hp.add_right hq
  | mul p q _ _ hp hq => exact hp.mul_right hq

/-- Vertical strands pass a crossing. -/
lemma e_mul_tau (w : W) (a : ℕ) : S.e w * S.τ a = S.τ a * S.e (S.swap w a) := by
  rw [S.tau_mul_e, S.swap_swap]

/-- The setting turned upside down. -/
def op : CutSetting k Aᵐᵒᵖ W where
  size := S.size
  e w := .op (S.e w)
  x a := .op (S.x a)
  τ a := .op (S.τ a)
  red := S.red
  swap := S.swap
  swap_swap := S.swap_swap
  red_swap := S.red_swap
  e_mul_self w := by rw [← op_mul, S.e_mul_self]
  e_mul_of_ne w z h := by rw [← op_mul, S.e_mul_of_ne z w (Ne.symm h), op_zero]
  x_mul_e a w := by rw [← op_mul, ← op_mul, S.x_mul_e]
  x_mul_x a b := by rw [← op_mul, ← op_mul, S.x_mul_x]
  tau_mul_e a w := by rw [← op_mul, ← op_mul, S.e_mul_tau]
  tau_comm a b h := by rw [← op_mul, ← op_mul, S.tau_comm a b h]
  tau_mul_x a b h h' := by rw [← op_mul, ← op_mul, S.tau_mul_x a b h h']
  sq a := by
    rw [← op_mul]
    exact mem_op_dots S (S.sq a)
  braid a := by
    rw [← op_mul, ← op_mul, ← op_mul, ← op_mul, ← op_sub, ← mul_assoc, ← mul_assoc]
    exact mem_op_dots S (S.braid a)
  tau_x_left a := by
    rw [← op_mul, ← op_mul, ← op_sub]
    exact mem_op_dots S (S.tau_x_right a)
  tau_x_right a := by
    rw [← op_mul, ← op_mul, ← op_sub]
    exact mem_op_dots S (S.tau_x_left a)
  tau_x_red w a h := by
    obtain ⟨h1, h2⟩ := S.tau_x_red w a h
    have c1 : Commute (S.e w) (S.τ a * S.x a - S.x (a + 1) * S.τ a) :=
      S.commute_e (S.tau_x_left a) w
    have c2 : Commute (S.e w) (S.x a * S.τ a - S.τ a * S.x (a + 1)) :=
      S.commute_e (S.tau_x_right a) w
    constructor
    · rw [← op_mul, ← op_mul, ← op_sub, ← op_mul, ← c2.eq, h2, op_zero]
    · rw [← op_mul, ← op_mul, ← op_sub, ← op_mul, ← c1.eq, h1, op_zero]
  tau_red w a ha h h' := by
    rw [← op_mul, S.tau_mul_e, S.tau_red _ a ha ((S.red_swap w a a ha).2 ?_)
      ((S.red_swap w a (a + 1) ha).2 ?_), op_zero]
    · rwa [Equiv.swap_apply_left]
    · rwa [Equiv.swap_apply_right]
where
  /-- The dots of the opposite algebra. -/
  mem_op_dots (S : CutSetting k A W) {p : A} (hp : p ∈ S.dots) :
      (MulOpposite.op p : Aᵐᵒᵖ) ∈ Algebra.adjoin k
        (Set.range (fun a => MulOpposite.op (S.x a)) ∪
          Set.range fun w => MulOpposite.op (S.e w)) := by
    induction hp using Algebra.adjoin_induction with
    | mem p hp =>
      rcases hp with ⟨a, rfl⟩ | ⟨w, rfl⟩
      · exact Algebra.subset_adjoin (.inl ⟨a, rfl⟩)
      · exact Algebra.subset_adjoin (.inr ⟨w, rfl⟩)
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add p q _ _ hp hq => rw [op_add]; exact add_mem hp hq
    | mul p q _ _ hp hq => rw [op_mul]; exact mul_mem hq hp

/-- The crossings are crossings over the dots. -/
lemma isCrossingFamily : IsCrossingFamily S.dots S.τ where
  comm := S.tau_comm
  sq := S.sq
  braid := S.braid
  pass a p hp := by
    induction hp using Algebra.adjoin_induction with
    | mem p hp =>
      rcases hp with ⟨b, rfl⟩ | ⟨w, rfl⟩
      · by_cases hb : b = a
        · subst hb
          exact ⟨_, S.x_mem_dots (b + 1), _, S.tau_x_left b, by abel⟩
        by_cases hb' : b = a + 1
        · subst hb'
          exact ⟨_, S.x_mem_dots a, _, neg_mem (S.tau_x_right a), by abel⟩
        exact ⟨_, S.x_mem_dots b, 0, zero_mem _, by rw [S.tau_mul_x a b hb hb', add_zero]⟩
      · exact ⟨_, S.e_mem_dots (S.swap w a), 0, zero_mem _, by rw [S.tau_mul_e, add_zero]⟩
    | algebraMap c =>
      exact ⟨algebraMap k _ c, Subalgebra.algebraMap_mem _ c, 0, zero_mem _,
        by rw [← Algebra.commutes, add_zero]⟩
    | add p q _ _ hp hq =>
      obtain ⟨p', h1, p'', h2, hp⟩ := hp
      obtain ⟨q', h3, q'', h4, hq⟩ := hq
      exact ⟨p' + q', add_mem h1 h3, p'' + q'', add_mem h2 h4,
        by rw [mul_add, hp, hq, add_mul]; abel⟩
    | mul p q _ hqm hp hq =>
      obtain ⟨p', h1, p'', h2, hp⟩ := hp
      obtain ⟨q', h3, q'', h4, hq⟩ := hq
      exact ⟨p' * q', mul_mem h1 h3, p' * q'' + p'' * q,
        add_mem (mul_mem h1 h4) (mul_mem h2 hqm),
        by rw [← mul_assoc, hp, add_mul, mul_assoc, hq, mul_add, ← mul_assoc, add_assoc]⟩

/-- The crossings `τ a ⋯ τ (a + d - 1)`. -/
def upWord (a : ℕ) : ℕ → A
  | 0 => 1
  | d + 1 => upWord a d * S.τ (a + d)

/-- The row under the crossings `τ a ⋯ τ (a + d - 1)`. -/
def move (w : W) (a : ℕ) : ℕ → W
  | 0 => w
  | d + 1 => S.swap (move w a d) (a + d)

lemma upWord_zero (a : ℕ) : S.upWord a 0 = 1 := rfl

lemma upWord_succ (a d : ℕ) : S.upWord a (d + 1) = S.upWord a d * S.τ (a + d) := rfl

/-- A word of crossings splits. -/
lemma upWord_add (a d : ℕ) : ∀ d', S.upWord a (d + d') = S.upWord a d * S.upWord (a + d) d'
  | 0 => by rw [upWord_zero, mul_one, Nat.add_zero]
  | d' + 1 => by
    rw [← Nat.add_assoc, upWord_succ, upWord_add a d d', upWord_succ, mul_assoc, Nat.add_assoc]

/-- A word of crossings begins with its first crossing. -/
lemma upWord_succ_left (a d : ℕ) : S.upWord a (d + 1) = S.τ a * S.upWord (a + 1) d := by
  rw [Nat.add_comm d, upWord_add, upWord_succ, upWord_zero, one_mul, Nat.add_zero]

/-- Vertical strands pass a word of crossings. -/
lemma e_mul_upWord (w : W) (a : ℕ) :
    ∀ d, S.e w * S.upWord a d = S.upWord a d * S.e (S.move w a d)
  | 0 => by simp [upWord, move]
  | d + 1 => by
    rw [upWord_succ, ← mul_assoc, e_mul_upWord w a d, mul_assoc, S.e_mul_tau, ← mul_assoc]
    rfl

/-- Vertical strands pass a word of crossings from below. -/
lemma exists_upWord_mul_e (a : ℕ) :
    ∀ (d : ℕ) (w : W), ∃ w', S.upWord a d * S.e w = S.e w' * S.upWord a d
  | 0, w => ⟨w, by simp [upWord]⟩
  | d + 1, w => by
    obtain ⟨w', hw⟩ := exists_upWord_mul_e a d (S.swap w (a + d))
    exact ⟨w', by rw [upWord_succ, mul_assoc, S.tau_mul_e, ← mul_assoc, hw, mul_assoc]⟩

/-- The red strands under a word of crossings. -/
lemma red_move (w : W) (a : ℕ) : ∀ d i, a + d < S.size → (S.red (S.move w a d) i ↔
    S.red w (if i = a + d then a else if a ≤ i ∧ i < a + d then i + 1 else i))
  | 0, i, _ => by
    refine iff_of_eq (congrArg (S.red w) ?_)
    split_ifs <;> omega
  | d + 1, i, h => by
    rw [move, S.red_swap _ _ _ (by omega), red_move w a d _ (by omega)]
    refine iff_of_eq (congrArg (S.red w) ?_)
    simp only [Equiv.swap_apply_def]
    split_ifs <;> omega

/-- A dot away from a word of crossings commutes with it. -/
lemma commute_x_upWord {a q : ℕ} : ∀ {d : ℕ}, q < a ∨ a + d < q →
    Commute (S.x q) (S.upWord a d)
  | 0, _ => Commute.one_right _
  | d + 1, h => (commute_x_upWord (by omega)).mul_right
      (S.tau_mul_x (a + d) q (by omega) (by omega)).symm

/-- A crossing away from a word of crossings commutes with it. -/
lemma commute_tau_upWord {a j : ℕ} : ∀ {d : ℕ}, j + 1 < a ∨ a + d < j →
    Commute (S.τ j) (S.upWord a d)
  | 0, _ => Commute.one_right _
  | d + 1, h => (commute_tau_upWord (by omega)).mul_right (by
      rcases h with h | h
      · exact S.tau_comm j (a + d) (by omega)
      · exact (S.tau_comm (a + d) j (by omega)).symm)

/-- Distant words of crossings commute. -/
lemma commute_upWord {a b : ℕ} : ∀ {d d' : ℕ}, a + d < b →
    Commute (S.upWord a d) (S.upWord b d')
  | 0, _, _ => Commute.one_left _
  | d + 1, _, h => (commute_upWord (by omega)).mul_left (S.commute_tau_upWord (.inl (by omega)))

/-- A word of crossings of the first `n` strands. -/
lemma upWord_mem_strandSpan {a n : ℕ} : ∀ {d : ℕ}, a + d < n →
    S.upWord a d ∈ strandSpan S.dots S.τ n
  | 0, _ => one_mem _
  | d + 1, h => mul_mem (upWord_mem_strandSpan (by omega)) (mem_strandSpan (by omega))

/-- The row has a red strand in position `r` and none further right before `n`. -/
def IsCut (w : W) (n r : ℕ) : Prop := S.red w r ∧ ∀ i, r < i → i < n → ¬S.red w i

/-- Elements of the first `n` strands that keep to the two sides of position `r`. -/
def blocks (n r : ℕ) : Subalgebra k A :=
  Algebra.adjoin k ((S.dots : Set A) ∪ S.τ '' {j | j + 1 < n ∧ j + 1 ≠ r ∧ j ≠ r})

lemma dots_le_blocks (n r : ℕ) : S.dots ≤ S.blocks n r := fun _ h =>
  Algebra.subset_adjoin (.inl h)

lemma tau_mem_blocks {n r j : ℕ} (h : j + 1 < n) (h1 : j + 1 ≠ r) (h2 : j ≠ r) :
    S.τ j ∈ S.blocks n r :=
  Algebra.subset_adjoin (.inr ⟨j, ⟨h, h1, h2⟩, rfl⟩)

lemma blocks_mono {n n' r : ℕ} (h : n ≤ n') : S.blocks n r ≤ S.blocks n' r :=
  Algebra.adjoin_mono (Set.union_subset_union_right _ (Set.image_mono fun _ hj =>
    ⟨lt_of_lt_of_le hj.1 h, hj.2⟩))

lemma blocks_le_strandSpan (n r : ℕ) : S.blocks n r ≤ strandSpan S.dots S.τ n :=
  Algebra.adjoin_mono (Set.union_subset_union_right _ (Set.image_mono fun _ hj => hj.1))

lemma upWord_mem_blocks {a n r : ℕ} : ∀ {d : ℕ}, a + d < n → (a + d < r ∨ r < a) →
    S.upWord a d ∈ S.blocks n r
  | 0, _, _ => one_mem _
  | d + 1, h, h' => mul_mem (upWord_mem_blocks (by omega) (by omega))
      (S.tau_mem_blocks (by omega) (by omega) (by omega))

/-- The words that take some of the strands right of the red one in position `r` across it. -/
def cutWords : ℕ → ℕ → Set A
  | 0, _ => ∅
  | n + 1, r => {y | (r = n ∧ y = 1) ∨ (r < n ∧ y ∈ cutWords n r) ∨
      ∃ s θ, r = s + 1 ∧ s < n ∧ θ ∈ cutWords n s ∧ y = S.upWord s (n - s) * θ}

/-- The combinations of block elements times cut words. -/
def cutCore (n r : ℕ) : Submodule k A :=
  Submodule.span k {y | ∃ b ∈ S.blocks n r, ∃ θ ∈ S.cutWords n r, y = b * θ}

/-- The elements in which a strand right of the red one crosses it at the top. -/
def cutCross (n r : ℕ) : Submodule k A :=
  Submodule.span k {y | r + 1 < n ∧ ∃ b ∈ S.blocks n r, ∃ c ∈ strandSpan S.dots S.τ n,
    y = b * S.τ r * c}

/-- The span that the elements below a cut row lie in. -/
def cutSpan (n r : ℕ) : Submodule k A := S.cutCore n r ⊔ S.cutCross n r

lemma mem_cutSpan_of_core {n r : ℕ} {b θ : A} (hb : b ∈ S.blocks n r)
    (hθ : θ ∈ S.cutWords n r) : b * θ ∈ S.cutSpan n r :=
  Submodule.mem_sup_left (Submodule.subset_span ⟨b, hb, θ, hθ, rfl⟩)

lemma mem_cutSpan_of_cross {n r : ℕ} {b c : A} (h : r + 1 < n) (hb : b ∈ S.blocks n r)
    (hc : c ∈ strandSpan S.dots S.τ n) : b * S.τ r * c ∈ S.cutSpan n r :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨h, b, hb, c, hc, rfl⟩)

/-- A linear condition on a span of products holds when it does on the products. -/
lemma cutSpan_le {n r : ℕ} {N : Submodule k A}
    (h1 : ∀ b ∈ S.blocks n r, ∀ θ ∈ S.cutWords n r, b * θ ∈ N)
    (h2 : r + 1 < n → ∀ b ∈ S.blocks n r, ∀ c ∈ strandSpan S.dots S.τ n, b * S.τ r * c ∈ N) :
    S.cutSpan n r ≤ N := by
  refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro y ⟨b, hb, θ, hθ, rfl⟩; exact h1 b hb θ hθ
  · rintro y ⟨h, b, hb, c, hc, rfl⟩; exact h2 h b hb c hc

lemma mul_mem_cutSpan {n r : ℕ} {b y : A} (hb : b ∈ S.blocks n r) (hy : y ∈ S.cutSpan n r) :
    b * y ∈ S.cutSpan n r := by
  refine S.cutSpan_le (N := (S.cutSpan n r).comap (LinearMap.mulLeft k b))
    (fun b' hb' θ hθ => ?_) (fun h b' hb' c hc => ?_) hy
  · rw [Submodule.mem_comap, LinearMap.mulLeft_apply, ← mul_assoc]
    exact S.mem_cutSpan_of_core (mul_mem hb hb') hθ
  · rw [Submodule.mem_comap, LinearMap.mulLeft_apply, ← mul_assoc, ← mul_assoc]
    exact S.mem_cutSpan_of_cross h (mul_mem hb hb') hc

/-- The spans grow with the number of strands. -/
lemma cutSpan_mono {n r : ℕ} (h : r < n) : S.cutSpan n r ≤ S.cutSpan (n + 1) r :=
  S.cutSpan_le
    (fun _ hb θ hθ => S.mem_cutSpan_of_core (S.blocks_mono n.le_succ hb) (.inr (.inl ⟨h, hθ⟩)))
    fun hr _ hb _ hc => S.mem_cutSpan_of_cross (by omega) (S.blocks_mono n.le_succ hb)
      (Algebra.adjoin_mono (Set.union_subset_union_right _ (Set.image_mono fun _ hj => by
        rw [Set.mem_ofPred_eq] at hj ⊢; omega)) hc)

section step

variable (n s : ℕ)

/-- Products of block elements on `n + 1` strands and elements of the first `n` below a row cut
at `s + 1`. -/
def cutSmaller : Submodule k A :=
  Submodule.span k {y | s + 1 < n ∧ ∃ b ∈ S.blocks (n + 1) (s + 1), ∃ t, S.IsCut t n (s + 1) ∧
    ∃ c ∈ strandSpan S.dots S.τ n, y = b * (S.e t * c)}

/-- Those, and block elements times the word that takes a strand to the end. -/
def cutLast : Submodule k A :=
  Submodule.span k {y | ∃ b ∈ S.blocks (n + 1) (s + 1), ∃ t, S.IsCut t (n + 1) (s + 1) ∧
    y = b * (S.e t * S.upWord s (n - s))} ⊔ S.cutSmaller n s

variable {n s}

lemma mem_cutSmaller {b c : A} {t : W} (h : s + 1 < n) (hb : b ∈ S.blocks (n + 1) (s + 1))
    (ht : S.IsCut t n (s + 1)) (hc : c ∈ strandSpan S.dots S.τ n) :
    b * (S.e t * c) ∈ S.cutSmaller n s :=
  Submodule.subset_span ⟨h, b, hb, t, ht, c, hc, rfl⟩

lemma mul_mem_cutLast {b y : A} (hb : b ∈ S.blocks (n + 1) (s + 1)) (hy : y ∈ S.cutLast n s) :
    b * y ∈ S.cutLast n s := by
  refine (sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) :
    S.cutLast n s ≤ (S.cutLast n s).comap (LinearMap.mulLeft k b)) hy
  · rintro y ⟨b', hb', t, ht, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
    rw [← mul_assoc]
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨_, mul_mem hb hb', t, ht, rfl⟩)
  · rintro y ⟨h, b', hb', t, ht, c, hc, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
    rw [← mul_assoc]
    exact Submodule.mem_sup_right (S.mem_cutSmaller h (mul_mem hb hb') ht hc)

lemma cutSmaller_mul {y c : A} (hy : y ∈ S.cutSmaller n s)
    (hc : c ∈ strandSpan S.dots S.τ n) : y * c ∈ S.cutSmaller n s := by
  refine (Submodule.span_le.2 ?_ :
    S.cutSmaller n s ≤ (S.cutSmaller n s).comap (LinearMap.mulRight k c)) hy
  rintro y ⟨h, b, hb, t, ht, c', hc', rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulRight_apply]
  rw [mul_assoc, mul_assoc]
  exact S.mem_cutSmaller h hb ht (mul_mem hc' hc)

/-- A word right of position `s + 1` keeps a cut there. -/
lemma isCut_move {t : W} (hn : n + 1 ≤ S.size) (ht : S.IsCut t (n + 1) (s + 1)) {a d : ℕ}
    (ha : s + 1 < a) (hd : a + d ≤ n) : S.IsCut (S.move t a d) (n + 1) (s + 1) := by
  refine ⟨?_, fun i hi hi' => ?_⟩
  · rw [S.red_move t a d _ (by omega), if_neg (by omega), if_neg (by omega)]
    exact ht.1
  · rw [S.red_move t a d _ (by omega)]
    split_ifs <;> exact ht.2 _ (by omega) (by omega)

/-- The middle term of a correction: the word left of a gap drops a strand from the cut. -/
lemma gap_mem (hn : n + 1 ≤ S.size) {j : ℕ} (hsj : s < j) (hjn : j < n) {β : A}
    (hβ : β ∈ S.dots) {j' d : ℕ} (hj' : j + 1 ≤ j') (hd : j' + d ≤ n) {t : W}
    (ht : S.IsCut t (n + 1) (s + 1)) :
    S.e t * (S.upWord s (j - s) * β * S.upWord j' d) ∈ S.cutLast n s := by
  suffices key : ∀ β ∈ S.dots, ∀ γ ∈ S.dots,
      (∀ t, S.IsCut t (n + 1) (s + 1) →
        S.e t * (S.upWord s (j - s) * γ * S.upWord j' d) ∈ S.cutSmaller n s) →
      ∀ t, S.IsCut t (n + 1) (s + 1) →
        S.e t * (S.upWord s (j - s) * (β * γ) * S.upWord j' d) ∈ S.cutSmaller n s by
    refine Submodule.mem_sup_right ?_
    have := key β hβ 1 (one_mem _) (fun t ht => ?_) t ht
    · rwa [mul_one] at this
    rw [mul_one, (S.commute_upWord (by omega)).eq, ← mul_assoc, S.e_mul_upWord, mul_assoc]
    have hc := S.isCut_move hn ht (show s + 1 < j' by omega) hd
    exact S.mem_cutSmaller (by omega) (S.upWord_mem_blocks (by omega) (.inr (by omega)))
      ⟨hc.1, fun i hi hi' => hc.2 i hi (by omega)⟩ (S.upWord_mem_strandSpan (by omega))
  clear hβ β ht t
  intro β hβ
  induction hβ using Algebra.adjoin_induction with
  | mem g hg =>
    intro γ hγ h t ht
    rcases hg with ⟨q, rfl⟩ | ⟨w, rfl⟩
    · rcases le_or_gt q j with hq | hq
      · have hc : Commute (S.x q) γ := by
          clear h
          induction hγ using Algebra.adjoin_induction with
          | mem g hg =>
            rcases hg with ⟨b, rfl⟩ | ⟨w, rfl⟩
            · exact S.x_mul_x q b
            · exact S.x_mul_e q w
          | algebraMap c => exact (Algebra.commutes c _).symm
          | add p q _ _ hp hq => exact hp.add_right hq
          | mul p q _ _ hp hq => exact hp.mul_right hq
        have hq' : Commute (S.x q) (S.upWord j' d) := S.commute_x_upWord (.inl (by omega))
        rw [hc.eq, show S.upWord s (j - s) * (γ * S.x q) * S.upWord j' d =
          S.upWord s (j - s) * γ * S.upWord j' d * S.x q by simp only [mul_assoc, hq'.eq],
          ← mul_assoc]
        exact S.cutSmaller_mul (h t ht) (le_strandSpan n (S.x_mem_dots q))
      · have hq' : Commute (S.x q) (S.upWord s (j - s)) := S.commute_x_upWord (.inr (by omega))
        rw [← mul_assoc (S.upWord s (j - s)), ← hq'.eq, mul_assoc (S.x q), mul_assoc (S.x q),
          ← mul_assoc (S.e t), ← S.x_mul_e q t, mul_assoc]
        refine (Submodule.span_le.2 ?_ :
          S.cutSmaller n s ≤ (S.cutSmaller n s).comap (LinearMap.mulLeft k (S.x q))) (h t ht)
        rintro y ⟨h, b, hb, t', ht', c, hc, rfl⟩
        simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
        rw [← mul_assoc]
        exact S.mem_cutSmaller h (mul_mem (S.dots_le_blocks _ _ (S.x_mem_dots q)) hb) ht' hc
    · obtain ⟨w', hw⟩ := S.exists_upWord_mul_e s (j - s) w
      rw [← mul_assoc _ (S.e w), hw, mul_assoc (S.e w'), mul_assoc (S.e w'),
        ← mul_assoc (S.e t)]
      by_cases hw' : t = w'
      · rw [← hw', S.e_mul_self]
        exact h t ht
      · rw [S.e_mul_of_ne t w' hw', zero_mul]
        exact zero_mem _
  | algebraMap c =>
    intro γ _ h t ht
    rw [← Algebra.smul_def, mul_smul_comm, smul_mul_assoc, mul_smul_comm]
    exact Submodule.smul_mem _ c (h t ht)
  | add p q _ _ hp hq =>
    intro γ hγ h t ht
    rw [add_mul, mul_add, add_mul, mul_add]
    exact add_mem (hp γ hγ h t ht) (hq γ hγ h t ht)
  | mul p q _ hqm hp hq =>
    intro γ hγ h t ht
    rw [mul_assoc p q γ]
    exact hp _ (mul_mem hqm hγ) (hq γ hγ h) t ht

/-- The dot at the right end of the word moves to its start. -/
lemma upWord_mul_x_mem (hn : n + 1 ≤ S.size) (hs : s < n) : ∀ d, s + d ≤ n →
    ∀ t, S.IsCut t (n + 1) (s + 1) →
      S.e t * (S.upWord s d * S.x (s + d) * S.upWord (s + d) (n - (s + d))) ∈ S.cutLast n s
  | 0, _, t, ht => by
    rw [upWord_zero, one_mul, Nat.add_zero, ← mul_assoc, ← S.x_mul_e, mul_assoc]
    exact S.mul_mem_cutLast (S.dots_le_blocks _ _ (S.x_mem_dots s))
      (Submodule.mem_sup_left (Submodule.subset_span ⟨1, one_mem _, t, ht, (one_mul _).symm⟩))
  | d + 1, hd, t, ht => by
    have hτ : S.τ (s + d) * S.x (s + (d + 1)) = S.x (s + d) * S.τ (s + d) -
        (S.x (s + d) * S.τ (s + d) - S.τ (s + d) * S.x (s + d + 1)) := by
      rw [← Nat.add_assoc]; abel
    rw [upWord_succ, mul_assoc (S.upWord s d), hτ, mul_sub, sub_mul, mul_sub]
    refine sub_mem ?_ ?_
    · have := upWord_mul_x_mem hn hs d (by omega) t ht
      rw [show n - (s + d) = (n - (s + (d + 1))) + 1 by omega, upWord_succ_left] at this
      simpa [mul_assoc, Nat.add_assoc] using this
    · rcases Nat.eq_zero_or_pos d with rfl | hd'
      · rw [upWord_zero, one_mul, ← mul_assoc, Nat.add_zero, (S.tau_x_red t s (.inr ht.1)).2,
          zero_mul]
        exact zero_mem _
      · have := S.gap_mem hn (show s < s + d by omega) (show s + d < n by omega)
          (S.tau_x_right (s + d)) (show s + d + 1 ≤ s + (d + 1) by omega)
          (show s + (d + 1) + (n - (s + (d + 1))) ≤ n by omega) ht
        rwa [Nat.add_sub_cancel_left] at this

/-- The word to the end passes the block elements below it. -/
lemma upWord_mul_blocks_mem (hn : n + 1 ≤ S.size) (hs : s < n) {b : A}
    (hb : b ∈ S.blocks n s) : ∀ t, S.IsCut t (n + 1) (s + 1) →
      S.e t * (S.upWord s (n - s) * b) ∈ S.cutLast n s := by
  have hbase : ∀ t, S.IsCut t (n + 1) (s + 1) →
      S.e t * S.upWord s (n - s) ∈ S.cutLast n s := fun t ht =>
    Submodule.mem_sup_left (Submodule.subset_span ⟨1, one_mem _, t, ht, (one_mul _).symm⟩)
  have hpass : ∀ (g : A) (c : A), c ∈ S.blocks (n + 1) (s + 1) → (∀ t, Commute (S.e t) c) →
      S.upWord s (n - s) * g = c * S.upWord s (n - s) →
      ∀ t, S.IsCut t (n + 1) (s + 1) → S.e t * (S.upWord s (n - s) * g) ∈ S.cutLast n s :=
    fun g c hc hct hg t ht => by
      rw [hg, ← mul_assoc, (hct t).eq, mul_assoc]
      exact S.mul_mem_cutLast hc (hbase t ht)
  have hmove : ∀ (c : A) (u : W → W), c ∈ S.blocks (n + 1) (s + 1) →
      (∀ t, S.e t * c = c * S.e (u t)) →
      (∀ t, S.IsCut t (n + 1) (s + 1) → S.IsCut (u t) (n + 1) (s + 1)) →
      ∀ t, S.IsCut t (n + 1) (s + 1) →
        S.e t * (c * S.upWord s (n - s)) ∈ S.cutLast n s := fun c u hc hcu hu t ht => by
    rw [← mul_assoc, hcu, mul_assoc]
    exact S.mul_mem_cutLast hc (hbase _ (hu t ht))
  induction hb using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with hg | ⟨j, ⟨hj, hj1, hj2⟩, rfl⟩
    · induction hg using Algebra.adjoin_induction with
      | mem g hg =>
        rcases hg with ⟨q, rfl⟩ | ⟨w, rfl⟩
        · rcases lt_trichotomy q n with hq | rfl | hq
          · rcases lt_or_ge q s with hq' | hq'
            · exact hpass _ (S.x q) (S.dots_le_blocks _ _ (S.x_mem_dots q))
                (fun t => (S.x_mul_e q t).symm) (S.commute_x_upWord (.inl hq')).eq.symm
            · intro t ht
              have hB : S.upWord s (n - s) = S.upWord s (q - s) * S.τ q *
                  S.upWord (q + 1) (n - (q + 1)) := by
                rw [mul_assoc, ← upWord_succ_left, show n - (q + 1) + 1 = n - q by omega]
                conv_lhs => rw [show n - s = (q - s) + (n - q) by omega, upWord_add,
                  show s + (q - s) = q by omega]
              have hV : Commute (S.x q) (S.upWord (q + 1) (n - (q + 1))) :=
                S.commute_x_upWord (.inl (Nat.lt_succ_self q))
              rw [hB, show S.upWord s (q - s) * S.τ q * S.upWord (q + 1) (n - (q + 1)) * S.x q =
                  S.upWord s (q - s) * (S.τ q * S.x q) * S.upWord (q + 1) (n - (q + 1)) by
                    simp only [mul_assoc, hV.eq],
                show S.τ q * S.x q = S.x (q + 1) * S.τ q +
                  (S.τ q * S.x q - S.x (q + 1) * S.τ q) by abel, mul_add, add_mul, mul_add]
              refine add_mem ?_ ?_
              · rw [← mul_assoc (S.upWord s (q - s)),
                  ← (S.commute_x_upWord (d := q - s) (a := s) (.inr (by omega))).eq,
                  mul_assoc (S.x (q + 1)), mul_assoc (S.x (q + 1)), ← hB, ← mul_assoc,
                  ← S.x_mul_e, mul_assoc]
                exact S.mul_mem_cutLast (S.dots_le_blocks _ _ (S.x_mem_dots _)) (hbase t ht)
              · rcases eq_or_lt_of_le hq' with rfl | hq''
                · rw [Nat.sub_self, upWord_zero, one_mul, ← mul_assoc,
                    (S.tau_x_red t s (.inr ht.1)).1, zero_mul]
                  exact zero_mem _
                · exact S.gap_mem hn hq'' hq (S.tau_x_left q) le_rfl (by omega) ht
          · intro t ht
            have := S.upWord_mul_x_mem hn hs (q - s) (by omega) t ht
            rwa [show s + (q - s) = q by omega, Nat.sub_self, upWord_zero, mul_one] at this
          · exact hpass _ (S.x q) (S.dots_le_blocks _ _ (S.x_mem_dots q))
              (fun t => (S.x_mul_e q t).symm) (S.commute_x_upWord (.inr (by omega))).eq.symm
        · obtain ⟨w', hw⟩ := S.exists_upWord_mul_e s (n - s) w
          exact hpass _ (S.e w') (S.dots_le_blocks _ _ (S.e_mem_dots w'))
            (fun t => S.commute_e (S.e_mem_dots w') t) hw
      | algebraMap c =>
        exact hpass _ (algebraMap k A c) (Subalgebra.algebraMap_mem _ c)
          (fun t => (Algebra.commutes c _).symm) (Algebra.commutes c _).symm
      | add p q _ _ hp hq =>
        intro t ht
        rw [mul_add, mul_add]
        exact add_mem (hp t ht) (hq t ht)
      | mul p q hpm hqm hp hq =>
        intro t ht
        exact mul_case (p := p) (q := q) hp hq
          (S.blocks_le_strandSpan _ _ (S.dots_le_blocks _ s hqm)) t ht
    · rcases lt_or_ge (j + 1) s with hjs | hjs
      · intro t ht
        rw [← (S.commute_tau_upWord (.inl hjs)).eq]
        exact hmove _ (fun t => S.swap t j) (S.tau_mem_blocks (by omega) (by omega) (by omega))
          (fun t => S.e_mul_tau t j) (fun t ht => ⟨by
            rw [S.red_swap _ _ _ (by omega),
              Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]; exact ht.1,
            fun i hi hi' => by
              rw [S.red_swap _ _ _ (by omega),
                Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
              exact ht.2 i hi hi'⟩) t ht
      · intro t ht
        have hjs' : s < j := by omega
        have hB : S.upWord s (n - s) = S.upWord s (j - s) * (S.τ j * S.τ (j + 1)) *
            S.upWord (j + 2) (n - (j + 2)) := by
          rw [mul_assoc, mul_assoc, ← upWord_succ_left, show n - (j + 2) + 1 = n - (j + 1) by omega,
            ← upWord_succ_left, show n - (j + 1) + 1 = n - j by omega]
          conv_lhs => rw [show n - s = (j - s) + (n - j) by omega, upWord_add,
            show s + (j - s) = j by omega]
        have hV : Commute (S.τ j) (S.upWord (j + 2) (n - (j + 2))) :=
          S.commute_tau_upWord (.inl (show j + 1 < j + 2 by omega))
        rw [hB, show S.upWord s (j - s) * (S.τ j * S.τ (j + 1)) *
              S.upWord (j + 2) (n - (j + 2)) * S.τ j =
            S.upWord s (j - s) * (S.τ j * S.τ (j + 1) * S.τ j) *
              S.upWord (j + 2) (n - (j + 2)) by simp only [mul_assoc, hV.eq],
          show S.τ j * S.τ (j + 1) * S.τ j = S.τ (j + 1) * (S.τ j * S.τ (j + 1)) +
            (S.τ j * S.τ (j + 1) * S.τ j - S.τ (j + 1) * S.τ j * S.τ (j + 1)) by
              rw [← mul_assoc]; abel, mul_add, add_mul, mul_add]
        refine add_mem ?_ (S.gap_mem hn hjs' (by omega) (S.braid j) (Nat.le_succ _) (by omega) ht)
        rw [← mul_assoc (S.upWord s (j - s)),
          ← (S.commute_tau_upWord (d := j - s) (a := s) (.inr (by omega))).eq,
          mul_assoc (S.τ (j + 1)), mul_assoc (S.τ (j + 1)), ← hB]
        exact hmove _ (fun t => S.swap t (j + 1))
          (S.tau_mem_blocks (by omega) (by omega) (by omega))
          (fun t => S.e_mul_tau t (j + 1)) (fun t ht => ⟨by
            rw [S.red_swap _ _ _ (by omega),
              Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]; exact ht.1,
            fun i hi hi' => by
              rw [S.red_swap _ _ _ (by omega), Equiv.swap_apply_def]
              split_ifs <;> exact ht.2 _ (by omega) (by omega)⟩) t ht
  | algebraMap c =>
    exact hpass _ (algebraMap k A c) (Subalgebra.algebraMap_mem _ c)
      (fun t => (Algebra.commutes c _).symm) (Algebra.commutes c _).symm
  | add p q _ _ hp hq =>
    intro t ht
    rw [mul_add, mul_add]
    exact add_mem (hp t ht) (hq t ht)
  | mul p q _ hqm hp hq =>
    intro t ht
    exact mul_case (p := p) (q := q) hp hq (S.blocks_le_strandSpan _ _ hqm) t ht
where
  /-- The product case. -/
  mul_case {p q : A} (hp : ∀ t, S.IsCut t (n + 1) (s + 1) →
        S.e t * (S.upWord s (n - s) * p) ∈ S.cutLast n s)
      (hq : ∀ t, S.IsCut t (n + 1) (s + 1) →
        S.e t * (S.upWord s (n - s) * q) ∈ S.cutLast n s)
      (hqs : q ∈ strandSpan S.dots S.τ n) (t : W) (ht : S.IsCut t (n + 1) (s + 1)) :
      S.e t * (S.upWord s (n - s) * (p * q)) ∈ S.cutLast n s := by
    rw [← mul_assoc (S.upWord s (n - s)), ← mul_assoc (S.e t)]
    refine (sup_le (Submodule.span_le.2 ?_) ?_ :
      S.cutLast n s ≤ (S.cutLast n s).comap (LinearMap.mulRight k q)) (hp t ht)
    · rintro y ⟨b, hb, t', ht', rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulRight_apply]
      rw [mul_assoc, mul_assoc]
      exact S.mul_mem_cutLast hb (hq t' ht')
    · exact fun y hy => Submodule.mem_sup_right (S.cutSmaller_mul hy hqs)

end step

/-- Every element of `n + 1` strands is a sum over the words that take a strand to the end,
with elements of the first `n` strands below them. -/
lemma exists_eq_sum_upWord {n : ℕ} {y : A} (hy : y ∈ strandSpan S.dots S.τ (n + 1)) :
    y ∈ Submodule.span k {z | ∃ d ≤ n, ∃ c ∈ strandSpan S.dots S.τ n,
      z = S.upWord (n - d) d * c} := by
  have hop : ∀ {m : ℕ} {p : A}, p ∈ strandSpan S.dots S.τ m →
      MulOpposite.op p ∈ strandSpan S.op.dots S.op.τ m := fun {m p} hp => by
    induction hp using Algebra.adjoin_induction with
    | mem p hp =>
      rcases hp with hp | ⟨j, hj, rfl⟩
      · exact le_strandSpan m (op.mem_op_dots S hp)
      · exact mem_strandSpan hj
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add p q _ _ hp hq => rw [op_add]; exact add_mem hp hq
    | mul p q _ _ hp hq => rw [op_mul]; exact mul_mem hq hp
  have hunop : ∀ {m : ℕ} {p : Aᵐᵒᵖ}, p ∈ strandSpan S.op.dots S.op.τ m →
      p.unop ∈ strandSpan S.dots S.τ m := fun {m p} hp => by
    induction hp using Algebra.adjoin_induction with
    | mem p hp =>
      rcases hp with hp | ⟨j, hj, rfl⟩
      · induction hp using Algebra.adjoin_induction with
        | mem p hp =>
          rcases hp with ⟨a, rfl⟩ | ⟨w, rfl⟩
          · exact le_strandSpan m (S.x_mem_dots a)
          · exact le_strandSpan m (S.e_mem_dots w)
        | algebraMap c => exact Subalgebra.algebraMap_mem _ c
        | add p q _ _ hp hq => rw [unop_add]; exact add_mem hp hq
        | mul p q _ _ hp hq => rw [unop_mul]; exact mul_mem hq hp
      · exact mem_strandSpan hj
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add p q _ _ hp hq => rw [unop_add]; exact add_mem hp hq
    | mul p q _ _ hp hq => rw [unop_mul]; exact mul_mem hq hp
  have hcyc : ∀ d ≤ n, (cycleProd S.op.τ n d).unop = S.upWord (n - d) d := by
    intro d
    induction d with
    | zero => intro _; simp [cycleProd, upWord_zero]
    | succ d ih =>
      intro hd
      rw [cycleProd, unop_mul, ih (by omega), upWord_succ_left,
        show n - (d + 1) + 1 = n - d by omega, show n - (d + 1) = n - 1 - d by omega]
      rfl
  refine cycleSpan_induction
    (C := fun z : Aᵐᵒᵖ => z.unop ∈ Submodule.span k {z | ∃ d ≤ n, ∃ c ∈ strandSpan S.dots S.τ n,
      z = S.upWord (n - d) d * c})
    (span_succ_le S.op.isCrossingFamily n (hop hy)) (fun b hb l hl => ?_)
    fun p q hp hq => by rw [unop_add]; exact add_mem hp hq
  exact Submodule.subset_span ⟨l, hl, _, hunop hb, by rw [unop_mul, hcyc l hl]⟩

/-- Below a row cut at `r`, everything keeps to the two sides up to the cut words, and up to
crossing the red strand at the top. -/
theorem e_mul_mem_cutSpan : ∀ (n : ℕ), n ≤ S.size → ∀ (r : ℕ), r < n → ∀ (t : W),
    S.IsCut t n r → ∀ y ∈ strandSpan S.dots S.τ n, S.e t * y ∈ S.cutSpan n r := by
  intro n
  induction n with
  | zero => intro _ r hr; omega
  | succ n ih =>
    intro hn r hr t ht y hy
    refine (Submodule.span_le.2 ?_ : _ ≤ (S.cutSpan (n + 1) r).comap
      (LinearMap.mulLeft k (S.e t))) (S.exists_eq_sum_upWord hy)
    rintro z ⟨d, hd, c, hc, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
    have hsmall : ∀ {b c : A} {u : W}, b ∈ S.blocks (n + 1) r → r < n → S.IsCut u n r →
        c ∈ strandSpan S.dots S.τ n → b * (S.e u * c) ∈ S.cutSpan (n + 1) r :=
      fun hb hrn hu hc => S.mul_mem_cutSpan hb (S.cutSpan_mono hrn (ih (by omega) r hrn _ hu _ hc))
    rcases lt_trichotomy r (n - d) with hd' | hd' | hd'
    · rw [← mul_assoc, S.e_mul_upWord, mul_assoc]
      refine hsmall (S.upWord_mem_blocks (by omega) (.inr hd')) (by omega)
        ⟨?_, fun i hi hi' => ?_⟩ hc
      · rw [S.red_move t _ _ _ (by omega), if_neg (by omega), if_neg (by omega)]
        exact ht.1
      · rw [S.red_move t _ _ _ (by omega)]
        split_ifs <;> exact ht.2 _ (by omega) (by omega)
    · rcases Nat.eq_zero_or_pos d with rfl | hd''
      · rw [upWord_zero, one_mul, Nat.sub_zero] at *
        subst hd'
        rw [← mul_one (S.e t * c)]
        refine S.mem_cutSpan_of_core (mul_mem (S.dots_le_blocks _ _ (S.e_mem_dots t)) ?_)
          (.inl ⟨rfl, rfl⟩)
        clear hsmall
        refine Algebra.adjoin_mono (Set.union_subset_union_right _
          (Set.image_mono fun j hj => ?_)) hc
        rw [Set.mem_ofPred_eq] at hj ⊢
        omega
      · obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        rw [upWord_succ_left, ← hd', mul_assoc (S.τ r), ← mul_assoc]
        refine S.mem_cutSpan_of_cross (by omega) (S.dots_le_blocks _ _ (S.e_mem_dots t))
          (mul_mem (S.upWord_mem_strandSpan (by omega)) ?_)
        exact Algebra.adjoin_mono (Set.union_subset_union_right _ (Set.image_mono fun _ hj => by
          rw [Set.mem_ofPred_eq] at hj ⊢; omega)) hc
    · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      have hsn : s < n := by omega
      have hlast : ∀ u, S.IsCut u (n + 1) (s + 1) →
          ∀ c ∈ strandSpan S.dots S.τ n,
            S.e u * (S.upWord s (n - s) * c) ∈ S.cutSpan (n + 1) (s + 1) := by
        intro u hu c hc
        have hu0 : S.IsCut (S.move u s (n - s)) n s := by
          refine ⟨?_, fun i hi hi' => ?_⟩
          · rw [S.red_move u s _ _ (by omega), if_neg (by omega), if_pos (by omega)]
            exact hu.1
          · rw [S.red_move u s _ _ (by omega), if_neg (by omega), if_pos (by omega)]
            exact hu.2 _ (by omega) (by omega)
        have hin : ∀ y ∈ S.cutLast n s, ∀ c ∈ strandSpan S.dots S.τ n,
            (∀ v, S.IsCut v (n + 1) (s + 1) →
              S.e v * (S.upWord s (n - s) * c) ∈ S.cutSpan (n + 1) (s + 1)) →
            y * c ∈ S.cutSpan (n + 1) (s + 1) := by
          intro y hy c hc hv
          refine (sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) :
            S.cutLast n s ≤ (S.cutSpan (n + 1) (s + 1)).comap (LinearMap.mulRight k c)) hy
          · rintro y ⟨b, hb, v, hv', rfl⟩
            simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulRight_apply]
            rw [mul_assoc, mul_assoc]
            exact S.mul_mem_cutSpan hb (hv v hv')
          · rintro y ⟨hsn', b, hb, v, hv', c', hc', rfl⟩
            simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulRight_apply]
            rw [mul_assoc, mul_assoc]
            exact hsmall hb hsn' hv' (mul_mem hc' hc)
        have hy0 := ih (by omega) s (by omega) _ hu0 c hc
        rw [← mul_assoc, show S.e u * S.upWord s (n - s) = S.e u * S.upWord s (n - s) *
          S.e (S.move u s (n - s)) by
            rw [S.e_mul_upWord, mul_assoc, S.e_mul_self], mul_assoc]
        refine S.cutSpan_le (N := (S.cutSpan (n + 1) (s + 1)).comap
          (LinearMap.mulLeft k (S.e u * S.upWord s (n - s))))
          (fun b hb θ hθ => ?_) (fun hs' b hb c' hc' => ?_) hy0
        · simp only [Submodule.mem_comap, LinearMap.mulLeft_apply]
          rw [← mul_assoc, mul_assoc (S.e u)]
          refine (sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) :
            S.cutLast n s ≤ (S.cutSpan (n + 1) (s + 1)).comap (LinearMap.mulRight k θ))
            (S.upWord_mul_blocks_mem hn hsn hb u hu)
          · rintro y ⟨b', hb', v, -, rfl⟩
            simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulRight_apply]
            rw [← mul_assoc b', mul_assoc (b' * S.e v)]
            exact S.mem_cutSpan_of_core (mul_mem hb' (S.dots_le_blocks _ _ (S.e_mem_dots v)))
              (.inr (.inr ⟨s, θ, rfl, hsn, hθ, rfl⟩))
          · rintro y ⟨hsn', b', hb', v, hv', c', hc', rfl⟩
            simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulRight_apply]
            rw [mul_assoc, mul_assoc]
            exact hsmall hb' hsn' hv' (mul_mem hc' (cutWords_mem hθ))
        · simp only [Submodule.mem_comap, LinearMap.mulLeft_apply]
          rw [mul_assoc b, ← mul_assoc, mul_assoc (S.e u)]
          refine hin _ (S.upWord_mul_blocks_mem hn hsn hb u hu) _
            (mul_mem (mem_strandSpan hs') hc') fun v hv => ?_
          exact cross_case hn hs' hsmall hc' v hv
      have hd0 : s < n := hsn
      have hsplit : S.upWord (n - d) d = S.upWord (n - d) (s - (n - d)) * S.upWord s (n - s) := by
        conv_lhs => rw [show d = (s - (n - d)) + (n - s) by omega]
        rw [show n - (s - (n - d) + (n - s)) = n - d by omega, upWord_add,
          show n - d + (s - (n - d)) = s by omega]
      rw [hsplit, mul_assoc, ← mul_assoc (S.e t), S.e_mul_upWord, mul_assoc]
      refine S.mul_mem_cutSpan (S.upWord_mem_blocks (by omega) (.inl (by omega)))
        (hlast _ ⟨?_, fun i hi hi' => ?_⟩ c hc)
      · rw [S.red_move t _ _ _ (by omega), if_neg (by omega), if_neg (by omega)]
        exact ht.1
      · rw [S.red_move t _ _ _ (by omega), if_neg (by omega), if_neg (by omega)]
        exact ht.2 i hi hi'
where
  /-- Cut words use the first strands only. -/
  cutWords_mem {n r : ℕ} {θ : A} (hθ : θ ∈ S.cutWords n r) : θ ∈ strandSpan S.dots S.τ n := by
    induction n generalizing r θ with
    | zero => exact absurd hθ (Set.notMem_empty θ)
    | succ n ih =>
      have hup : ∀ {θ : A}, θ ∈ strandSpan S.dots S.τ n →
          θ ∈ strandSpan S.dots S.τ (n + 1) := fun h =>
        Algebra.adjoin_mono (Set.union_subset_union_right _ (Set.image_mono fun _ hj => by
          rw [Set.mem_ofPred_eq] at hj ⊢; omega)) h
      rcases hθ with ⟨-, rfl⟩ | ⟨-, h⟩ | ⟨s, θ', -, hs, h, rfl⟩
      · exact one_mem _
      · exact hup (ih h)
      · exact mul_mem (S.upWord_mem_strandSpan (by omega)) (hup (ih h))
  /-- The case of a strand that crosses the red one of the smaller cut at the top. -/
  cross_case {n s : ℕ} (hn : n + 1 ≤ S.size) (hs : s + 1 < n)
      (hsmall : ∀ {b c : A} {u : W}, b ∈ S.blocks (n + 1) (s + 1) → s + 1 < n →
        S.IsCut u n (s + 1) → c ∈ strandSpan S.dots S.τ n →
          b * (S.e u * c) ∈ S.cutSpan (n + 1) (s + 1))
      {c : A} (hc : c ∈ strandSpan S.dots S.τ n) (v : W) (hv : S.IsCut v (n + 1) (s + 1)) :
      S.e v * (S.upWord s (n - s) * (S.τ s * c)) ∈ S.cutSpan (n + 1) (s + 1) := by
    have hB : S.upWord s (n - s) = S.τ s * S.τ (s + 1) * S.upWord (s + 2) (n - (s + 2)) := by
      rw [mul_assoc, ← upWord_succ_left, show n - (s + 2) + 1 = n - (s + 1) by omega,
        ← upWord_succ_left, show n - (s + 1) + 1 = n - s by omega]
    have hV : Commute (S.τ s) (S.upWord (s + 2) (n - (s + 2))) :=
      S.commute_tau_upWord (.inl (show s + 1 < s + 2 by omega))
    rw [hB, show S.τ s * S.τ (s + 1) * S.upWord (s + 2) (n - (s + 2)) * (S.τ s * c) =
        S.τ s * S.τ (s + 1) * S.τ s * (S.upWord (s + 2) (n - (s + 2)) * c) by
          rw [← mul_assoc _ (S.τ s), mul_assoc _ (S.upWord _ _) (S.τ s), ← hV.eq,
            ← mul_assoc, mul_assoc _ (S.upWord _ _)],
      show S.τ s * S.τ (s + 1) * S.τ s = S.τ (s + 1) * (S.τ s * S.τ (s + 1)) +
        (S.τ s * S.τ (s + 1) * S.τ s - S.τ (s + 1) * S.τ s * S.τ (s + 1)) by
          rw [← mul_assoc]; abel, add_mul, mul_add]
    have hup : ∀ {y : A}, y ∈ strandSpan S.dots S.τ n →
        y ∈ strandSpan S.dots S.τ (n + 1) := fun h =>
      Algebra.adjoin_mono (Set.union_subset_union_right _ (Set.image_mono fun _ hj => by
        rw [Set.mem_ofPred_eq] at hj ⊢; omega)) h
    refine add_mem ?_ ?_
    · rw [mul_assoc (S.τ (s + 1)), ← mul_assoc]
      exact S.mem_cutSpan_of_cross (by omega) (S.dots_le_blocks _ _ (S.e_mem_dots v))
        (mul_mem (mul_mem (mem_strandSpan (by omega)) (mem_strandSpan (by omega)))
          (mul_mem (S.upWord_mem_strandSpan (by omega)) (hup hc)))
    · rw [← mul_assoc (S.e v), (S.commute_e (S.braid s) v).eq, mul_assoc _ (S.e v),
        ← mul_assoc (S.e v), S.e_mul_upWord, mul_assoc (S.upWord _ _), ← mul_assoc]
      have hv' := S.isCut_move hn hv (show s + 1 < s + 2 by omega)
        (show s + 2 + (n - (s + 2)) ≤ n by omega)
      exact hsmall (mul_mem (S.dots_le_blocks _ _ (S.braid s))
        (S.upWord_mem_blocks (by omega) (.inr (by omega)))) hs
        ⟨hv'.1, fun i hi hi' => hv'.2 i hi (by omega)⟩ hc

end CutSetting

end FloerLinks.Webster

end
