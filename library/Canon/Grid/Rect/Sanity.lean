/-
Tests for rectangles and empty rectangles on a toroidal grid.
-/
import Canon.Grid.Rect
import Canon.Lemmas.Grid.EmptyRect
import Mathlib.Tactic

/-!
# Tests for rectangles on a toroidal grid

The tests check the cyclic intervals, the cells covered by a rectangle (including rectangles that
cross the edges of the fundamental square), and the empty rectangles of small grids: those of the
grids of size `2` and `3` are counted, and on the grid of size `4` a square of side `2` is shown
to be empty or not according to the position of the points of the state. One section counts
the rectangles, empty or not, that connect two states of the grid of size `3`. The last section
counts the empty rectangles that start at a given state: by their vertical sides on every grid,
with the values on the grid of size `4` and, on every grid, at the identity state.
-/

namespace Grid
namespace RectSanity

/-! ### Cyclic intervals -/

/-- On the circle with four points, `i` lies on the interval from `a` to `b` exactly when the
number of steps from `a` up to `i` is smaller than the number of steps from `a` up to `b`. -/
theorem inArc_iff_sub_lt_four : ∀ a b i : Fin 4, InArc a b i ↔ i - a < b - a := by decide

/-- The open interval leaves out the starting point. -/
theorem inOpenArc_iff_four :
    ∀ a b i : Fin 4, InOpenArc a b i ↔ 0 < i - a ∧ i - a < b - a := by
  decide

/-! ### Rectangles and their cells -/

/-- A rectangle on the grid of size `5`: two columns wide, three rows high. -/
def plainRect : RectB 5 := ⟨1, 3, 0, 3, by decide, by decide⟩

/-- A rectangle on the grid of size `5` that crosses both edges of the fundamental square. -/
def wrapRect : RectB 5 := ⟨4, 1, 3, 0, by decide, by decide⟩

/-- The cells of `plainRect` are the six cells with lower left vertex `(i, j)`, `i = 1, 2` and
`j = 0, 1, 2`. -/
theorem plainRect_chain : ∀ p : Fin 5 × Fin 5,
    plainRect.chain p = if p ∈ [((1 : Fin 5), (0 : Fin 5)), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]
      then 1 else 0 := by
  decide

/-- The cells of `wrapRect` are the four cells in the columns `4, 0` and the rows `3, 4`. -/
theorem wrapRect_chain : ∀ p : Fin 5 × Fin 5,
    wrapRect.chain p = if p ∈ [((4 : Fin 5), (3 : Fin 5)), (4, 4), (0, 3), (0, 4)]
      then 1 else 0 := by
  decide

/-- The number of cells of a rectangle is its width times its height, both counted cyclically. -/
theorem sum_chain_three : ∀ r : RectB 3,
    ∑ p, r.chain p = ((r.right - r.left).val * (r.top - r.bottom).val : ℕ) := by
  decide

/-- A rectangle is determined by its cells. -/
theorem chain_injective_three : Function.Injective (RectB.chain : RectB 3 → _) := by
  decide

/-- A rectangle with sides of length one covers the single cell whose lower left vertex is its
lower left corner. -/
theorem chain_unit_four : ∀ i j p q : Fin 4,
    (⟨i, i + 1, j, j + 1, by decide +revert, by decide +revert⟩ : RectB 4).chain (p, q) =
      if p = i ∧ q = j then 1 else 0 := by
  decide

/-- The 2-chain of a rectangle only takes the values `0` and `1`. -/
theorem chain_eq_zero_or_one (n : ℕ) (r : RectB n) (p : Fin n × Fin n) :
    r.chain p = 0 ∨ r.chain p = 1 := by
  unfold RectB.chain; split_ifs <;> simp

/-- The four rectangles with the same four bounding circles cover every cell of the torus exactly
once. -/
theorem chain_add_chain_complements (n : ℕ) (r : RectB n) (p : Fin n × Fin n) :
    r.chain p
      + (⟨r.right, r.left, r.bottom, r.top, r.left_ne_right.symm, r.bottom_ne_top⟩ : RectB n).chain p
      + (⟨r.left, r.right, r.top, r.bottom, r.left_ne_right, r.bottom_ne_top.symm⟩ : RectB n).chain p
      + (⟨r.right, r.left, r.top, r.bottom, r.left_ne_right.symm, r.bottom_ne_top.symm⟩ :
          RectB n).chain p = 1 := by
  have h₁ : InArc r.right r.left p.fst ↔ ¬ InArc r.left r.right p.fst := by
    have := r.left_ne_right; unfold InArc; omega
  have h₂ : InArc r.top r.bottom p.snd ↔ ¬ InArc r.bottom r.top p.snd := by
    have := r.bottom_ne_top; unfold InArc; omega
  unfold RectB.chain
  by_cases h₃ : InArc r.left r.right p.fst <;> by_cases h₄ : InArc r.bottom r.top p.snd <;>
    simp [h₁, h₂, h₃, h₄]

/-- There are `(n (n - 1))²` rectangles on the grid of size `n`; here `n = 3`. -/
theorem card_rect_three : Fintype.card (RectB 3) = 36 := by decide

/-- On the grid of size `2` there are four rectangles, the four cells. -/
theorem card_rect_two : Fintype.card (RectB 2) = 4 := by decide

/-- There is no rectangle on the grid of size `1`: its two vertical sides would coincide. -/
theorem isEmpty_rect_one : IsEmpty (RectB 1) :=
  ⟨fun r => r.left_ne_right (Subsingleton.elim _ _)⟩

/-- On every grid of size `n` there are `(n (n - 1))²` rectangles: a rectangle is an ordered pair
of different vertical circles together with an ordered pair of different horizontal circles. -/
theorem card_rect (n : ℕ) : Fintype.card (RectB n) = (n * (n - 1)) ^ 2 := by
  have e : RectB n ≃ {p : Fin n × Fin n // p.1 ≠ p.2} × {p : Fin n × Fin n // p.1 ≠ p.2} :=
    { toFun := fun r =>
        (⟨(r.left, r.right), r.left_ne_right⟩, ⟨(r.bottom, r.top), r.bottom_ne_top⟩)
      invFun := fun p => ⟨p.1.1.1, p.1.1.2, p.2.1.1, p.2.1.2, p.1.2, p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : Fintype.card {p : Fin n × Fin n // p.1 ≠ p.2} = n * (n - 1) := by
    have h₁ : (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2) =
        (Finset.univ : Finset (Fin n)).offDiag := by
      ext p
      simp [Finset.mem_offDiag]
    rw [Fintype.card_subtype, h₁, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
      Nat.mul_sub_one]
  rw [Fintype.card_congr e, Fintype.card_prod, h, sq]

/-! ### Empty rectangles -/

/-- On the grid of size `3`, the rectangle from the identity state with lower left corner
`(0, 0)` and upper right corner `(1, 1)`. -/
def unitEmptyRect : EmptyRectB 3 :=
  ⟨1, Equiv.swap 0 1, ⟨0, 1, 0, 1, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

/-- On the grid of size `3`, a rectangle crossing the right edge of the fundamental square, from
the state with points `(0, 1), (1, 0), (2, 2)` to the identity state. -/
def wrapEmptyRect : EmptyRectB 3 :=
  ⟨Equiv.swap 0 1, 1, ⟨1, 0, 0, 1, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

/-- On the grid of size `4`, a square of side `2` from the state with points
`(0, 0), (1, 3), (2, 2), (3, 1)`: its interior point `(1, 1)` is not a point of the state. -/
def squareEmptyRect : EmptyRectB 4 :=
  ⟨Equiv.swap 1 3, Equiv.swap 1 3 * Equiv.swap 0 2, ⟨0, 2, 0, 2, by decide, by decide⟩,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The cells of `wrapEmptyRect` are the two cells of the row `0` in the columns `1` and `2`. -/
theorem wrapEmptyRect_chain : ∀ p : Fin 3 × Fin 3,
    wrapEmptyRect.rect.chain p = if p ∈ [((1 : Fin 3), (0 : Fin 3)), (2, 0)] then 1 else 0 := by
  decide

/-- The final state of `squareEmptyRect` has the points `(0, 2), (1, 3), (2, 0), (3, 1)`. -/
theorem squareEmptyRect_tgt : ∀ i : Fin 4, squareEmptyRect.tgt i = i + 2 := by decide

/-- The square with corners `(0, 0)` and `(2, 2)` is not an empty rectangle from the identity
state of the grid of size `3`: the point `(1, 1)` of that state lies in its interior. -/
theorem interior_point_blocks :
    ¬ ∃ r : EmptyRectB 3, r.src = 1 ∧ r.rect.left = 0 ∧ r.rect.right = 2 := by
  rintro ⟨r, h₁, h₂, h₃⟩
  have h₄ := r.empty 1
  have h₅ := r.src_left
  have h₆ := r.src_right
  rw [h₁, h₂] at h₅
  rw [h₁, h₃] at h₆
  rw [h₁, h₂, h₃, ← h₅, ← h₆] at h₄
  revert h₄
  decide

/-- The grid of size `2` has four empty rectangles. -/
theorem card_emptyRect_two : Fintype.card (EmptyRectB 2) = 4 := by decide

/-- The two empty rectangles from the identity state of the grid of size `2`, whose points are
`(0, 0)` and `(1, 1)`, are the cells `(0, 0)` and `(1, 1)`: the lower left corner of a rectangle
is a point of its initial state. Both end at the other state. -/
theorem emptyRect_two_from_one : ∀ r : EmptyRectB 2, r.src = 1 →
    r.tgt = Equiv.swap 0 1 ∧
      ((∀ p, r.rect.chain p = if p = (0, 0) then 1 else 0) ∨
        (∀ p, r.rect.chain p = if p = (1, 1) then 1 else 0)) := by
  decide

/-- On the grid of size `2` there are exactly two empty rectangles from the identity state to
the other state, none from a state to itself. -/
theorem card_emptyRect_two_from_to :
    (Finset.univ.filter fun r : EmptyRectB 2 => r.src = 1 ∧ r.tgt = Equiv.swap 0 1).card = 2 ∧
    (Finset.univ.filter fun r : EmptyRectB 2 => r.src = 1 ∧ r.tgt = 1).card = 0 := by
  decide

set_option maxRecDepth 100000 in
/-- The grid of size `3` has `27` empty rectangles. -/
theorem card_emptyRect_three : Fintype.card (EmptyRectB 3) = 27 := by decide

set_option maxRecDepth 100000 in
/-- On the grid of size `3`, three empty rectangles start at the identity state (the three cells
on the diagonal) and six start at the state with points `(0, 1), (1, 0), (2, 2)`. -/
theorem card_emptyRect_three_from :
    (Finset.univ.filter fun r : EmptyRectB 3 => r.src = 1).card = 3 ∧
    (Finset.univ.filter fun r : EmptyRectB 3 => r.src = Equiv.swap 0 1).card = 6 := by
  decide

/-- The final state is the initial state composed with the transposition of the two vertical
circles of the rectangle: the two states differ exactly in two points. -/
theorem tgt_eq_src_mul_swap (n : ℕ) (r : EmptyRectB n) :
    r.tgt = r.src * Equiv.swap r.rect.left r.rect.right := by
  ext i
  rw [Equiv.Perm.mul_apply]
  by_cases h₁ : i = r.rect.left
  · subst h₁; rw [Equiv.swap_apply_left, r.tgt_left, r.src_right]
  · by_cases h₂ : i = r.rect.right
    · subst h₂; rw [Equiv.swap_apply_right, r.tgt_right, r.src_left]
    · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂, r.agree i h₁ h₂]

/-- The initial and the final state of an empty rectangle are different. -/
theorem src_ne_tgt (n : ℕ) (r : EmptyRectB n) : r.src ≠ r.tgt := by
  intro h
  have h₁ := congrArg (fun x : Equiv.Perm (Fin n) => x r.rect.left) h
  simp only [r.src_left, r.tgt_left] at h₁
  exact r.rect.bottom_ne_top h₁

/-- No point of the final state lies in the interior of an empty rectangle either. -/
theorem empty_tgt (n : ℕ) (r : EmptyRectB n) (i : Fin n)
    (h : InOpenArc r.rect.left r.rect.right i) :
    ¬ InOpenArc r.rect.bottom r.rect.top (r.tgt i) := by
  have h₁ : i ≠ r.rect.left := by rintro rfl; revert h; unfold InOpenArc; omega
  have h₂ : i ≠ r.rect.right := by rintro rfl; revert h; unfold InOpenArc; omega
  rw [r.agree i h₁ h₂]
  exact r.empty i h

/-- An empty rectangle is determined by its initial state and the vertical circles of its left
and right sides. -/
theorem eq_of_src_eq_of_cols_eq (n : ℕ) (r s : EmptyRectB n) (h : r.src = s.src)
    (hl : r.rect.left = s.rect.left) (hr : r.rect.right = s.rect.right) : r = s := by
  have hb : r.rect.bottom = s.rect.bottom := by rw [← r.src_left, ← s.src_left, h, hl]
  have ht : r.rect.top = s.rect.top := by rw [← r.src_right, ← s.src_right, h, hr]
  have htgt : r.tgt = s.tgt := by rw [tgt_eq_src_mul_swap, tgt_eq_src_mul_swap, h, hl, hr]
  obtain ⟨x, y, ⟨l, r', b, t, _, _⟩, _, _, _, _, _, _⟩ := r
  obtain ⟨x', y', ⟨l', r'', b', t', _, _⟩, _, _, _, _, _, _⟩ := s
  simp only at h hl hr hb ht htgt
  subst h hl hr hb ht htgt
  rfl

/-- There are at most two empty rectangles between two given states. -/
theorem card_from_to_le_two (n : ℕ) (x y : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun r : EmptyRectB n => r.src = x ∧ r.tgt = y).card ≤ 2 := by
  have key : ∀ r s : EmptyRectB n, r.src = x → r.tgt = y → s.src = x → s.tgt = y → r ≠ s →
      r.rect.left = s.rect.right ∧ r.rect.right = s.rect.left := by
    intro r s h₁ h₂ h₃ h₄ hne
    have h : Equiv.swap r.rect.left r.rect.right = Equiv.swap s.rect.left s.rect.right := by
      have h₅ := h₂.trans h₄.symm
      rw [tgt_eq_src_mul_swap, tgt_eq_src_mul_swap, h₁, h₃] at h₅
      exact mul_left_cancel h₅
    have e₁ : Equiv.swap s.rect.left s.rect.right r.rect.left = r.rect.right := by
      rw [← h, Equiv.swap_apply_left]
    by_cases hl : r.rect.left = s.rect.left
    · rw [hl, Equiv.swap_apply_left] at e₁
      exact absurd (eq_of_src_eq_of_cols_eq n r s (h₁.trans h₃.symm) hl e₁.symm) hne
    · by_cases hr : r.rect.left = s.rect.right
      · rw [hr, Equiv.swap_apply_right] at e₁
        exact ⟨hr, e₁.symm⟩
      · rw [Equiv.swap_apply_of_ne_of_ne hl hr] at e₁
        exact absurd e₁ r.rect.left_ne_right
  by_contra hcon
  rw [not_le, Finset.two_lt_card] at hcon
  obtain ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, h₁₂, h₁₃, h₂₃⟩ := hcon
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂ hr₃
  have e₁₂ := key r₁ r₂ hr₁.1 hr₁.2 hr₂.1 hr₂.2 h₁₂
  have e₁₃ := key r₁ r₃ hr₁.1 hr₁.2 hr₃.1 hr₃.2 h₁₃
  have e₂₃ := key r₂ r₃ hr₂.1 hr₂.2 hr₃.1 hr₃.2 h₂₃
  exact r₁.rect.left_ne_right (by rw [e₁₂.1, e₂₃.2, ← e₁₃.2])

/-- A rectangle of width one is always empty: from every state of the grid of size `3` there is
an empty rectangle whose vertical sides lie on two given consecutive vertical circles. -/
theorem exists_emptyRect_of_width_one : ∀ (x : Equiv.Perm (Fin 3)) (a : Fin 3),
    ∃ r : EmptyRectB 3, r.src = x ∧ r.rect.left = a ∧ r.rect.right = a + 1 := by
  intro x a
  refine ⟨⟨x, x * Equiv.swap a (a + 1), ⟨a, a + 1, x a, x (a + 1), by decide +revert,
    fun h => absurd (x.injective h) (by decide +revert)⟩, rfl, rfl, by simp, by simp,
    fun i h₁ h₂ => by simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂], ?_⟩, rfl, rfl, rfl⟩
  intro i hi
  exfalso
  revert hi
  simp only [InOpenArc]
  decide +revert

/-! ### Rectangles connecting two states -/

/-- `Connects r x y`: the rectangle `r` connects the state `x` to the state `y`, whether or not
it is empty. The state `x` occupies the lower left and the upper right corner of `r`, the state
`y` the two other corners, and the two states agree on every other vertical circle. -/
abbrev Connects {n : ℕ} (r : RectB n) (x y : Equiv.Perm (Fin n)) : Prop :=
  x r.left = r.bottom ∧ x r.right = r.top ∧ y r.left = r.top ∧ y r.right = r.bottom ∧
    ∀ i, i ≠ r.left → i ≠ r.right → y i = x i

/-- The rectangle of an empty rectangle connects its initial state to its final state. -/
theorem connects_rect (n : ℕ) (r : EmptyRectB n) : Connects r.rect r.src r.tgt :=
  ⟨r.src_left, r.src_right, r.tgt_left, r.tgt_right, r.agree⟩

/-- A rectangle connecting `x` to `y` has its vertical sides on the two vertical circles on which
`x` and `y` differ. -/
theorem filter_ne_eq_of_connects (n : ℕ) (r : RectB n) (x y : Equiv.Perm (Fin n))
    (h : Connects r x y) : (Finset.univ.filter fun i => x i ≠ y i) = {r.left, r.right} := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro hi
    by_contra hcon
    rw [not_or] at hcon
    exact hi (h₅ i hcon.1 hcon.2).symm
  · rintro (rfl | rfl)
    · rw [h₁, h₃]
      exact r.bottom_ne_top
    · rw [h₂, h₄]
      exact r.bottom_ne_top.symm

/-- Two states that differ on exactly two vertical circles are connected by exactly two
rectangles, and other pairs of states by none. -/
theorem card_connects (n : ℕ) (x y : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun r : RectB n => Connects r x y).card =
      if (Finset.univ.filter fun i => x i ≠ y i).card = 2 then 2 else 0 := by
  split_ifs with hc
  · obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.1 hc
    have hmem : ∀ i, x i ≠ y i ↔ i = a ∨ i = b := by
      intro i
      have := congrArg (fun s => i ∈ s) hS
      simpa using this
    have swap : ∀ a b : Fin n, a ≠ b → (∀ i, x i ≠ y i ↔ i = a ∨ i = b) → y a = x b := by
      intro a b hab hmem
      obtain ⟨c, hc⟩ := y.surjective (x b)
      by_cases hca : c = a
      · rw [← hca, hc]
      · exfalso
        by_cases hcb : c = b
        · rw [hcb] at hc
          exact (hmem b).2 (Or.inr rfl) hc.symm
        · have h₁ : x c = y c := by
            by_contra hne
            exact ((hmem c).1 hne).elim hca hcb
          exact hcb (x.injective (h₁.trans hc))
    have hya : y a = x b := swap a b hab hmem
    have hyb : y b = x a := swap b a hab.symm fun i => (hmem i).trans or_comm
    have key : (Finset.univ.filter fun r : RectB n => Connects r x y) =
        {⟨a, b, x a, x b, hab, fun h => hab (x.injective h)⟩,
          ⟨b, a, x b, x a, hab.symm, fun h => hab (x.injective h).symm⟩} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro h
        have hS' := filter_ne_eq_of_connects n r x y h
        rw [hS] at hS'
        have hl : r.left = a ∨ r.left = b := by
          have : r.left ∈ ({a, b} : Finset (Fin n)) := by rw [hS']; simp
          simpa using this
        have hr : r.right = a ∨ r.right = b := by
          have : r.right ∈ ({a, b} : Finset (Fin n)) := by rw [hS']; simp
          simpa using this
        obtain ⟨h₁, h₂, -⟩ := h
        obtain ⟨l, r', bt, tp, hne, hne'⟩ := r
        simp only at hl hr h₁ h₂
        simp only [RectB.mk.injEq]
        rcases hl with rfl | rfl <;> rcases hr with rfl | rfl
        · exact absurd rfl hne
        · exact Or.inl ⟨rfl, rfl, h₁.symm, h₂.symm⟩
        · exact Or.inr ⟨rfl, rfl, h₁.symm, h₂.symm⟩
        · exact absurd rfl hne
      · rintro (rfl | rfl)
        · exact ⟨rfl, rfl, hya, hyb, fun i h₁ h₂ => by
            by_contra hcon
            exact ((hmem i).1 fun e => hcon e.symm).elim h₁ h₂⟩
        · exact ⟨rfl, rfl, hyb, hya, fun i h₁ h₂ => by
            by_contra hcon
            exact ((hmem i).1 fun e => hcon e.symm).elim h₂ h₁⟩
    rw [key, Finset.card_pair]
    intro h
    exact hab (congrArg RectB.left h)
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _ h
    apply hc
    rw [filter_ne_eq_of_connects n r x y h, Finset.card_pair r.left_ne_right]

/-- For a rectangle connecting `x` to `y`, no point of `x` lies in its interior if and only if
no point of `y` does. -/
theorem interior_src_iff_interior_tgt (n : ℕ) (r : RectB n) (x y : Equiv.Perm (Fin n))
    (h : Connects r x y) :
    (∀ i, InOpenArc r.left r.right i → ¬ InOpenArc r.bottom r.top (x i)) ↔
      ∀ i, InOpenArc r.left r.right i → ¬ InOpenArc r.bottom r.top (y i) := by
  have key : ∀ i, InOpenArc r.left r.right i → y i = x i := by
    intro i hi
    refine h.2.2.2.2 i ?_ ?_
    · rintro rfl; revert hi; unfold InOpenArc; omega
    · rintro rfl; revert hi; unfold InOpenArc; omega
  constructor
  · intro H i hi
    rw [key i hi]
    exact H i hi
  · intro H i hi
    rw [← key i hi]
    exact H i hi

/-- The empty rectangles from `x` to `y` are the rectangles connecting `x` to `y` that have no
point of `x` in their interior. -/
theorem exists_emptyRect_iff_connects (n : ℕ) (ρ : RectB n) (x y : Equiv.Perm (Fin n)) :
    (∃ r : EmptyRectB n, r.src = x ∧ r.tgt = y ∧ r.rect = ρ) ↔
      Connects ρ x y ∧ ∀ i, InOpenArc ρ.left ρ.right i → ¬ InOpenArc ρ.bottom ρ.top (x i) := by
  constructor
  · rintro ⟨r, rfl, rfl, rfl⟩
    exact ⟨connects_rect n r, r.empty⟩
  · rintro ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, h₆⟩
    exact ⟨⟨x, y, ρ, h₁, h₂, h₃, h₄, h₅, h₆⟩, rfl, rfl, rfl⟩

/-- The two rectangles connecting the identity state of the grid of size `3` to the state with
points `(0, 2), (1, 1), (2, 0)`: the square with lower left corner `(0, 0)` and upper right corner
`(2, 2)`, and the cell with lower left corner `(2, 2)`, which crosses both edges of the
fundamental square. -/
theorem connects_three_iff : ∀ r : RectB 3, Connects r 1 (Equiv.swap 0 2) ↔
    (r.left = 0 ∧ r.right = 2 ∧ r.bottom = 0 ∧ r.top = 2) ∨
      (r.left = 2 ∧ r.right = 0 ∧ r.bottom = 2 ∧ r.top = 0) := by
  decide

set_option maxRecDepth 100000 in
/-- Of these two rectangles only the cell is empty, since the square has the point `(1, 1)` of
the identity state in its interior: there is exactly one empty rectangle from the identity state
to the state with points `(0, 2), (1, 1), (2, 0)`, and its lower left corner is `(2, 2)`. -/
theorem emptyRect_three_from_to :
    (Finset.univ.filter fun r : EmptyRectB 3 => r.src = 1 ∧ r.tgt = Equiv.swap 0 2).card = 1 ∧
    ∀ r : EmptyRectB 3, r.src = 1 → r.tgt = Equiv.swap 0 2 →
      r.rect.left = 2 ∧ r.rect.right = 0 ∧ r.rect.bottom = 2 ∧ r.rect.top = 0 := by
  decide

/-! ### Counting the empty rectangles that start at a state -/

/-- The empty rectangles that start at a state `x` are counted by their vertical sides: there is
exactly one for every ordered pair `(a, b)` of different vertical circles such that no point
`(i, x i)` of `x` with `i` strictly between `a` and `b` has its row strictly between the rows
`x a` and `x b`. -/
theorem card_emptyRect_from (n : ℕ) (x : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun r : EmptyRectB n => r.src = x).card =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧
        ∀ i, InOpenArc p.1 p.2 i → ¬ InOpenArc (x p.1) (x p.2) (x i)).card := by
  refine Finset.card_bij (fun r _ => (r.rect.left, r.rect.right)) ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_filter] at hr ⊢
    have h := r.emptyAt
    rw [hr.2] at h
    exact ⟨Finset.mem_univ _, r.rect.left_ne_right, h⟩
  · intro r hr s hs h
    rw [Finset.mem_filter] at hr hs
    rw [Prod.mk.injEq] at h
    exact EmptyRectB.ext_cols (hr.2.trans hs.2.symm) h.1 h.2
  · rintro ⟨a, b⟩ hp
    rw [Finset.mem_filter] at hp
    exact ⟨EmptyRectB.ofCols x a b hp.2.1 hp.2.2,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩

/-- On the grid of size `4`, four empty rectangles start at the identity state, seven at the
state with points `(0, 0), (1, 1), (2, 3), (3, 2)`, and twelve, one for every ordered pair of
different vertical circles, at the state with points `(0, 0), (1, 3), (2, 2), (3, 1)`. -/
theorem card_emptyRect_four_from :
    (Finset.univ.filter fun r : EmptyRectB 4 => r.src = 1).card = 4 ∧
    (Finset.univ.filter fun r : EmptyRectB 4 => r.src = Equiv.swap 2 3).card = 7 ∧
    (Finset.univ.filter fun r : EmptyRectB 4 => r.src = Equiv.swap 1 3).card = 12 := by
  rw [card_emptyRect_from, card_emptyRect_from, card_emptyRect_from]
  decide

/-- The grid of size `4` has `176` empty rectangles. -/
theorem card_emptyRect_four : Fintype.card (EmptyRectB 4) = 176 := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
    (f := fun r : EmptyRectB 4 => r.src) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  simp only [card_emptyRect_from]
  decide

/-- An empty rectangle that starts at the identity state is a cell of the diagonal, on every
grid: its right side is on the vertical circle next to the one of its left side, and its lower
and upper sides are on the horizontal circles with the same numbers. -/
theorem emptyRect_from_one (n : ℕ) (r : EmptyRectB n) (h : r.src = 1) :
    r.rect.right = finRotate n r.rect.left ∧ r.rect.bottom = r.rect.left ∧
      r.rect.top = r.rect.right := by
  have hb : r.rect.bottom = r.rect.left := by rw [← r.src_left, h, Equiv.Perm.one_apply]
  have ht : r.rect.top = r.rect.right := by rw [← r.src_right, h, Equiv.Perm.one_apply]
  refine ⟨(forall_not_inOpenArc_iff r.rect.left_ne_right).1 fun i hi => ?_, hb, ht⟩
  have h₁ := r.empty i hi
  rw [h, Equiv.Perm.one_apply, hb, ht] at h₁
  exact h₁ hi

/-- On the grid of size `n ≥ 2`, exactly `n` empty rectangles start at the identity state: the
`n` cells of the diagonal. -/
theorem card_emptyRect_from_one (n : ℕ) (hn : 2 ≤ n) :
    (Finset.univ.filter fun r : EmptyRectB n => r.src = 1).card = n := by
  have key : (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧
      ∀ i, InOpenArc p.1 p.2 i → ¬ InOpenArc ((1 : Equiv.Perm (Fin n)) p.1)
        ((1 : Equiv.Perm (Fin n)) p.2) ((1 : Equiv.Perm (Fin n)) i)) =
      Finset.univ.image fun a : Fin n => (a, finRotate n a) := by
    ext p
    rw [Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, Equiv.Perm.one_apply]
    constructor
    · rintro ⟨hab, h⟩
      exact ⟨p.1, Prod.ext rfl ((forall_not_inOpenArc_iff hab).1 fun i hi => h i hi hi).symm⟩
    · rintro ⟨c, rfl⟩
      have hc : c ≠ finRotate n c := (finRotate_ne_self hn).symm
      exact ⟨hc, fun i hi => absurd hi ((forall_not_inOpenArc_iff hc).2 rfl i)⟩
  rw [card_emptyRect_from, key, Finset.card_image_of_injective _
    (fun a b h => congrArg Prod.fst h), Finset.card_univ, Fintype.card_fin]

end RectSanity
end Grid
