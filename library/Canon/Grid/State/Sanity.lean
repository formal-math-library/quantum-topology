/-
Tests for grid states.
-/
import Canon.Grid.State
import Canon.Grid.Rect
import Canon.Grid.Grading
import Canon.Lemmas.Grid.StateSumDet
import Mathlib.Tactic

/-!
# Tests for grid states

A grid state is drawn on the torus as the set of the crossings `(i, x i)`.  The tests show that
this set has one point on every vertical and on every horizontal circle, that every such set of
crossings is the drawing of exactly one state, and that there are `n!` states.  The examples are
the state at the lower left corners of the squares decorated with an `O`, whose Maslov function
is `1 - n`, and the two configurations `x_k`, `y_k` used in the source to compute the sign of a
rectangle of height one in the last row; that rectangle is shown to be an empty rectangle from
the first to the second.
-/

namespace Grid
namespace StateSanity

open Finset

variable {n : ℕ}

/-! ### The points of a state -/

/-- The drawing of a grid state `x` on the torus: the set of the crossings `(i, x i)` of the
vertical circle `i` with the horizontal circle `x i`. -/
def points (x : State n) : Finset (Fin n × Fin n) :=
  univ.image fun i => (i, x i)

/-- The crossing of the vertical circle `i` with the horizontal circle `j` is a point of the
state `x` exactly when `x` matches these two circles. -/
theorem mem_points_iff (x : State n) (p : Fin n × Fin n) : p ∈ points x ↔ x p.1 = p.2 := by
  constructor
  · intro h
    obtain ⟨i, -, rfl⟩ := mem_image.mp h
    rfl
  · intro h
    exact mem_image.mpr ⟨p.1, mem_univ _, Prod.ext rfl h⟩

/-- A state of the grid of size `n` has `n` points. -/
theorem card_points (x : State n) : (points x).card = n := by
  unfold points
  rw [card_image_of_injective _ fun i j h => congrArg Prod.fst h, card_univ, Fintype.card_fin]

/-- Every vertical circle contains exactly one point of a state. -/
theorem existsUnique_mem_points_vertical (x : State n) (i : Fin n) :
    ∃! p, p ∈ points x ∧ p.1 = i := by
  refine ⟨(i, x i), ⟨(mem_points_iff x _).mpr rfl, rfl⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨h, rfl⟩
  exact Prod.ext rfl ((mem_points_iff x _).mp h).symm

/-- Every horizontal circle contains exactly one point of a state. -/
theorem existsUnique_mem_points_horizontal (x : State n) (j : Fin n) :
    ∃! p, p ∈ points x ∧ p.2 = j := by
  refine ⟨(x.symm j, j), ⟨(mem_points_iff x _).mpr (x.apply_symm_apply j), rfl⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨h, rfl⟩
  have h' : x a = b := (mem_points_iff x _).mp h
  exact Prod.ext (by rw [← h', x.symm_apply_apply]) rfl

/-- A state is determined by its points. -/
theorem points_injective : Function.Injective (points : State n → Finset (Fin n × Fin n)) := by
  intro x y h
  ext i
  have h' : (i, x i) ∈ points y := h ▸ (mem_points_iff x (i, x i)).mpr rfl
  exact congrArg Fin.val ((mem_points_iff y _).mp h').symm

/-- The geometric description gives the states back: a set of crossings with exactly one point
on every vertical circle and exactly one point on every horizontal circle is the set of points
of exactly one state. -/
theorem existsUnique_points_eq (s : Finset (Fin n × Fin n))
    (hv : ∀ i, ∃! p, p ∈ s ∧ p.1 = i) (hh : ∀ j, ∃! p, p ∈ s ∧ p.2 = j) :
    ∃! x : State n, points x = s := by
  choose f hf hf' using hv
  have hinj : Function.Injective fun i => (f i).2 := by
    intro i i' h
    have h₁ := (hh (f i).2).unique ⟨(hf i).1, rfl⟩ ⟨(hf i').1, h.symm⟩
    rw [← (hf i).2, ← (hf i').2, h₁]
  have hx : points (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj) : State n) = s := by
    ext p
    rw [mem_points_iff, Equiv.ofBijective_apply]
    constructor
    · intro h
      have h₁ : f p.1 = p := Prod.ext (hf p.1).2 h
      exact h₁ ▸ (hf p.1).1
    · intro h
      rw [← hf' p.1 p ⟨h, rfl⟩]
  exact ⟨_, hx, fun y hy => points_injective (hy.trans hx.symm)⟩

/-- Two points on one vertical circle are not the points of a state: on the grid of size `2`,
no state is drawn as the crossings `(0, 0)` and `(0, 1)`. -/
theorem points_ne_of_two_on_vertical : ∀ x : State 2, points x ≠ {(0, 0), (0, 1)} := by
  decide

/-- Two points on one horizontal circle are not the points of a state: on the grid of size `2`,
no state is drawn as the crossings `(0, 0)` and `(1, 0)`. -/
theorem points_ne_of_two_on_horizontal : ∀ x : State 2, points x ≠ {(0, 0), (1, 0)} := by
  decide

/-- A state matches different vertical circles with different horizontal circles: none matches
two vertical circles with one horizontal circle. -/
theorem apply_ne_of_ne (x : State n) {i j : Fin n} (h : i ≠ j) : x i ≠ x j :=
  fun e => h (x.injective e)

/-- Every horizontal circle is matched with a vertical circle. -/
theorem exists_apply_eq (x : State n) (j : Fin n) : ∃ i, x i = j :=
  x.surjective j

/-! ### The number of states -/

/-- The grid of size `n` has `n!` states. -/
theorem card_state (n : ℕ) : Fintype.card (State n) = n.factorial := by
  rw [Fintype.card_perm, Fintype.card_fin]

/-- The grid of size `3` has six states. -/
theorem card_state_three : Fintype.card (State 3) = 6 := by
  decide

/-- The grid of size `2` has two states, drawn as the two diagonals of the fundamental square:
the crossings `(0, 0)`, `(1, 1)` and the crossings `(0, 1)`, `(1, 0)`. -/
theorem points_two : ∀ x : State 2, points x = {(0, 0), (1, 1)} ∨ points x = {(0, 1), (1, 0)} := by
  decide

/-- The grid of size `0` has a single state, which has no point. -/
theorem points_zero (x : State 0) : points x = ∅ := by
  decide +revert

/-- The grid of size `1` has a single state, the crossing of its two circles. -/
theorem points_one (x : State 1) : points x = {(0, 0)} := by
  decide +revert

/-! ### The state at the corners of the `O`s -/

/-- The state whose points are the lower left corners of the squares decorated with an `O`:
the `O` of the column `i` lies in the square between the vertical circles `i`, `i + 1` and the
horizontal circles `G.O i`, `G.O i + 1`, whose lower left corner is the crossing `(i, G.O i)`. -/
def cornerState (G : Diagram n) : State n := G.O

/-- The points of the state at the lower left corners of the `O`s. -/
theorem mem_points_cornerState (G : Diagram n) (p : Fin n × Fin n) :
    p ∈ points (cornerState G) ↔ G.O p.1 = p.2 :=
  mem_points_iff _ p

/-- The Maslov function of the state at the lower left corners of the `O`s is `1 - n`. -/
theorem maslov_cornerState (G : Diagram n) : G.maslov (cornerState G) = 1 - n :=
  G.maslov_O_eq_one_sub

/-- The points with doubled coordinates that enter the Maslov and Alexander functions are the
points of the state. -/
theorem statePointsB_eq (x : State n) :
    statePointsB x = (points x).image fun p => (2 * (p.1 : ℕ), 2 * (p.2 : ℕ)) := by
  unfold statePointsB points
  rw [image_image]
  rfl

/-! ### The configurations `x_k` and `y_k` -/

variable {m : ℕ}

/-- The horizontal circle matched with the vertical circle `i` in the configuration `x_k` on
the grid of size `m + 1`. -/
def stairRow (m k i : ℕ) : ℕ :=
  if i < k then m - i else if i = k then 0 else m + 1 - i

/-- The vertical circle matched with the horizontal circle `j` in the configuration `x_k` on
the grid of size `m + 1`. -/
def stairCol (m k j : ℕ) : ℕ :=
  if j = 0 then k else if j + k < m + 1 then m + 1 - j else m - j

/-- The configuration `x_k` on the grid of size `m + 1`: the points `(i, m - i)` for `i < k`,
the point `(k, 0)` and the points `(i, m + 1 - i)` for `k < i`. -/
def stairX (k : Fin (m + 1)) : State (m + 1) where
  toFun i := ⟨stairRow m k i, by
    have hk := k.isLt
    have hi := i.isLt
    unfold stairRow
    split_ifs <;> omega⟩
  invFun j := ⟨stairCol m k j, by
    have hk := k.isLt
    have hj := j.isLt
    unfold stairCol
    split_ifs <;> omega⟩
  left_inv i := by
    have hk := k.isLt
    have hi := i.isLt
    apply Fin.ext
    simp only [stairRow, stairCol]
    split_ifs <;> omega
  right_inv j := by
    have hk := k.isLt
    have hj := j.isLt
    apply Fin.ext
    simp only [stairRow, stairCol]
    split_ifs <;> omega

/-- The configuration `y_k` on the grid of size `m + 1`, for `0 < k`: the point `(0, 0)`, the
points `(i, m - i)` for `0 < i < k`, the point `(k, m)` and the points `(i, m + 1 - i)` for
`k < i`.  It differs from `x_k` on the vertical circles `0` and `k`. -/
def stairY (k : Fin (m + 1)) : State (m + 1) :=
  stairX k * Equiv.swap 0 k

/-- The points of the configuration `x_k`. -/
theorem mem_points_stairX (k : Fin (m + 1)) (p : Fin (m + 1) × Fin (m + 1)) :
    p ∈ points (stairX k) ↔
      (p.1 < k ∧ (p.2 : ℕ) = m - p.1) ∨ (p.1 = k ∧ p.2 = 0) ∨
        (k < p.1 ∧ (p.2 : ℕ) = m + 1 - p.1) := by
  have hk := k.isLt
  have h1 := p.1.isLt
  have h2 := p.2.isLt
  rw [mem_points_iff]
  simp only [stairX, Equiv.coe_fn_mk, Fin.ext_iff, Fin.lt_def, stairRow, Fin.val_zero]
  split_ifs <;> omega

/-- The points of the configuration `y_k`. -/
theorem mem_points_stairY (k : Fin (m + 1)) (hk : k ≠ 0) (p : Fin (m + 1) × Fin (m + 1)) :
    p ∈ points (stairY k) ↔
      (p.1 = 0 ∧ p.2 = 0) ∨ (0 < p.1 ∧ p.1 < k ∧ (p.2 : ℕ) = m - p.1) ∨
        (p.1 = k ∧ (p.2 : ℕ) = m) ∨ (k < p.1 ∧ (p.2 : ℕ) = m + 1 - p.1) := by
  have hk' := k.isLt
  have hk0 : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
  have h0 : ((0 : Fin (m + 1)) : ℕ) = 0 := rfl
  have h1 := p.1.isLt
  have h2 := p.2.isLt
  have hs : ((Equiv.swap 0 k p.1 : Fin (m + 1)) : ℕ) =
      if (p.1 : ℕ) = 0 then (k : ℕ) else if (p.1 : ℕ) = k then 0 else p.1 := by
    by_cases ha : p.1 = 0
    · rw [ha, Equiv.swap_apply_left, if_pos h0]
    · have ha' : (p.1 : ℕ) ≠ 0 := fun h => ha (Fin.ext h)
      by_cases hb : p.1 = k
      · rw [hb, Equiv.swap_apply_right, if_neg hk0, if_pos rfl, h0]
      · have hb' : (p.1 : ℕ) ≠ k := fun h => hb (Fin.ext h)
        rw [Equiv.swap_apply_of_ne_of_ne ha hb, if_neg ha', if_neg hb']
  rw [mem_points_iff]
  change stairX k (Equiv.swap 0 k p.1) = p.2 ↔ _
  simp only [stairX, Equiv.coe_fn_mk, Fin.ext_iff, Fin.lt_def, stairRow, h0, hs]
  split_ifs <;> omega

/-- The rectangle of width `k` and height one in the last row, with its lower left corner at
the point `(0, m)` of `x_k` and its upper right corner at the point `(k, 0)` of `x_k`, is an
empty rectangle from `x_k` to `y_k`. -/
theorem exists_emptyRect_stairX_stairY (k : Fin (m + 1)) (hk : k ≠ 0) :
    ∃ r : EmptyRectB (m + 1), r.src = stairX k ∧ r.tgt = stairY k ∧ r.rect.left = 0 ∧
      r.rect.right = k ∧ r.rect.bottom = Fin.last m ∧ r.rect.top = 0 := by
  have hk' := k.isLt
  have hk0 : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
  have hm : Fin.last m ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_last, Fin.val_zero] at this
    omega
  have h0 : ((0 : Fin (m + 1)) : ℕ) = 0 := rfl
  have hX0 : stairX k 0 = Fin.last m := by
    apply Fin.ext
    simp only [stairX, Equiv.coe_fn_mk, stairRow, h0, Fin.val_last]
    split_ifs <;> omega
  have hXk : stairX k k = 0 := by
    apply Fin.ext
    simp only [stairX, Equiv.coe_fn_mk, stairRow, h0]
    split_ifs <;> omega
  refine ⟨⟨stairX k, stairY k, ⟨0, k, Fin.last m, 0, hk.symm, hm⟩, hX0, hXk, ?_, ?_, ?_, ?_⟩,
    rfl, rfl, rfl, rfl, rfl, rfl⟩
  · change stairX k (Equiv.swap 0 k 0) = 0
    rw [Equiv.swap_apply_left, hXk]
  · change stairX k (Equiv.swap 0 k k) = Fin.last m
    rw [Equiv.swap_apply_right, hX0]
  · intro i hi hi'
    change stairX k (Equiv.swap 0 k i) = stairX k i
    rw [Equiv.swap_apply_of_ne_of_ne hi hi']
  · intro i _ h
    have hj := (stairX k i).isLt
    simp only [InOpenArc, Fin.lt_def, Fin.val_last, h0] at h
    omega

/-- For `k = 0` the permutation `stairY k` is `x_k` itself, so the hypothesis `0 < k` is needed
for the configuration `y_k`. -/
theorem stairY_zero : stairY (0 : Fin (m + 1)) = stairX 0 := by
  unfold stairY
  rw [Equiv.swap_self]
  rfl

/-- On the grid of size `3`, the configuration `x_1` has the points `(0, 2)`, `(1, 0)` and
`(2, 1)`, and `y_1` has the points `(0, 0)`, `(1, 2)` and `(2, 1)`. -/
theorem points_stair_three :
    points (stairX (1 : Fin 3)) = {(0, 2), (1, 0), (2, 1)} ∧
      points (stairY (1 : Fin 3)) = {(0, 0), (1, 2), (2, 1)} := by
  decide

end StateSanity
end Grid
