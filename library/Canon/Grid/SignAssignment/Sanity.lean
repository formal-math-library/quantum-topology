/-
Tests for sign assignments on a toroidal grid.
-/
import Canon.Grid.SignAssignment
import Canon.Lemmas.Grid.EmptyRect
import Canon.Lemmas.Grid.Gauge
import Canon.Lemmas.Grid.SpinSign
import Mathlib.Tactic

/-!
# Tests for sign assignments

On the grid of size `2` the sign assignments are found completely: there are exactly two, one the
opposite of the other; the rule for horizontal annuli does not follow from the two other rules;
and the products of signs over the pairs of rectangles leading from a state to another add up to
zero. On the grid of size `3` a sign assignment is written down, and the rule for the two ways of
cutting an L-shaped domain is checked on it and derived for every sign assignment. On every grid,
two empty rectangles whose juxtaposition is an annulus fill one column or one row, so that the
rules for annuli say: the signs of two rectangles that lead from a state to another and back have
product `-1` when they fill a column and `+1` when they fill a row. The opposite of a sign
assignment is a sign assignment. On every grid, the gauge transformations of a sign assignment
are sign assignments, and any two sign assignments differ by a gauge transformation. Sign
assignments exist on every grid, and the signed count of the decompositions of a domain into two
empty rectangles vanishes, also for the domains made of two disjoint rectangles, which occur
from the grid of size `4` on.
-/

namespace Grid
namespace SignAssignmentSanity

/-! ### The grid of size `2` -/

set_option synthInstance.maxSize 4000 in
/-- A sign assignment on the grid of size `2`, whose four empty rectangles are its four cells: the
two cells of the lower row have sign `+1`, the two cells of the upper row have sign `-1`. -/
def twoGridSign : SignAssignment 2 :=
  ⟨fun r => if r.rect.bottom = 0 then 1 else -1, by decide, by decide, by decide⟩

/-- There is a sign assignment on the grid of size `2`. -/
theorem nonempty_signAssignment_two : Nonempty (SignAssignment 2) := ⟨twoGridSign⟩

/-- On the grid of size `2`, two rectangles that can be juxtaposed and lie in the same column
fill that column, a vertical annulus. -/
theorem juxt_eq_vAnnulus_two : ∀ r₁ r₂ : EmptyRectB 2, r₁.tgt = r₂.src →
    r₁.rect.left = r₂.rect.left → juxt r₁ r₂ = vAnnulus r₁.rect.left r₁.rect.right := by
  decide

/-- On the grid of size `2`, two rectangles that can be juxtaposed and lie in different columns
fill a row, a horizontal annulus. -/
theorem juxt_eq_hAnnulus_two : ∀ r₁ r₂ : EmptyRectB 2, r₁.tgt = r₂.src →
    r₁.rect.left ≠ r₂.rect.left → juxt r₁ r₂ = hAnnulus r₁.rect.bottom r₁.rect.top := by
  decide

/-- For every sign assignment on the grid of size `2`, the signs of two rectangles that can be
juxtaposed and lie in the same column have product `-1`. -/
theorem sign_mul_sign_of_same_column (S : SignAssignment 2) (r₁ r₂ : EmptyRectB 2)
    (h : r₁.tgt = r₂.src) (hc : r₁.rect.left = r₂.rect.left) :
    S.sign r₁ * S.sign r₂ = -1 :=
  S.vert r₁ r₂ h ⟨r₁.rect.left, r₁.rect.right, r₁.rect.left_ne_right,
    juxt_eq_vAnnulus_two r₁ r₂ h hc⟩

/-- For every sign assignment on the grid of size `2`, the signs of two rectangles that can be
juxtaposed and lie in different columns, hence in the same row, have product `+1`. -/
theorem sign_mul_sign_of_same_row (S : SignAssignment 2) (r₁ r₂ : EmptyRectB 2)
    (h : r₁.tgt = r₂.src) (hc : r₁.rect.left ≠ r₂.rect.left) :
    S.sign r₁ * S.sign r₂ = 1 :=
  S.horiz r₁ r₂ h ⟨r₁.rect.bottom, r₁.rect.top, r₁.rect.bottom_ne_top,
    juxt_eq_hAnnulus_two r₁ r₂ h hc⟩

/-- The constant function `+1` is not a sign assignment. -/
theorem one_not_signAssignment : ¬ ∃ S : SignAssignment 2, ∀ r, S.sign r = 1 := by
  rintro ⟨S, hS⟩
  have h : ∃ r₁ r₂ : EmptyRectB 2, r₁.tgt = r₂.src ∧ r₁.rect.left = r₂.rect.left := by decide
  obtain ⟨r₁, r₂, h₁, h₂⟩ := h
  have h₃ := sign_mul_sign_of_same_column S r₁ r₂ h₁ h₂
  rw [hS, hS] at h₃
  revert h₃
  decide

/-- The grid of size `2` has exactly two sign assignments: any two of them are equal or
opposite. -/
theorem eq_or_eq_neg_two (S S' : SignAssignment 2) :
    (∀ r, S.sign r = S'.sign r) ∨ (∀ r, S.sign r = -S'.sign r) := by
  have key : ∀ r₁ r₂ : EmptyRectB 2, r₁.tgt = r₂.src →
      S.sign r₁ * S'.sign r₁ = S.sign r₂ * S'.sign r₂ := by
    intro r₁ r₂ h
    have aux : ∀ a b c d e : ℤˣ, a * b = e → c * d = e → a * c = b * d := by decide
    by_cases hc : r₁.rect.left = r₂.rect.left
    · exact aux _ _ _ _ _ (sign_mul_sign_of_same_column S r₁ r₂ h hc)
        (sign_mul_sign_of_same_column S' r₁ r₂ h hc)
    · exact aux _ _ _ _ _ (sign_mul_sign_of_same_row S r₁ r₂ h hc)
        (sign_mul_sign_of_same_row S' r₁ r₂ h hc)
  have conn : ∀ r r' : EmptyRectB 2,
      r.tgt = r'.src ∨ ∃ r'' : EmptyRectB 2, r.tgt = r''.src ∧ r'.tgt = r''.src := by
    decide
  have const : ∀ r r' : EmptyRectB 2, S.sign r * S'.sign r = S.sign r' * S'.sign r' := by
    intro r r'
    rcases conn r r' with h | ⟨r'', h₁, h₂⟩
    · exact key r r' h
    · rw [key r r'' h₁, key r' r'' h₂]
  obtain ⟨r₀, -⟩ : ∃ r : EmptyRectB 2, r.src = 1 := by decide
  have aux₂ : ∀ a b c d : ℤˣ, a * b = c * d → c * d = 1 → a = b := by decide
  have aux₃ : ∀ a b c d : ℤˣ, a * b = c * d → c * d ≠ 1 → a = -b := by decide
  by_cases h₀ : S.sign r₀ * S'.sign r₀ = 1
  · exact Or.inl fun r => aux₂ _ _ _ _ (const r r₀) h₀
  · exact Or.inr fun r => aux₃ _ _ _ _ (const r r₀) h₀

set_option synthInstance.maxSize 4000 in
/-- Properties (Sq) and (V) do not imply property (H): on the grid of size `2`, the function that
is `+1` on the rectangles starting at the identity state and `-1` on the others has the first two
properties of a sign assignment, but is not the sign function of a sign assignment. -/
theorem sq_vert_not_horiz_two : ∃ s : EmptyRectB 2 → ℤˣ,
    (∀ r₁ r₂ r₁' r₂' : EmptyRectB 2, r₁.tgt = r₂.src → r₁'.tgt = r₂'.src → r₁.src = r₁'.src →
      r₂.tgt = r₂'.tgt → juxt r₁ r₂ = juxt r₁' r₂' → [r₁, r₂, r₁', r₂'].Nodup →
      s r₁ * s r₂ = -(s r₁' * s r₂')) ∧
    (∀ r₁ r₂ : EmptyRectB 2, r₁.tgt = r₂.src →
      (∃ a b : Fin 2, a ≠ b ∧ juxt r₁ r₂ = vAnnulus a b) → s r₁ * s r₂ = -1) ∧
    ¬ ∃ S : SignAssignment 2, ∀ r, S.sign r = s r := by
  refine ⟨fun r => if r.src = 1 then 1 else -1, by decide, by decide, ?_⟩
  rintro ⟨S, hS⟩
  obtain ⟨r₁, r₂, h₁, h₂⟩ :
      ∃ r₁ r₂ : EmptyRectB 2, r₁.tgt = r₂.src ∧ r₁.rect.left ≠ r₂.rect.left := by decide
  have h₃ := sign_mul_sign_of_same_row S r₁ r₂ h₁ h₂
  rw [hS, hS] at h₃
  have h₄ : ∀ r₁ r₂ : EmptyRectB 2, r₁.tgt = r₂.src →
      (if r₁.src = 1 then (1 : ℤˣ) else -1) * (if r₂.src = 1 then 1 else -1) = -1 := by decide
  exact absurd ((h₄ r₁ r₂ h₁).symm.trans h₃) (by decide)

/-- The rule of signs that makes the signed count of rectangles a differential: on the grid of
size `2`, for every sign assignment and all states `x` and `z`, the products of signs over the
pairs of empty rectangles leading from `x` to `z` add up to zero. From a state to itself the two
vertical annuli contribute `-1` each and the two horizontal annuli `+1` each. -/
theorem sum_sign_mul_sign_two (S : SignAssignment 2) (x z : Equiv.Perm (Fin 2)) :
    ∑ r₁ ∈ Finset.univ.filter (fun r : EmptyRectB 2 => r.src = x),
      ∑ r₂ ∈ Finset.univ.filter (fun r : EmptyRectB 2 => r.src = r₁.tgt ∧ r.tgt = z),
        ((S.sign r₁ * S.sign r₂ : ℤˣ) : ℤ) = 0 := by
  have key : ∀ r₁ r₂ : EmptyRectB 2,
      S.sign r₁ * S.sign r₂ = twoGridSign.sign r₁ * twoGridSign.sign r₂ := by
    intro r₁ r₂
    rcases eq_or_eq_neg_two S twoGridSign with h | h
    · rw [h, h]
    · rw [h, h, neg_mul_neg]
  simp only [key]
  revert x z
  decide

/-! ### The grid of size `3` -/

set_option synthInstance.maxSize 4000 in
set_option maxRecDepth 100000 in
/-- A sign assignment on the grid of size `3`: the sign of an empty rectangle is `-1` when its
width is `1` and its height is `2`, and `+1` otherwise (its width is then `1` or `2` and its
height is `1`). -/
def threeGridSign : SignAssignment 3 where
  sign r := if r.rect.right = r.rect.left + 1 ∧ r.rect.top = r.rect.bottom + 2 then -1 else 1
  sq := by
    have key : ∀ r₁ r₂ : EmptyRectB 3, r₁.tgt = r₂.src → ∀ r₁' : EmptyRectB 3, r₁.src = r₁'.src →
        ∀ r₂' : EmptyRectB 3, r₁'.tgt = r₂'.src → r₂.tgt = r₂'.tgt →
        juxt r₁ r₂ = juxt r₁' r₂' → [r₁, r₂, r₁', r₂'].Nodup →
        (if r₁.rect.right = r₁.rect.left + 1 ∧ r₁.rect.top = r₁.rect.bottom + 2
            then (-1 : ℤˣ) else 1) *
          (if r₂.rect.right = r₂.rect.left + 1 ∧ r₂.rect.top = r₂.rect.bottom + 2
            then (-1 : ℤˣ) else 1) =
        -((if r₁'.rect.right = r₁'.rect.left + 1 ∧ r₁'.rect.top = r₁'.rect.bottom + 2
            then (-1 : ℤˣ) else 1) *
          (if r₂'.rect.right = r₂'.rect.left + 1 ∧ r₂'.rect.top = r₂'.rect.bottom + 2
            then (-1 : ℤˣ) else 1)) := by
      decide +kernel
    exact fun r₁ r₂ r₁' r₂' h₁ h₂ h₃ h₄ h₅ h₆ => key r₁ r₂ h₁ r₁' h₃ r₂' h₂ h₄ h₅ h₆
  vert := by decide +kernel
  horiz := by decide +kernel

/-- There is a sign assignment on the grid of size `3`. -/
theorem nonempty_signAssignment_three : Nonempty (SignAssignment 3) := ⟨threeGridSign⟩

/-- On the grid of size `3`, the L-shaped domain from the identity state made of the cells
`(0, 0)`, `(0, 1)` and `(1, 1)` can be cut in two ways: into the cell `(0, 0)` followed by the
two cells of the row `1`, or into the cell `(1, 1)` followed by the two cells of the column `0`.
For every sign assignment the two products of signs are opposite. -/
theorem sign_mul_sign_of_L_shape (S : SignAssignment 3) (r₁ r₂ r₁' r₂' : EmptyRectB 3)
    (h₁ : r₁.src = 1) (h₁l : r₁.rect.left = 0) (h₁r : r₁.rect.right = 1)
    (h₂ : r₂.src = r₁.tgt) (h₂l : r₂.rect.left = 0) (h₂r : r₂.rect.right = 2)
    (h₁' : r₁'.src = 1) (h₁l' : r₁'.rect.left = 1) (h₁r' : r₁'.rect.right = 2)
    (h₂' : r₂'.src = r₁'.tgt) (h₂l' : r₂'.rect.left = 0) (h₂r' : r₂'.rect.right = 1) :
    S.sign r₁ * S.sign r₂ = -(S.sign r₁' * S.sign r₂') := by
  have e₁ : r₁ = EmptyRectB.ofCols 1 0 1 (by decide) (by unfold EmptyAt; decide) :=
    EmptyRectB.ext_cols h₁ h₁l h₁r
  have e₁' : r₁' = EmptyRectB.ofCols 1 1 2 (by decide) (by unfold EmptyAt; decide) :=
    EmptyRectB.ext_cols h₁' h₁l' h₁r'
  subst e₁ e₁'
  have e₂ : r₂ = EmptyRectB.ofCols (1 * Equiv.swap 0 1) 0 2 (by decide)
      (by unfold EmptyAt; decide) :=
    EmptyRectB.ext_cols h₂ h₂l h₂r
  have e₂' : r₂' = EmptyRectB.ofCols (1 * Equiv.swap 1 2) 0 1 (by decide)
      (by unfold EmptyAt; decide) :=
    EmptyRectB.ext_cols h₂' h₂l' h₂r'
  subst e₂ e₂'
  exact S.sq _ _ _ _ rfl rfl rfl (by decide) (by decide) (by decide)

/-! ### All grids -/

/-- If the indicators of two products of half-open arcs add up to the indicator of the strip over
one half-open arc, the two products lie over that arc and their other factors are
complementary. -/
theorem arcs_of_add_eq_strip {n : ℕ} {l₁ r₁ b₁ t₁ l₂ r₂ b₂ t₂ a b : Fin n}
    (h₁ : b₁ ≠ t₁) (h₂ : b₂ ≠ t₂) (hab : a ≠ b)
    (H : ∀ i j, (if InArc l₁ r₁ i ∧ InArc b₁ t₁ j then (1 : ℤ) else 0) +
      (if InArc l₂ r₂ i ∧ InArc b₂ t₂ j then 1 else 0) = if InArc a b i then 1 else 0) :
    l₁ = a ∧ r₁ = b ∧ l₂ = a ∧ r₂ = b ∧ b₂ = t₁ ∧ t₂ = b₁ := by
  have P1 : ∀ i, InArc l₁ r₁ i → InArc a b i := by
    intro i hi
    have h := H i b₁
    rw [if_pos ⟨hi, inArc_left h₁⟩] at h
    split_ifs at h <;> first | assumption | omega
  have P2 : ∀ i, InArc l₂ r₂ i → InArc a b i := by
    intro i hi
    have h := H i b₂
    rw [if_pos (⟨hi, inArc_left h₂⟩ : InArc l₂ r₂ i ∧ InArc b₂ t₂ b₂)] at h
    split_ifs at h <;> first | assumption | omega
  have P3 : ∀ i, InArc l₁ r₁ i → InArc l₂ r₂ i := by
    intro i hi
    have h := H i t₁
    rw [if_neg (fun h' => not_inArc_right h'.2), if_pos (P1 i hi)] at h
    split_ifs at h with h' <;> first | exact h'.1 | omega
  have P4 : ∀ i, InArc l₂ r₂ i → InArc l₁ r₁ i := by
    intro i hi
    have h := H i t₂
    rw [if_neg (fun h' : InArc l₂ r₂ i ∧ InArc b₂ t₂ t₂ => not_inArc_right h'.2),
      if_pos (P2 i hi)] at h
    split_ifs at h with h' <;> first | exact h'.1 | omega
  have P5 : ∀ i, InArc a b i → InArc l₁ r₁ i := by
    intro i hi
    have h := H i b₁
    rw [if_pos hi] at h
    by_cases hA : InArc l₁ r₁ i
    · exact hA
    · rw [if_neg (fun h' : InArc l₁ r₁ i ∧ InArc b₁ t₁ b₁ => hA h'.1)] at h
      by_cases hB : InArc l₂ r₂ i
      · exact P4 i hB
      · rw [if_neg (fun h' : InArc l₂ r₂ i ∧ InArc b₂ t₂ b₁ => hB h'.1)] at h
        omega
  obtain ⟨e₁, e₂⟩ := inArc_ext hab fun i => ⟨P1 i, P5 i⟩
  obtain ⟨e₃, e₄⟩ := inArc_ext hab fun i => ⟨P2 i, fun hi => P3 i (P5 i hi)⟩
  have hA := P5 a (inArc_left hab)
  have hB := P3 a hA
  have P6 : ∀ j, InArc b₂ t₂ j ↔ InArc t₁ b₁ j := by
    intro j
    have h := H a j
    rw [if_pos (inArc_left hab)] at h
    rw [inArc_compl h₁]
    by_cases h1 : InArc b₁ t₁ j <;> by_cases h2 : InArc b₂ t₂ j
    · rw [if_pos ⟨hA, h1⟩, if_pos ⟨hB, h2⟩] at h
      omega
    · exact ⟨fun h' => absurd h' h2, fun h' => absurd h1 h'⟩
    · exact ⟨fun _ => h1, fun _ => h2⟩
    · rw [if_neg (fun h' : InArc l₁ r₁ a ∧ InArc b₁ t₁ j => h1 h'.2),
        if_neg (fun h' : InArc l₂ r₂ a ∧ InArc b₂ t₂ j => h2 h'.2)] at h
      omega
  obtain ⟨e₅, e₆⟩ := inArc_ext h₁.symm P6
  exact ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩

/-- Two empty rectangles whose juxtaposition is a vertical annulus fill one column of the grid:
the annulus has width one, both rectangles have their vertical sides on its two circles, and the
second rectangle ends where the first one starts. -/
theorem of_juxt_eq_vAnnulus (n : ℕ) (r₁ r₂ : EmptyRectB n) (h : r₁.tgt = r₂.src) (a b : Fin n)
    (hab : a ≠ b) (hj : juxt r₁ r₂ = vAnnulus a b) :
    b = finRotate n a ∧ r₁.rect.left = a ∧ r₁.rect.right = b ∧ r₂.rect.left = a ∧
      r₂.rect.right = b ∧ r₂.tgt = r₁.src := by
  have H : ∀ i j, (if InArc r₁.rect.left r₁.rect.right i ∧ InArc r₁.rect.bottom r₁.rect.top j
        then (1 : ℤ) else 0) +
      (if InArc r₂.rect.left r₂.rect.right i ∧ InArc r₂.rect.bottom r₂.rect.top j then 1 else 0) =
      if InArc a b i then 1 else 0 := fun i j => congrFun hj (i, j)
  obtain ⟨e₁, e₂, e₃, e₄, -, -⟩ :=
    arcs_of_add_eq_strip r₁.rect.bottom_ne_top r₂.rect.bottom_ne_top hab H
  have ht : r₂.tgt = r₁.src := by
    rw [r₂.tgt_eq, ← h, r₁.tgt_eq, e₁, e₂, e₃, e₄, mul_assoc, Equiv.swap_mul_self, mul_one]
  refine ⟨?_, e₁, e₂, e₃, e₄, ht⟩
  have h1 := r₁.emptyAt
  have h2 := r₂.emptyAt
  rw [← h, r₁.tgt_eq, e₁, e₂] at h2
  rw [e₃, e₄] at h2
  rw [e₁, e₂] at h1
  exact EmptyAt.eq_finRotate_of_same hab h1 h2

/-- Two empty rectangles whose juxtaposition is a horizontal annulus fill one row of the grid:
the annulus has height one, both rectangles have their horizontal sides on its two circles, and
the second rectangle ends where the first one starts. -/
theorem of_juxt_eq_hAnnulus (n : ℕ) (r₁ r₂ : EmptyRectB n) (h : r₁.tgt = r₂.src) (c d : Fin n)
    (hcd : c ≠ d) (hj : juxt r₁ r₂ = hAnnulus c d) :
    d = finRotate n c ∧ r₁.rect.bottom = c ∧ r₁.rect.top = d ∧ r₂.rect.bottom = c ∧
      r₂.rect.top = d ∧ r₂.tgt = r₁.src := by
  have H : ∀ j i, (if InArc r₁.rect.bottom r₁.rect.top j ∧ InArc r₁.rect.left r₁.rect.right i
        then (1 : ℤ) else 0) +
      (if InArc r₂.rect.bottom r₂.rect.top j ∧ InArc r₂.rect.left r₂.rect.right i then 1 else 0) =
      if InArc c d j then 1 else 0 := fun j i => by
    refine Eq.trans ?_ (congrFun hj (i, j))
    exact congrArg₂ (· + ·) (if_congr and_comm rfl rfl) (if_congr and_comm rfl rfl)
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ :=
    arcs_of_add_eq_strip r₁.rect.left_ne_right r₂.rect.left_ne_right hcd H
  have ht : r₂.tgt = r₁.src := by
    rw [r₂.tgt_eq, ← h, r₁.tgt_eq, e₅, e₆, mul_assoc, Equiv.swap_comm r₁.rect.right,
      Equiv.swap_mul_self, mul_one]
  refine ⟨?_, e₁, e₂, e₃, e₄, ht⟩
  have h1 := r₁.emptyAt
  have h2 := r₂.emptyAt
  rw [← h, r₁.tgt_eq, e₅, e₆] at h2
  have h3 := EmptyAt.apply_eq_finRotate_of_swap r₁.rect.left_ne_right h1 h2
  rw [← r₁.bottom_eq, ← r₁.top_eq, e₁, e₂] at h3
  exact h3


/-- The rules (V) and (H) on every grid, without 2-chains: if `r₂` leads back from the final state
of `r₁` to its initial state, the product of the two signs is `-1` when the two rectangles have
the same left side (they fill a column), and `+1` otherwise (they fill a row). -/
theorem sign_mul_sign_of_loop (n : ℕ) (S : SignAssignment n) (r₁ r₂ : EmptyRectB n)
    (h : r₁.tgt = r₂.src) (h' : r₂.tgt = r₁.src) :
    S.sign r₁ * S.sign r₂ = if r₂.rect.left = r₁.rect.left then -1 else 1 := by
  have hx : r₁.src * Equiv.swap r₁.rect.left r₁.rect.right *
      Equiv.swap r₂.rect.left r₂.rect.right = r₁.src := by
    rw [← r₁.tgt_eq, h, ← r₂.tgt_eq, h']
  have hs : r₂.src = r₁.src * Equiv.swap r₁.rect.left r₁.rect.right := by rw [← h, r₁.tgt_eq]
  rcases (mul_swap_mul_swap_eq_self_iff r₁.rect.left_ne_right r₂.rect.left_ne_right).1 hx with
    ⟨hl, hr⟩ | ⟨hl, hr⟩
  · rw [if_pos hl]
    refine S.vert r₁ r₂ h ⟨r₁.rect.left, r₁.rect.right, r₁.rect.left_ne_right, ?_⟩
    funext ⟨i, j⟩
    have key := colChain_add_same r₁.src r₁.rect.left_ne_right i j
    simp only [juxt, Pi.add_apply, vAnnulus, RectB.chain_apply, r₁.bottom_eq, r₁.top_eq,
      r₂.bottom_eq, r₂.top_eq, hs, hl, hr]
    exact key
  · rw [if_neg (by rw [hl]; exact r₁.rect.left_ne_right.symm)]
    refine S.horiz r₁ r₂ h ⟨r₁.rect.bottom, r₁.rect.top, r₁.rect.bottom_ne_top, ?_⟩
    funext ⟨i, j⟩
    have key := colChain_add_swap r₁.src r₁.rect.left_ne_right i j
    simp only [juxt, Pi.add_apply, hAnnulus, RectB.chain_apply, r₁.bottom_eq, r₁.top_eq,
      r₂.bottom_eq, r₂.top_eq, hs, hl, hr]
    exact key

/-- Conversely, on every grid, a function on empty rectangles with property (Sq) and with the
rule of `sign_mul_sign_of_loop` is the sign function of a sign assignment: the juxtapositions
that are annuli, of any width or height, are the pairs of rectangles that fill a column or a
row. -/
theorem exists_signAssignment_of_loop (n : ℕ) (s : EmptyRectB n → ℤˣ)
    (hsq : ∀ r₁ r₂ r₁' r₂' : EmptyRectB n, r₁.tgt = r₂.src → r₁'.tgt = r₂'.src →
      r₁.src = r₁'.src → r₂.tgt = r₂'.tgt → juxt r₁ r₂ = juxt r₁' r₂' →
      [r₁, r₂, r₁', r₂'].Nodup → s r₁ * s r₂ = -(s r₁' * s r₂'))
    (hloop : ∀ r₁ r₂ : EmptyRectB n, r₁.tgt = r₂.src → r₂.tgt = r₁.src →
      s r₁ * s r₂ = if r₂.rect.left = r₁.rect.left then -1 else 1) :
    ∃ S : SignAssignment n, S.sign = s := by
  refine ⟨⟨s, hsq, ?_, ?_⟩, rfl⟩
  · rintro r₁ r₂ h ⟨a, b, hab, hj⟩
    obtain ⟨-, e₁, -, e₃, -, ht⟩ := of_juxt_eq_vAnnulus n r₁ r₂ h a b hab hj
    rw [hloop r₁ r₂ h ht, if_pos (e₃.trans e₁.symm)]
  · rintro r₁ r₂ h ⟨c, d, hcd, hj⟩
    obtain ⟨-, e₁, e₂, e₃, -, ht⟩ := of_juxt_eq_hAnnulus n r₁ r₂ h c d hcd hj
    rw [hloop r₁ r₂ h ht, if_neg]
    intro hl
    have h₁ : r₂.rect.bottom = r₁.rect.top := by
      rw [r₂.bottom_eq, ← h, hl, r₁.tgt_left]
    exact hcd (e₃.symm.trans (h₁.trans e₂))

/-- The opposite of a sign assignment is a sign assignment. -/
theorem exists_neg (n : ℕ) (S : SignAssignment n) :
    ∃ S' : SignAssignment n, ∀ r, S'.sign r = -S.sign r :=
  ⟨⟨fun r => -S.sign r,
    fun r₁ r₂ r₁' r₂' h₁ h₂ h₃ h₄ h₅ h₆ => by
      rw [neg_mul_neg, neg_mul_neg]; exact S.sq r₁ r₂ r₁' r₂' h₁ h₂ h₃ h₄ h₅ h₆,
    fun r₁ r₂ h₁ h₂ => by rw [neg_mul_neg]; exact S.vert r₁ r₂ h₁ h₂,
    fun r₁ r₂ h₁ h₂ => by rw [neg_mul_neg]; exact S.horiz r₁ r₂ h₁ h₂⟩, fun _ => rfl⟩

/-! ### Gauge transformations -/

/-- A gauge transformation of a sign assignment is a sign assignment: for every sign assignment
`S` and every function `f` from grid states to signs, the function sending an empty rectangle
`r` from `x` to `y` to `f x * f y * S r` is the sign function of a sign assignment. -/
theorem exists_gauge_transform (n : ℕ) (S : SignAssignment n) (f : Equiv.Perm (Fin n) → ℤˣ) :
    ∃ S' : SignAssignment n, ∀ r, S'.sign r = f r.src * f r.tgt * S.sign r := by
  have key : ∀ a b c s t : ℤˣ, a * b * s * (b * c * t) = a * c * (s * t) := by decide
  have loop : ∀ a b s t : ℤˣ, a * b * s * (b * a * t) = s * t := by decide
  refine ⟨⟨fun r => f r.src * f r.tgt * S.sign r, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · intro r₁ r₂ r₁' r₂' h₁ h₂ h₃ h₄ h₅ h₆
    show f r₁.src * f r₁.tgt * S.sign r₁ * (f r₂.src * f r₂.tgt * S.sign r₂) =
      -(f r₁'.src * f r₁'.tgt * S.sign r₁' * (f r₂'.src * f r₂'.tgt * S.sign r₂'))
    rw [h₁, h₂, key, key, h₃, h₄, S.sq r₁ r₂ r₁' r₂' h₁ h₂ h₃ h₄ h₅ h₆, mul_neg]
  · rintro r₁ r₂ h ⟨a, b, hab, hj⟩
    obtain ⟨-, -, -, -, -, ht⟩ := of_juxt_eq_vAnnulus n r₁ r₂ h a b hab hj
    show f r₁.src * f r₁.tgt * S.sign r₁ * (f r₂.src * f r₂.tgt * S.sign r₂) = -1
    rw [h, ht, loop]
    exact S.vert r₁ r₂ h ⟨a, b, hab, hj⟩
  · rintro r₁ r₂ h ⟨c, d, hcd, hj⟩
    obtain ⟨-, -, -, -, -, ht⟩ := of_juxt_eq_hAnnulus n r₁ r₂ h c d hcd hj
    show f r₁.src * f r₁.tgt * S.sign r₁ * (f r₂.src * f r₂.tgt * S.sign r₂) = 1
    rw [h, ht, loop]
    exact S.horiz r₁ r₂ h ⟨c, d, hcd, hj⟩

/-- Uniqueness up to gauge, on every grid: any two sign assignments `S`, `S'` differ by a gauge
transformation, a function `f` from grid states to signs with `S r = f x * f y * S' r` for every
empty rectangle `r` from `x` to `y`. With `exists_gauge_transform`, the sign assignments on a
grid are exactly the gauge transformations of any one of them. -/
theorem eq_gauge_transform (n : ℕ) (S S' : SignAssignment n) :
    ∃ f : Equiv.Perm (Fin n) → ℤˣ, ∀ r, S.sign r = f r.src * f r.tgt * S'.sign r :=
  SignAssignment.exists_gauge S S'

/-- A quantity that does not depend on the sign assignment: if two empty rectangles lead from
the same state to the same state, the product of their signs is the same for all sign
assignments on the grid. -/
theorem sign_mul_sign_eq_of_same_ends (n : ℕ) (S S' : SignAssignment n) (r r' : EmptyRectB n)
    (hs : r.src = r'.src) (ht : r.tgt = r'.tgt) :
    S.sign r * S.sign r' = S'.sign r * S'.sign r' := by
  obtain ⟨f, hf⟩ := eq_gauge_transform n S S'
  have key : ∀ a b s t : ℤˣ, a * b * s * (a * b * t) = s * t := by decide
  rw [hf r, hf r', hs, ht, key]

/-! ### Existence, and the signed count of decompositions, on every grid -/

/-- Sign assignments exist on the grid of every size; for `n ≥ 4` they involve the rule (Sq) for
two disjoint rectangles, which does not occur on the grids of size `2` and `3`. -/
theorem nonempty_signAssignment_all (n : ℕ) : Nonempty (SignAssignment n) :=
  nonempty_signAssignment n

/-- The signed count of the decompositions of a domain, on every grid: for every sign assignment,
every 2-chain `c` and all states `x ≠ z`, the products of signs over the pairs of empty
rectangles that lead from `x` to `z` and whose juxtaposition is `c` add up to zero. A domain
made of two disjoint rectangles has its two decompositions counted with opposite signs. -/
theorem sum_sign_mul_sign_of_juxt_eq (n : ℕ) (S : SignAssignment n) (c : Fin n × Fin n → ℤ)
    (x z : Equiv.Perm (Fin n)) (hxz : x ≠ z) :
    ∑ r₁ ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x),
      ∑ r₂ ∈ Finset.univ.filter
          (fun r : EmptyRectB n => r.src = r₁.tgt ∧ r.tgt = z ∧ juxt r₁ r = c),
        ((S.sign r₁ * S.sign r₂ : ℤˣ) : ℤ) = 0 := by
  have h := S.sum_juxt (fun c' y => if y = z ∧ c' = c then (1 : ℤ) else 0) x
  have hz : ∀ i : Fin n,
      ((if x = z ∧ hAnnulus i (finRotate n i) = c then (1 : ℤ) else 0) -
        if x = z ∧ vAnnulus i (finRotate n i) = c then (1 : ℤ) else 0) = 0 := by
    intro i
    rw [if_neg (fun h' => hxz h'.1), if_neg (fun h' => hxz h'.1), sub_zero]
  rw [Finset.sum_congr rfl fun i _ => hz i, Finset.sum_const_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r₂ _ => ?_
  by_cases h₁ : r₂.src = r₁.tgt
  · by_cases h₂ : r₂.tgt = z ∧ juxt r₁ r₂ = c
    · rw [if_pos ⟨h₁, h₂⟩, if_pos h₁, if_pos h₂, smul_eq_mul, mul_one]
    · rw [if_neg (fun h' => h₂ h'.2), if_pos h₁, if_neg h₂, smul_zero]
  · rw [if_neg (fun h' => h₁ h'.1), if_neg h₁]

/-- The rule of signs that makes the signed count of rectangles a differential, on every grid:
for every sign assignment and all states `x` and `z`, equal or not, the products of signs over
the pairs of empty rectangles leading from `x` to `z` add up to zero. From a state to itself
the annuli of width one contribute `-1` each and the annuli of height one `+1` each. -/
theorem sum_sign_mul_sign (n : ℕ) (S : SignAssignment n) (x z : Equiv.Perm (Fin n)) :
    ∑ r₁ ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x),
      ∑ r₂ ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = r₁.tgt ∧ r.tgt = z),
        ((S.sign r₁ * S.sign r₂ : ℤˣ) : ℤ) = 0 := by
  have h := S.sum_juxt (fun _ y => if y = z then (1 : ℤ) else 0) x
  rw [Finset.sum_congr rfl fun i _ => sub_self _, Finset.sum_const_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r₂ _ => ?_
  by_cases h₁ : r₂.src = r₁.tgt
  · by_cases h₂ : r₂.tgt = z
    · rw [if_pos ⟨h₁, h₂⟩, if_pos h₁, if_pos h₂, smul_eq_mul, mul_one]
    · rw [if_neg (fun h' => h₂ h'.2), if_pos h₁, if_neg h₂, smul_zero]
  · rw [if_neg (fun h' => h₁ h'.1), if_neg h₁]

end SignAssignmentSanity
end Grid
